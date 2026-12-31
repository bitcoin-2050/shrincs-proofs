#!/usr/bin/env python3
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Rewrites a Lean export from the NDJSON format (version 3.1.0, `leanexport` of Lean 4.36) into the
text format that rocq-lean-import 0.0.2 reads.

The released plugin reads only the text format; its NDJSON reader needs a Rocq too recent for
CompCert 3.18. Nothing is computed here: every record becomes one line, in the same order and with
the same numbers, and Rocq's kernel checks each declaration it receives. A declaration this
format cannot carry (mutual or nested inductive types) stops the conversion with its name.

Usage: ndjson_to_text_export.py <input.ndjson> <output.txt>
"""

import json
import sys

SUPPORTED_FORMAT_VERSION = "3.1.0"

BINDER_KINDS = {
    "default": "#BD",
    "implicit": "#BI",
    "strictImplicit": "#BS",
    "instImplicit": "#BC",
}


class ConversionError(Exception):
    """A record the text format cannot carry."""


def name_line(record):
    index = record["in"]
    if "str" in record:
        return f"{index} #NS {record['str']['pre']} {record['str']['str']}"
    return f"{index} #NI {record['num']['pre']} {record['num']['i']}"


def level_line(record):
    index = record["il"]
    if "succ" in record:
        return f"{index} #US {record['succ']}"
    if "max" in record:
        first, second = record["max"]
        return f"{index} #UM {first} {second}"
    if "imax" in record:
        first, second = record["imax"]
        return f"{index} #UIM {first} {second}"
    if "param" in record:
        return f"{index} #UP {record['param']}"
    raise ConversionError(f"universe level {index}: unknown kind {sorted(record)}")


def binder_line(index, tag, binder):
    kind = BINDER_KINDS[binder["binderInfo"]]
    return f"{index} {tag} {kind} {binder['name']} {binder['type']} {binder['body']}"


def string_bytes(text):
    return " ".join(f"{byte:02X}" for byte in text.encode("utf-8"))


def expression_line(record):
    index = record["ie"]
    if "bvar" in record:
        return f"{index} #EV {record['bvar']}"
    if "sort" in record:
        return f"{index} #ES {record['sort']}"
    if "const" in record:
        levels = " ".join(str(level) for level in record["const"]["us"])
        return f"{index} #EC {record['const']['name']} {levels}".rstrip()
    if "app" in record:
        return f"{index} #EA {record['app']['fn']} {record['app']['arg']}"
    if "lam" in record:
        return binder_line(index, "#EL", record["lam"])
    if "forallE" in record:
        return binder_line(index, "#EP", record["forallE"])
    if "letE" in record:
        let = record["letE"]
        return f"{index} #EZ {let['name']} {let['type']} {let['value']} {let['body']}"
    if "proj" in record:
        projection = record["proj"]
        return f"{index} #EJ {projection['typeName']} {projection['idx']} {projection['struct']}"
    if "natVal" in record:
        return f"{index} #ELN {record['natVal']}"
    if "strVal" in record:
        return f"{index} #ELS {string_bytes(record['strVal'])}".rstrip()
    raise ConversionError(f"expression {index}: unknown kind {sorted(record)}")


def level_names(declaration):
    return " ".join(str(name) for name in declaration["levelParams"])


def definition_line(declaration):
    line = f"#DEF {declaration['name']} {declaration['type']} {declaration['value']} {level_names(declaration)}"
    return line.rstrip()


def inductive_line(record):
    types = record["inductive"]["types"]
    if len(types) != 1 or types[0]["numNested"] != 0:
        raise ConversionError(f"inductive type {types[0]['name']}: mutual or nested")
    inductive_type = types[0]
    constructors = {constructor["name"]: constructor for constructor in record["inductive"]["ctors"]}
    constructor_fields = []
    for constructor_name in inductive_type["ctors"]:
        constructor_fields.append(f"{constructor_name} {constructors[constructor_name]['type']}")
    parts = [
        "#IND",
        str(inductive_type["numParams"]),
        str(inductive_type["name"]),
        str(inductive_type["type"]),
        str(len(inductive_type["ctors"])),
        *constructor_fields,
        level_names(inductive_type),
    ]
    return " ".join(parts).rstrip()


def declaration_line(record):
    """The line of one declaration, or None for the records the text format leaves out."""
    for kind in ("def", "thm", "opaque"):
        if kind in record:
            return definition_line(record[kind])
    if "axiom" in record:
        axiom = record["axiom"]
        return f"#AX {axiom['name']} {axiom['type']} {level_names(axiom)}".rstrip()
    if "inductive" in record:
        return inductive_line(record)
    if "quot" in record:
        return "#QUOT"
    raise ConversionError(f"declaration: unknown kind {sorted(record)}")


def convert_record(record):
    if "meta" in record:
        version = record["meta"]["format"]["version"]
        if version != SUPPORTED_FORMAT_VERSION:
            raise ConversionError(f"format {version}, expected {SUPPORTED_FORMAT_VERSION}")
        return None
    if "in" in record:
        return name_line(record)
    if "il" in record:
        return level_line(record)
    if "ie" in record:
        return expression_line(record)
    return declaration_line(record)


def convert(input_lines):
    output_lines = []
    quotient_written = False
    for line_number, line in enumerate(input_lines, start=1):
        if not line.strip():
            continue
        try:
            converted = convert_record(json.loads(line))
        except (ConversionError, KeyError, ValueError) as error:
            raise ConversionError(f"line {line_number}: {error}") from error
        if converted == "#QUOT":
            if quotient_written:
                continue
            quotient_written = True
        if converted is not None:
            output_lines.append(converted)
    return output_lines


def main(arguments):
    if len(arguments) != 2:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    input_path, output_path = arguments
    with open(input_path, encoding="utf-8") as input_file:
        output_lines = convert(input_file)
    with open(output_path, "w", encoding="utf-8") as output_file:
        output_file.write("\n".join(output_lines) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except ConversionError as error:
        print(f"ndjson_to_text_export: {error}", file=sys.stderr)
        sys.exit(1)

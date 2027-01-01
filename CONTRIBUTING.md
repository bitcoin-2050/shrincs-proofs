# Contributing

Bug reports and small, focused fixes are welcome. Read this page first: a pull request that breaks one of these rules is closed without review.

These rules are for contributions from outside.

## Language models

You may use one as a tool. The change is still yours, and you answer for it:

- you know the language, and you could have written the change yourself;
- you have read every line, you know what it does and what it touches, and you can explain it without help;
- you write the pull request, the issues, the comments and the answers yourself, in your own words. If you quote a model, say so, and say why it matters;
- no agent opens a pull request or an issue, comments or reviews on its own;
- no tool is named as the author or a co-author of a commit.

A contribution that does not follow this can be closed without review. Your English does not need to be perfect.

## Before you write a proof

- Open an issue first, and wait for an answer.
- One pull request, one subject.
- No `sorry`, `admit`, `Admitted`, `axiom` or new assumption. A statement is never weakened to make a proof pass: change the proof, or say in the issue why the statement is wrong.
- No proof or code copied from another project, whatever its license. Name the work you learned from.

## Proofs

- Whole names, short lemmas, one fact per lemma. Comments say why.
- A new theorem goes into `theorems.json` and into the page of its block, in [proved](proved). What it rests on goes into `ASSUMPTIONS.md`.
- `python3 tools/proved_pages.py --write` then puts the lines of the links and the counts of the README right.

This must pass, and end with the list of the theorems:

```sh
python3 tools/check_proofs.py --crate ../shrincs-rs --library ../shrincs --aeneas <folder of Aeneas>
python3 -m unittest discover tests
```

## Commits

- Your real name, and a sign-off on each commit (`git commit -s`). It certifies the [Developer Certificate of Origin](https://developercertificate.org): the work is yours to give.
- A short subject that says what changed. The body says why.
- Your contribution is under the license of this repository.

## What gets closed

- Typo-only pull requests, badges, mass renames, dependency bumps nobody asked for.
- Changes with no issue, no test, or no reason given.
- Advertising, tokens, and requests for an airdrop or a listing.

No answer is promised within a given time, and a good patch can still be refused.

## Conduct

Talk about the code, not the person. Insults, harassment and spam get the account blocked.

## Security

Never open an issue for a vulnerability. See [SECURITY.md](SECURITY.md).

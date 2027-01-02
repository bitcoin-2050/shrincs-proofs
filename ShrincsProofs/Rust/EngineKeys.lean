/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the crate does when it asks its engine for a whole value, in the build that is read here: the default one, whose
engine does nothing whole. The crate always runs its steps. The folder `engines` of this repository has this file for
each other build, with the same theorems.
-/
import ShrincsProofs.Rust.KeySteps

open Aeneas Aeneas.Std Result
open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.KeySteps

theorem wots_tw_steps (hashes : tweakable.TweakableHash) (chainValues : Array (Array Std.U8 16#usize) 35#usize)
    (message : Array Std.U8 16#usize) (keyPair : wots.WotsTwKeyPair) :
    TwKeyGiven hashes chainValues message keyPair := by
  left
  unfold wots.wots_tw_public_key_from_signature twKeySteps
  rfl

theorem wots_c_steps (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
    (messageDigest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) :
    CKeyGiven hashes signature messageDigest leaf := by
  left
  unfold wots.wots_c_public_key_from_signature cKeySteps
  rfl

theorem xmss_steps (hashes : tweakable.TweakableHash) (leaf : Array Std.U8 16#usize) (keypairIndex : Std.U32)
    (tree : address.AddressPrefix) (authenticationPath : Array (Array Std.U8 16#usize) 9#usize) :
    XmssRootGiven hashes leaf keypairIndex tree authenticationPath := by
  left
  unfold trees.xmss_root_from_leaf
  rfl

theorem fors_steps (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (messageDigest : Array Std.U8 17#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32) :
    ForsKeyGiven hashes signature messageDigest tree keypairIndex := by
  left
  unfold trees.fors_public_key_from_signature
  rfl

end ShrincsProofs.Rust.KeySteps

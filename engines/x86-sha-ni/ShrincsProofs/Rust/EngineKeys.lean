/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the crate does when it asks its engine for a whole value, in the build of the crate with the feature `x86-sha-ni`:
neither of its engines does anything whole. The crate always runs its steps.
-/
import ShrincsProofs.Rust.KeySteps
import ShrincsProofs.Rust.StatelessAddresses

open Aeneas Aeneas.Std Result
open ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.StatelessAddresses
open ShrincsProofs.Rust.Chunks
open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.KeySteps

theorem wots_tw_steps (hashes : tweakable.TweakableHash) (chainValues : Array (Array Std.U8 16#usize) 35#usize)
    (message : Array Std.U8 16#usize) (keyPair : wots.WotsTwKeyPair) :
    TwKeyGiven hashes chainValues message keyPair := by
  left
  obtain ⟨keyAddress, keyAddress_is, _⟩ := value_of_spec (wots_tw_hash_spec keyPair.tree keyPair.keypair_index 0#u32)
  obtain ⟨publicKeyAddress, publicKeyAddress_is, _⟩ :=
    value_of_spec (wots_tw_public_key_spec keyPair.tree keyPair.keypair_index)
  unfold wots.wots_tw_public_key_from_signature twKeySteps whole_work.absent.TweakableHash.whole_key_from_signature
  simp only [keyAddress_is, publicKeyAddress_is, lift, bind_ok, uncurry_apply_pair]

theorem wots_c_steps (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
    (messageDigest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) :
    CKeyGiven hashes signature messageDigest leaf := by
  left
  obtain ⟨keyAddress, keyAddress_is, _⟩ := value_of_spec (wots_c_hash_spec leaf 0#u32)
  obtain ⟨publicKeyAddress, publicKeyAddress_is, _⟩ := value_of_spec (wots_c_public_key_spec leaf)
  unfold wots.wots_c_public_key_from_signature cKeySteps whole_work.absent.TweakableHash.whole_key_from_signature
  simp only [keyAddress_is, publicKeyAddress_is, as_chunks_is 16#usize _ (by simp), lift, bind_ok, uncurry_apply_pair]
  rfl

theorem xmss_steps (hashes : tweakable.TweakableHash) (leaf : Array Std.U8 16#usize) (keypairIndex : Std.U32)
    (tree : address.AddressPrefix) (authenticationPath : Array (Array Std.U8 16#usize) 9#usize) :
    XmssRootGiven hashes leaf keypairIndex tree authenticationPath := by
  left
  obtain ⟨leafAddress, leafAddress_is, _⟩ := value_of_spec (xmss_tree_spec tree 0#u32 0#u32)
  unfold trees.xmss_root_from_leaf whole_work.absent.TweakableHash.whole_climb
  simp only [leafAddress_is, lift, bind_ok, uncurry_apply_pair]

theorem fors_steps (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (messageDigest : Array Std.U8 17#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32) :
    ForsKeyGiven hashes signature messageDigest tree keypairIndex := by
  left
  unfold trees.fors_public_key_from_signature whole_work.absent.TweakableHash.whole_fors_key_from_signature
  simp only [bind_ok, uncurry_apply_pair]

end ShrincsProofs.Rust.KeySteps

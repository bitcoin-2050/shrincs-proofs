/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The addresses of the stateless path (`src/address.rs`), as Aeneas translated them: the 22 bytes of `Address.pack`
of BIP 363, with a layer of the hypertree and the index of a tree in this layer.
-/
import ShrincsProofs.Rust.Addresses

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.Addresses

namespace ShrincsProofs.Rust.StatelessAddresses

open bitcoin2050_shrincs

theorem wots_tw_hash_spec (tree : address.AddressPrefix) (keypairIndex chainIndex : Std.U32) :
    address.Address.wots_tw_hash tree keypairIndex chainIndex ⦃ result =>
      addressValues result
        = wotsTwHashAddress tree.height.val tree.index.val keypairIndex.val chainIndex.val 0 ⦄ := by
  unfold address.Address.wots_tw_hash
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem wots_tw_public_key_spec (tree : address.AddressPrefix) (keypairIndex : Std.U32) :
    address.Address.wots_tw_public_key tree keypairIndex ⦃ result =>
      addressValues result = wotsTwPublicKeyAddress tree.height.val tree.index.val keypairIndex.val ⦄ := by
  unfold address.Address.wots_tw_public_key address.Payload.UNUSED
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem xmss_tree_spec (tree : address.AddressPrefix) (treeHeight treeIndex : Std.U32) :
    address.Address.xmss_tree tree treeHeight treeIndex ⦃ result =>
      addressValues result = xmssTreeAddress tree.height.val tree.index.val treeHeight.val treeIndex.val ⦄ := by
  unfold address.Address.xmss_tree
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem fors_tree_spec (tree : address.AddressPrefix) (keypairIndex : Std.U32) (node : address.ForsNode) :
    address.Address.fors_tree tree keypairIndex node ⦃ result =>
      addressValues result = forsTreeAddress tree.height.val tree.index.val keypairIndex.val node.height.val
        node.index.val ⦄ := by
  unfold address.Address.fors_tree
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem fors_roots_spec (tree : address.AddressPrefix) (keypairIndex : Std.U32) :
    address.Address.fors_roots tree keypairIndex ⦃ result =>
      addressValues result = forsRootsAddress tree.height.val tree.index.val keypairIndex.val ⦄ := by
  unfold address.Address.fors_roots address.Payload.UNUSED
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

end ShrincsProofs.Rust.StatelessAddresses

module

public import Proofs.balanced_partition_entropy
import Proofs.entropy_decomposition
import Proofs.index_agreement_congruence
import Proofs.orbit_density_concentration

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {I I' J : Finset Nat_index_type} {j : ℕ}

def hypothesis_bundle_cocycle_weight_difference.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : hypothesis_bundle_cocycle_weight_difference J j) : hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j := (ω.residue_map_abbrev h, ω.residue_map_abbrev h')

theorem hypothesis_bundle_cocycle_weight_difference.split_function_injective (h : I ⊆ J) (h' : I' ⊆ J) (left_kernel_of_one_minus_eps : J ⊆ I ∪ I') :
    Function.Injective (hypothesis_bundle_cocycle_weight_difference.split h h' : hypothesis_bundle_cocycle_weight_difference J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (left_kernel_of_one_minus_eps n.2) with hn | hn
  · exact congrArg (fun η : hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : hypothesis_bundle_cocycle_weight_difference I j × hypothesis_bundle_cocycle_weight_difference I' j => η.2.1 i ⟨n, hn⟩) e

private theorem hypothesis_bundle_cocycle_weight_difference.eval_eq_iff_pointwise_relation {Y : tree_node_tree_pullback_submodule Nat_index_type} {ω ω' : hypothesis_bundle_cocycle_weight_difference I j} :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ ∀ i, Y (cast_succ_2 I (ω.1 i)) (cast_succ_2 I (ω'.1 i)) := by
  simp only [funext_iff, hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence, mk_word, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem hypothesis_bundle_cocycle_weight_difference.eval_inf_decomposition_indexed_norm_entropy_fiber_2 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I') (ω ω' : hypothesis_bundle_cocycle_weight_difference J j) :
    ω.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') = ω'.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') ↔
      (ω.residue_map_abbrev h).approximation_step_frobenius_approximation_convergence Y = (ω'.residue_map_abbrev h).approximation_step_frobenius_approximation_convergence Y ∧ (ω.residue_map_abbrev h').approximation_step_frobenius_approximation_convergence Y' = (ω'.residue_map_abbrev h').approximation_step_frobenius_approximation_convergence Y' := by
  rw [← hypothesis_bundle_cocycle_weight_difference.eval_eq_iff_restricted_eval_eq h hY, ← hypothesis_bundle_cocycle_weight_difference.eval_eq_iff_restricted_eval_eq h' hY']
  simp only [hypothesis_bundle_cocycle_weight_difference.eval_eq_iff_pointwise_relation]
  exact forall_and

private theorem image_card_product_bound (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I') :
    #(univ.image (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') : hypothesis_bundle_cocycle_weight_difference J j → admissible_sequence_structure J j)) ≤
      #(univ.image (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y : hypothesis_bundle_cocycle_weight_difference I j → admissible_sequence_structure I j)) *
        #(univ.image (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y' : hypothesis_bundle_cocycle_weight_difference I' j → admissible_sequence_structure I' j)) := by
  let pair (ω : hypothesis_bundle_cocycle_weight_difference J j) := ((ω.residue_map_abbrev h).approximation_step_frobenius_approximation_convergence Y, (ω.residue_map_abbrev h').approximation_step_frobenius_approximation_convergence Y')
  have hfac : Function.FactorsThrough (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (Y ⊓ Y')) pair := fun ω ω' e =>
    (hypothesis_bundle_cocycle_weight_difference.eval_inf_decomposition_indexed_norm_entropy_fiber_2 h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem image_card_pos (hj : #I ≤ j) (Y : tree_node_tree_pullback_submodule Nat_index_type) :
    (0 : ℝ) < #(univ.image (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y : hypothesis_bundle_cocycle_weight_difference I j → admissible_sequence_structure I j)) :=
  have := hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem subadditivity_bound_indexed_norm_entropy_fiber (I I' : Finset Nat_index_type) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : tree_node_tree_pullback_submodule Nat_index_type, Y.is_pull_family I → Y'.is_pull_family I' →
      entropy_of_partition (Y ⊓ Y') (I ∪ I') j ≤ entropy_of_partition Y I j + entropy_of_partition Y' I' j ∧
      entropy_of_partition Y I j + entropy_of_partition Y' I' j ≤ entropy_of_partition (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := approximation_bound_indexed_norm_entropy_fiber I
  obtain ⟨C', hC'⟩ := approximation_bound_indexed_norm_entropy_fiber I'
  obtain ⟨C'', hC''⟩ := approximation_bound_indexed_norm_entropy_fiber (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [entropy_of_partition, entropy_of_partition, entropy_of_partition, ← Real.log_mul (image_card_pos hI Y).ne' (image_card_pos hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (image_card_pos hj _)
      (Nat.cast_le.2 (image_card_product_bound subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [entropy_additive_disjoint hd hY hY'] at h₃
    linarith

private theorem of_special_eq : entropy_of_partition (submodule_family_from_aux I) I j = fiber_weighted_sum I j := by
  have hinj : Function.Injective (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence (submodule_family_from_aux I) : hypothesis_bundle_cocycle_weight_difference I j → admissible_sequence_structure I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [cast_succ_2] using nonzero_eval_subtype.agrees_on_finset_iff.1 (hypothesis_bundle_cocycle_weight_difference.eval_eq_iff_pointwise_relation.1 e i) n n.2
  rw [entropy_of_partition, card_image_of_injective _ hinj, card_univ, fiber_weighted_sum]

private theorem upper_bound_indexed_norm_entropy_fiber (hj : #I ≤ j) (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition Y I j ≤ fiber_weighted_sum I j :=
  Real.log_le_log (image_card_pos hj Y) (Nat.cast_le.2 card_image_le)

private theorem card_pos_indexed_norm_entropy_fiber (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists hj))

private theorem multiset_card_upper_bound_via_fibers : Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) ≤ Fintype.card (indexed_fin_tuple I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : hypothesis_bundle_cocycle_weight_difference I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem product_card_bound_disjoint (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) * Fintype.card (hypothesis_bundle_cocycle_weight_difference I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (hypothesis_bundle_cocycle_weight_difference (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := subadditivity_bound_indexed_norm_entropy_fiber I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have left_kernel_of_one_minus_eps : #(I ∪ I') ≤ j := by omega
  have hI := card_pos_indexed_norm_entropy_fiber ((card_le_card subset_union_left).trans left_kernel_of_one_minus_eps)
  have hI' := card_pos_indexed_norm_entropy_fiber ((card_le_card subset_union_right).trans left_kernel_of_one_minus_eps)
  have h := (hC j left_kernel_of_one_minus_eps (submodule_family_from_aux I) (submodule_family_from_aux I') le_rfl le_rfl).2
  rw [of_special_eq, of_special_eq] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have nonvanishing_log_representation : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (card_pos_indexed_norm_entropy_fiber left_kernel_of_one_minus_eps)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (card_pos_indexed_norm_entropy_fiber left_kernel_of_one_minus_eps).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (upper_bound_indexed_norm_entropy_fiber left_kernel_of_one_minus_eps _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem approximate_product_decomposition (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (left_kernel_of_one_minus_eps : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (hypothesis_bundle_cocycle_weight_difference J j) ≤
        lo * (Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) * Fintype.card (hypothesis_bundle_cocycle_weight_difference I' j)) ∧
      (hi : ℝ) * (Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) * Fintype.card (hypothesis_bundle_cocycle_weight_difference I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (hypothesis_bundle_cocycle_weight_difference J j) ∧
      ∀ (a : hypothesis_bundle_cocycle_weight_difference I j) (a' : hypothesis_bundle_cocycle_weight_difference I' j),
        #{c | ∃ ω : hypothesis_bundle_cocycle_weight_difference J j, ((g c).1 • ω.residue_map_abbrev h, (g c).2 • ω.residue_map_abbrev h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := left_kernel_of_one_minus_eps.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := product_card_bound_disjoint hd
  let D := Fintype.card (indexed_fin_tuple I) * Fintype.card (indexed_fin_tuple I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have union_card_bound_2 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (hypothesis_bundle_cocycle_weight_difference I j) * Fintype.card (hypothesis_bundle_cocycle_weight_difference I' j) with hN
  have valuation_bound_submodule_2 : 0 < N :=
    mul_pos (card_pos_indexed_norm_entropy_fiber ((card_le_card h).trans union_card_bound_2)) (card_pos_indexed_norm_entropy_fiber ((card_le_card h').trans union_card_bound_2))
  have h_nonneg_product_9 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul multiset_card_upper_bound_via_fibers multiset_card_upper_bound_via_fibers
  let p : ℝ := Fintype.card (hypothesis_bundle_cocycle_weight_difference (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (card_pos_indexed_norm_entropy_fiber union_card_bound_2) valuation_bound_submodule_2
  have h_prime_contains : p * N = Fintype.card (hypothesis_bundle_cocycle_weight_difference (I ∪ I') j) := div_mul_cancel₀ _ valuation_bound_submodule_2.ne'
  have h_diff_determinant : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div valuation_bound_submodule_2, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := orbit_density_selection.log_cardinality_inequality hk valuation_bound_submodule_2 h_nonneg_product_9 h_diff_determinant
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := orbit_density_selection.product_action_density_concentration (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨hypothesis_bundle_cocycle_weight_difference.split h h', hypothesis_bundle_cocycle_weight_difference.split_function_injective h h' left_kernel_of_one_minus_eps⟩) (p := p) (by rw [card_map, card_univ, h_prime_contains])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← h_prime_contains, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) valuation_bound_submodule_2.le
  · rw [← h_prime_contains, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) valuation_bound_submodule_2.le
  · convert hg (a, a') using 4
    simp [hypothesis_bundle_cocycle_weight_difference.split]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber

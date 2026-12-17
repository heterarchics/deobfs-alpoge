module

public import Proofs.unit_subobject_action

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M) {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem cancel_pi_left_right (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.left_cancellation_filtration_shift_and_stabilization fun a => G.right_cancellation_x (h a)

theorem product_expansion_via_structure_constants (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound G.one_minus_sum_pi_tendsto_zero ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (finite_strict_complete_distance.step_norm_mul_bound _ _).1.trans (finite_strict_complete_distance.step_norm_mul_bound _ _).2

theorem single_support_product (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [product_expansion_via_structure_constants G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem vanishing_product_all_components (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := product_expansion_via_structure_constants G ∅ fun d _ => h d

theorem pi_mul_eq_zero_of_not_mem {s : Set ℤ} (h : sub_of_unit f ≤ sub_of_unit (G.probability_x s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s)).1 h, ← mul_assoc, orthogonal_decomposition_probabilistic_independence_bounds.probability_x, G.lift_left_action, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem pi_mul_eq_zero_of_ge_bound {c a : ℤ} (h : sub_of_unit f ≤ G.lower_tail_sup c) (ha : c ≤ a) : G.π a * f = 0 :=
  pi_mul_eq_zero_of_not_mem G (h.trans (G.lower_tail_eq_indicator_icio c).le) (by simpa using ha)

theorem pi_mul_eq_zero_of_lt_bound {c a : ℤ} (h : sub_of_unit f ≤ G.upper_tail_sup c) (ha : a < c) : G.π a * f = 0 :=
  pi_mul_eq_zero_of_not_mem G (h.trans (G.upper_tail_eq_indicator_icci c).le) (by simpa using ha)

theorem pi_sandwich_scalar_action (φ ψ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (G.over_of_apply φ * f * G.over_of_apply ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.over_of_apply φ * f * G.over_of_apply ψ) * G.π b = G.π a * G.over_of_apply φ * f * (G.over_of_apply ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.lift_left_action, G.lift_right_action, smul_mul_assoc, smul_mul_smul_comm]

theorem stab_of_scalar_action (φ : ℤ → K) (j : ℤ) : Stab (G.over_of_apply φ) (G.upper_tail_sup j) :=
  (G.upper_filter_eval _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.lift_right_action]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 _ _ _).trans (G.pi_le_upper_tail hl))

theorem dual_ideal_neg_index (i : ℤ) : G.reversed_filtration.lower_tail_sup i = G.upper_tail_sup (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.pi_le_upper_tail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [orthogonal_decomposition_probabilistic_independence_bounds.reversed_filtration]))

theorem dual_pi_neg_index (i : ℤ) : G.reversed_filtration.π (-i - 1) = G.π i := by simp [orthogonal_decomposition_probabilistic_independence_bounds.reversed_filtration]

theorem dual_scalar_action_reflect (φ : ℤ → K) : G.reversed_filtration.over_of_apply φ = G.over_of_apply fun i => φ (-i - 1) := G.right_cancellation_x fun i => by
  rw [G.lift_right_action, ← dual_pi_neg_index, G.reversed_filtration.lift_right_action]

theorem ideal_index_difference_eq_valuation (i : ℤ) : finite_strict_complete_distance.log_cubed_bound (G.upper_tail_sup i) - finite_strict_complete_distance.log_cubed_bound (G.upper_tail_sup (i + 1)) = finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π i)) := by
  have := finite_strict_complete_distance.step_norm_orthogonal_additivity (G.idem i) (G.indicator_idempotent_filtration_shift_and_stabilization (Set.Ici (i + 1)))
    (pi_mul_eq_zero_of_not_mem G le_rfl (by simp)) (by rw [G.indicator_mul_pi_indicator_submodule_annihilator, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.indicator_icci_difference i)] at this
  rw [G.upper_tail_eq_indicator_icci, G.upper_tail_eq_indicator_icci, support_eq_lifted_degree_bound, support_eq_lifted_degree_bound, support_eq_lifted_degree_bound, this, add_sub_cancel_right]

theorem exists_g_scaling_functional {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lower_tail_sup i)) :
    ∃ G' : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G'.upper_tail_sup i = P i) ∧ ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i := by
  have h_log_cubed_eq_2 : ∀ i, finite_strict_complete_distance.log_cubed_bound (P i) = finite_strict_complete_distance.log_cubed_bound (G.upper_tail_sup i) := fun i => by
    linarith [finite_strict_complete_distance.compl_measure_additivity (c i), finite_strict_complete_distance.compl_measure_additivity (G.ker_range_is_compl i)]
  refine orthogonal_decomposition_probabilistic_independence_bounds.summable_chains_give_filtration anti G.lower_tail_monotone c ?_ ?_ (by simpa only [h_log_cubed_eq_2, ideal_index_difference_eq_valuation] using G.sq)
  · have lim := valued_complete_lattice.val_monotone_tendsto_iSup (a := fun i => G.upper_tail_sup (-i)) fun i j h => G.upper_tail_antitone (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.upper_tail_sup, G.upper_filtration_sup_is_top] at lim
    exact finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top
      (le_of_tendsto' lim fun i => (h_log_cubed_eq_2 (-i)).ge.trans (finite_strict_complete_distance.rank_mono_x (le_iSup P (-i))))
  · have lim := valued_complete_lattice.val_antitone_tendsto_iInf G.upper_tail_antitone
    rw [G.upper_filtration_inf_is_bot, valued_complete_lattice.val_bot] at lim
    exact valued_complete_lattice.val_nonpos_eq_bot (ge_of_tendsto' lim fun i => (finite_strict_complete_distance.rank_mono_x (iInf_le P i)).trans (h_log_cubed_eq_2 i).le)

section Pair
variable {G} {G' : orthogonal_decomposition_probabilistic_independence_bounds M} (h : ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i)
include h

theorem pi_mul_prime_pi_eq_zero {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  pi_mul_eq_zero_of_ge_bound G ((G'.pi_le_lower_tail hab).trans (h a).le) le_rfl

theorem pi_idempotent_triple (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← single_support_product G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [pi_mul_prime_pi_eq_zero h hd, zero_mul]
  · rw [mul_assoc, pi_mul_prime_pi_eq_zero (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem w_eq_one_of_pi_relation (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.right_cancellation_x fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, pi_idempotent_triple h, one_mul]

theorem annihilator_of_u_eq_prime_ideal (i : ℤ) : (G.upper_tail_sup i).map_algEndo u = G'.upper_tail_sup i := by
  rw [G.upper_filter_eval]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ support_mul_le_left _ _) ?_
  rw [hu]
  exact (congrArg sub_of_unit (pi_idempotent_triple (fun i => (h i).symm) l)).ge.trans (support_mul_le_left _ _)

theorem pi_mul_u_pi_eq_zero {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, pi_mul_prime_pi_eq_zero h hab, zero_mul]

theorem pi_mul_u_pi_idempotent (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, pi_idempotent_triple h]

omit hu in
theorem pi_product_vanishes_when_order_reversed (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := vanishing_product_all_components G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, pi_mul_prime_pi_eq_zero (fun i => (h i).symm) hab, mul_zero]
  · rw [G.greedy_orthogonal_outside a d hd, zero_mul, zero_mul]
end Pair

end entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure

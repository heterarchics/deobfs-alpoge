module
public import Proofs.unit_subobject_action

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M) {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem pi_separation_implies_eq (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.left_cancellation_generators fun a => G.right_cancellation_generators fun b => h a b

theorem product_zero_from_all_projections (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine norm_zero_of_tendsto_zero_bound G.trace_complement_tendsto_zero (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (finite_strict_complete_distance.seminorm_submultiplicative _ _).1.trans (finite_strict_complete_distance.seminorm_submultiplicative _ _).2

theorem product_expansion_dual_module_derivation_divided_power (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine product_zero_from_all_projections G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.pi_sum_mul_pi_eq_pi hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.multidim_character_sum c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem single_projection_isolation (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (product_expansion_dual_module_derivation_divided_power G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem valuation_bound_implies_annihilation {s : Set ℤ} (h : proj_first_component f ≤ proj_first_component (G.probability_x s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s)).1 h, ← mul_assoc, orthogonal_decomposition_probabilistic_independence_bounds.probability_x, orthogonal_decomposition_probabilistic_independence_bounds.left_mul_pi_as_smul]
  simp [ha]

theorem pi_mul_eq_zero_of_ge_bound {c a : ℤ} (h : proj_first_component f ≤ G.lower_tail_sup c) (ha : c ≤ a) : G.π a * f = 0 :=
  valuation_bound_implies_annihilation G (h.trans (G.lower_tail_eq_indicator_icio c).le) (by simpa using ha)

theorem pi_mul_eq_zero_of_lt_bound {c a : ℤ} (h : proj_first_component f ≤ G.upper_tail_sup c) (ha : a < c) : G.π a * f = 0 :=
  valuation_bound_implies_annihilation G (h.trans (G.upper_tail_eq_indicator_icci c).le) (by simpa using ha)

theorem scalar_action_commutation (φ ψ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (G.of_Over_pair φ * f * G.of_Over_pair ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.left_mul_pi_as_smul, smul_mul_assoc]
  rw [mul_assoc _ (G.of_Over_pair ψ), G.right_mul_pi_as_smul, mul_smul_comm, smul_smul]

theorem stabilizer_of_shift (φ : ℤ → K) (j : ℤ) : Stab (G.of_Over_pair φ) (G.upper_tail_sup j) := by
  refine G.stab_of_distinguished (fun i => ?_) φ
  show (G.upper_tail_sup j).sub_map_by_endomorphism (G.π i) ≤ G.upper_tail_sup j
  rw [G.action_formula_filtration_shift_and_stabilization_2]
  refine iSup₂_le fun l hl => ?_
  rw [G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
  split_ifs
  exacts [G.pi_le_upper_tail (by omega), (support_eq_bot_iff_x.2 rfl).trans_le bot_le]

theorem index_negation_symmetry (i : ℤ) : G.reversed_projection.lower_tail_sup i = G.upper_tail_sup (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.pi_le_upper_tail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection]))
theorem projection_index_shift (i : ℤ) : G.reversed_projection.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem reversed_function_action (φ : ℤ → K) : G.reversed_projection.of_Over_pair φ = G.of_Over_pair fun i => φ (-i - 1) := G.reversed_projection.right_cancellation_generators fun i => by
  simp [orthogonal_decomposition_probabilistic_independence_bounds.right_mul_pi_as_smul, orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection]

theorem valuation_difference_identity (i : ℤ) : finite_strict_complete_distance.theta_log_map (G.upper_tail_sup i) - finite_strict_complete_distance.theta_log_map (G.upper_tail_sup (i + 1)) = finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := by
  rw [G.upper_tail_eq_indicator_icci, G.upper_tail_eq_indicator_icci, norm_eval_eq_apply, norm_eval_eq_apply, norm_eval_eq_apply, eq_add_of_sub_eq (G.ici_indicator_difference i),
    finite_strict_complete_distance.seminorm_orthogonal_idempotent_additivity (G.idem i) (G.indicator_idempotent_filtration_shift_and_stabilization (Set.Ici (i + 1))) (by simp [orthogonal_decomposition_probabilistic_independence_bounds.probability_x, orthogonal_decomposition_probabilistic_independence_bounds.left_mul_pi_as_smul])
      (by simp [orthogonal_decomposition_probabilistic_independence_bounds.indicator_pi_mul_pi])]
  ring

theorem complement_pair_existence {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lower_tail_sup i)) :
    ∃ G' : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G'.upper_tail_sup i = P i) ∧ ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i := by
  have h_log_cubed_eq : ∀ i, finite_strict_complete_distance.theta_log_map (P i) = finite_strict_complete_distance.theta_log_map (G.upper_tail_sup i) := fun i => by
    linarith [finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (c i), finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G.is_compl i)]
  have small : ∀ H : orthogonal_decomposition_probabilistic_independence_bounds M, Tendsto (fun i => finite_strict_complete_distance.theta_log_map (H.upper_tail_sup i)) atTop (𝓝 0) := fun H => by
    simpa only [H.inf_projection_is_bot, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_bot_zero] using valued_complete_lattice.antitone_val_tendsto_iInf H.antitone_filtration_shift_and_stabilization
  refine orthogonal_decomposition_probabilistic_independence_bounds.exists_g_from_complementary_antitone_chain anti G.monotone_filtration_shift_and_stabilization c ?_ ?_ (by simpa only [h_log_cubed_eq, valuation_difference_identity G] using G.sq)
  · refine top_le_iff.1 (finite_strict_complete_distance.rank_le_of_tendsto_zero (small G.reversed_projection) (.of_forall fun i => ?_))
    rw [orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection_value, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact valued_complete_lattice.nonpositive_implies_bot (ge_of_tendsto (small G)
      (.of_forall fun i => (finite_strict_complete_distance.rank_monotone_in_naturals (iInf_le P i)).trans (h_log_cubed_eq i).le))

section Pair
variable {G} {G' : orthogonal_decomposition_probabilistic_independence_bounds M} (h : ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i)
include h

theorem pi_mul_prime_pi_eq_zero {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  pi_mul_eq_zero_of_ge_bound G ((G'.pi_le hab).trans (h a).le) le_rfl

private theorem cross_projection_vanishing {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  pi_mul_eq_zero_of_ge_bound G' ((G.pi_le (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem idempotent_projection_triple (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (single_projection_isolation G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [pi_mul_prime_pi_eq_zero h hd]
  · simp [mul_assoc, cross_projection_vanishing h hd]

variable {u w : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem central_element_is_unit (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.right_cancellation_generators fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, idempotent_projection_triple h]

theorem u_preserves (i : ℤ) : (G.upper_tail_sup i).sub_map_by_endomorphism u = G'.upper_tail_sup i := by
  obtain ⟨w, hw⟩ := G'.exists_unit_matching_right_action G.π
  have log_cubed_bound := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G'.is_compl i)
  rw [h i] at log_cubed_bound
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 ?_ ?_
  · rw [G.action_formula_filtration_shift_and_stabilization_2]
    exact iSup₂_le fun l hl => by rw [hu]; exact (support_mul_le_left _ _).trans (G'.pi_le_upper_tail hl)
  · calc finite_strict_complete_distance.theta_log_map (G'.upper_tail_sup i) = finite_strict_complete_distance.theta_log_map (((G.upper_tail_sup i).sub_map_by_endomorphism u).sub_map_by_endomorphism w) := by
          rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, central_element_is_unit h hu hw, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one]
          linarith [finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G.is_compl i)]
      _ ≤ _ := finite_strict_complete_distance.rank_annihilator_le_rank _ _

theorem pi_product_vanishes_below {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, pi_mul_prime_pi_eq_zero h hab, zero_mul]
theorem pi_idempotent_with_u (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, idempotent_projection_triple h]

omit hu in
theorem w_product_vanishes_below (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine product_zero_from_all_projections G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.multidim_character_sum a d (by omega)]
  · simp [mul_assoc, cross_projection_vanishing h hd]
end Pair

end entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure

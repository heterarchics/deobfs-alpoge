module
public import Proofs.projection_module_properties
public import Proofs.field_sieve_reduction_map
public import Proofs.field_sieve_construction
public import Proofs.cone_variance_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.cone_lower_bound_field_galois_approximation (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) (B : partition_block) :
    -additive_combinatorics_sieve.Cone.lift_sum_formula P n a ≤ fin_sum_inclusion (w.omega_is_good.span_membership_set P n a E) (B.neg_2 (w.A.res P)) :=
  w.omega_is_good.cone_lower_bound_field_galois_approximation P hP ha hE B

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.jacobian_distance_inequality {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) (B : partition_block) :
    sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.truncated_composition_in_kernel P (J.Y X)) (w.truncated_composition_in_kernel P (B.neg_2 w.W)) ≤
      sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.W) ^ 2 + 2 * single_weight_integral_sum sc.n a) := by
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid (Finset.mem_coe.2 hP)
  obtain ⟨E, h_e_eq_zero⟩ := w.v_mod_p_reduction hSp (n := sc.n) (β := β) hX
  have hE : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => inv_apply_2 (w.ext_galois_basis β) (X o)) := by
    refine good_reduction_condition_field_sieve_construction.mono h_e_eq_zero ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_find_spec_3 : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
    have height_product_bound_height_invariance_and_dependence := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
    have log_height_nonneg_2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec_3
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.omega_is_good.span_membership_set P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.truncated_composition_in_kernel P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have h_main_bound_2 : w.truncated_composition_in_kernel P (B.neg_2 w.W) = B.neg_2 (w.A.res P) := by
    unfold partition_block.neg_2
    rw [w.projection_is_module_homogeneous hSp, w.eval_sum_eq_sum_res hSp]
  have hnB : p_adic_norm_formula (B.neg_2 (w.A.res P)) = p_adic_norm_formula (B.neg_2 w.W) := by
    rw [← h_main_bound_2]; exact (w.projection_preserves_norm_and_component hSp _).2
  rw [h_main_bound_2]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have top_val_eq : additive_combinatorics_sieve.Cone.lift_sum_formula P sc.n a = single_weight_integral_sum sc.n a :=
    cone_integral_equals_full_integral w.implies_cohomological_bound_hypotheses_3 P J.iterative_join.1 J.supp (sc.scaled_component_has P hP).1
  have hpos : -single_weight_integral_sum sc.n a ≤ fin_sum_inclusion c (B.neg_2 (w.A.res P)) := by
    subst hc
    have h := w.cone_lower_bound_field_galois_approximation P h7 J.iterative_join (good_reduction_condition_field_sieve_construction.equiv_extension_preserves_injectivity hE) B
    rw [top_val_eq] at h
    exact h
  have hnc : p_adic_norm_formula c ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle c (w.truncated_composition_in_kernel P (J.Y X)) 0
    have h_coeff_eq_15 : dist c (w.truncated_composition_in_kernel P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : p_adic_norm_formula c = dist c 0 := rfl
    have hr0 : p_adic_norm_formula (w.truncated_composition_in_kernel P (J.Y X)) = dist (w.truncated_composition_in_kernel P (J.Y X)) 0 := rfl
    have hr : p_adic_norm_formula (w.truncated_composition_in_kernel P (J.Y X)) = p_adic_norm_formula (J.Y X) := (w.projection_preserves_norm_and_component hSp _).2
    linarith
  have hdc : dist c (B.neg_2 (w.A.res P)) ≤
      √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.W) ^ 2 + 2 * single_weight_integral_sum sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure, hnB]
    have h0 := norm_nonneg_normed_cone_structure_3 c
    nlinarith
  calc dist (w.truncated_composition_in_kernel P (J.Y X)) (B.neg_2 (w.A.res P))
      ≤ dist (w.truncated_composition_in_kernel P (J.Y X)) c + dist c (B.neg_2 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + p_adic_norm_formula (B.neg_2 w.W) ^ 2 + 2 * single_weight_integral_sum sc.n a) :=
        add_le_add h1 hdc

end additive_combinatorics_sieve.Field.field_galois_approximation

module
public import Proofs.field_sieve_construction
public import Proofs.projection_module_properties
public import Proofs.house_bound_representation
public import Proofs.field_ext_decoding_bound
public import Proofs.cone_integral_sieve
public import Proofs.convex_sum_rearrangement

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_decoding_with_small_error (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : saturation_set → ZMod ((P : ℕ) ^ n))
      (Q : saturation_set → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → uniform_ball w.D q),
      Function.Injective dec ∧ proper_analytic_action_data (pair_height_add E Q) ∧
        w.good_reduction_condition_field_sieve_construction P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.twisted_module_map β X) ∧
        probability_x (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let S_maps_basis_into_U : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have h_det_unit : proper_analytic_action_data (fun o (_ : Unit) => X o) := equiv_preserves_valid_config hX (S_maps_basis_into_U _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, h_main_bound_2, hU, -, hpr⟩ :=
    field_ext_pigeonhole_decoding w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) h_det_unit (loc_const ())
      (loc_implies_indep_trivial h_det_unit.1) hP (n := n) (fun _ => hm)
  have hUp : proper_analytic_action_data (pair_height_add (E ()) (Q ())) := by
    exact equiv_preserves_valid_config hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨joint_valid_implies_component_valid hUp, le_trans (density_monotone_equidistribution_zeta_properties_3 ?_) (hpr ())⟩,
    hpr ()⟩
  intro o kernel_nonzero heq
  apply kernel_nonzero
  show E () o = w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (X o))
  rw [heq, h_main_bound_2]

theorem decoding_composition_invariance {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (h_frobenius_defect_eq : Function.Injective dec)
    (E : saturation_set → Γ) (Q : saturation_set → Θ) :
    gamma_condition W (fun o => dec (E o, Q o)) = gamma_condition W (pair_height_add E Q) := by
  refine W_eq_of_mutual_equiv (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact h_frobenius_defect_eq h

theorem main_construction_data_additive_combinatorics_sieve.independent_cone_integral_identity (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Δ : Type} {Z : saturation_set → Δ}
    (h_indep_15 : Indep E Z) : fin_sum_inclusion (gamma_condition (w.A.res P) (pair_height_add E Z)) (w.omega_is_good.span_membership_set P n a E) = additive_combinatorics_sieve.Cone.lift_sum_formula P n a :=
  w.omega_is_good.independent_cone_integral_identity P hP ha hE h_indep_15

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.approximate_closeness_with_error_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P sc.n a E) ≤ sc.e) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P sc.n a E) ≤ sc.e ∧
      |fin_sum_inclusion (gamma_condition (w.A.res P) X) (w.omega_is_good.span_membership_set P sc.n a E) - single_weight_integral_sum sc.n a| ≤
        (p_adic_norm_formula (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.degree_bound_under_map_over_morphism
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hτ := sc.tau_positive
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_exists_bounded : sc.lo ≤ P := (sc.scaled_component_has P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have log_height_nonneg_2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 h_diag) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have height_product_bound_height_invariance_and_dependence := J.hat
  have h_strict_witness : sc.Y ^ sc.n ≤ sc.τ * q := by
    have eval_sum_result : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have h_loc_component := sc.tau_le_bound_2
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have integrality_iff_real_cast : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, shifted_polynomial_power, dec, hinj, h_adjoin_le_q, span_eps_eq_span_h, h_crt_encoding⟩ := existence_of_decoding_with_small_error w (β := β) hSp hX integrality_iff_real_cast
  have g_nonzero_tau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨span_eps_eq_span_h.1, le_trans span_eps_eq_span_h.2 g_nonzero_tau⟩), ?_⟩
  have h_card_bound_6 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have equidist_seq : Indep E shifted_polynomial_power := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_adjoin_le_q).2.2
  have sub_unit_val_eq_one := w.independent_cone_integral_identity P h_card_bound_6 J.iterative_join (joint_valid_implies_component_valid h_adjoin_le_q) equidist_seq
  rw [cone_integral_equals_full_integral w.implies_cohomological_bound_hypotheses_3 P J.iterative_join.1 J.supp h_exists_bounded, ← decoding_composition_invariance (w.A.res P) dec hinj E shifted_polynomial_power] at sub_unit_val_eq_one
  have term_gepkrj : Loc (fun o => dec (E o, shifted_polynomial_power o)) := h_adjoin_le_q.1.comp dec
  have hcard : Real.log (Fintype.card (uniform_ball w.D q)) ≤ sc.T := by
    rw [w.card_finite_type_eq_q_pow]; push_cast; rw [Real.log_pow]; exact J.log_q_le_t
  have h_bound_scaled : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ valuation_subring_integral]; nlinarith
  have h_r_le_r_pow4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_bound_scaled 4
  have p_pow_n_div_q_bound : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have bound_exists := local_zeta_distance_bound (w.A.res P) hX.1 term_gepkrj h_crt_encoding p_pow_n_div_q_bound hcard
  have bilinear_form_sub_left := small_parameter_bound hT he he1 (by positivity) (le_trans g_nonzero_tau h_loc_component)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.omega_is_good.span_membership_set P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at sub_unit_val_eq_one
  have hnc : p_adic_norm_formula (c) ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle (c) (w.truncated_composition_in_kernel P (J.Y X)) 0
    have h_coeff_eq_15 : dist (c) (w.truncated_composition_in_kernel P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨span_eps_eq_span_h.1, le_trans span_eps_eq_span_h.2 g_nonzero_tau⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : p_adic_norm_formula (w.truncated_composition_in_kernel P (J.Y X)) = p_adic_norm_formula (J.Y X) := (w.projection_preserves_norm_and_component hSp (J.Y X)).2
    have hr' : dist (w.truncated_composition_in_kernel P (J.Y X)) 0 = p_adic_norm_formula (J.Y X) := hr
    calc p_adic_norm_formula (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.truncated_composition_in_kernel P (J.Y X)) + dist (w.truncated_composition_in_kernel P (J.Y X)) 0 := distance_triangle_ineq
      _ ≤ sc.e + p_adic_norm_formula (J.Y X) := add_le_add h_coeff_eq_15 hr'.le
      _ = p_adic_norm_formula (J.Y X) + sc.e := add_comm _ _
  have habs := entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx (c) (gamma_condition (w.A.res P) X)
    (gamma_condition (w.A.res P) fun o => dec (E o, shifted_polynomial_power o))
  rw [hermitian_trace_form_symmetric (c), hermitian_trace_form_symmetric (c), sub_unit_val_eq_one] at habs
  have hdist : dist (gamma_condition (w.A.res P) X) (gamma_condition (w.A.res P) fun o => dec (E o, shifted_polynomial_power o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * mutual_info_fano_fintype ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := bound_exists
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have submatrix_from_rows : 0 ≤ p_adic_norm_formula (J.Y X) + sc.e := by have := norm_nonneg_normed_cone_structure_3 (J.Y X); linarith
  calc _ ≤ p_adic_norm_formula (c) * dist (gamma_condition (w.A.res P) X)
        (gamma_condition (w.A.res P) fun o => dec (E o, shifted_polynomial_power o)) := habs
    _ ≤ (p_adic_norm_formula (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg submatrix_from_rows

end additive_combinatorics_sieve.Field.field_galois_approximation

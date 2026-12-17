module
public import Proofs.field_sieve_construction
public import Proofs.projection_contraction_props
public import Proofs.repr_coefficient_house_bound
public import Proofs.field_ext_transfer
public import Proofs.cone_integral_sieve_approx
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_decoding_with_small_error (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : product_finite_type → ZMod ((P : ℕ) ^ n))
      (Q : product_finite_type → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → vec_mod_q w.D q),
      Function.Injective dec ∧ uniform_random_variable (shifted_pair E Q) ∧
        w.good_reduction_condition_field_sieve_construction P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.twisted_module_map β X) ∧
        probability_x (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let C_eps_plus_T_pow_plus_r2_term_plus_exp : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have h_det_unit : uniform_random_variable (fun o (_ : Unit) => X o) := indep_equiv_map hX (C_eps_plus_T_pow_plus_r2_term_plus_exp _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, h_main_bound_3, hU, -, hpr⟩ :=
    field_ext_pigeonhole_decoding w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) h_det_unit (loc_const ())
      (indep_trivial h_det_unit.1) hP (n := n) (fun _ => hm)
  have hUp : uniform_random_variable (shifted_pair (E ()) (Q ())) := by
    exact indep_equiv_map hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨indep_fst hUp, le_trans (entropy_monotone_in_event ?_) (hpr ())⟩,
    hpr ()⟩
  intro o kernel_nonzero_2 heq
  apply kernel_nonzero_2
  show E () o = w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (X o))
  rw [heq, h_main_bound_3]

theorem decoding_composition_invariance {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (h_frobenius_defect_eq : Function.Injective dec)
    (E : product_finite_type → Γ) (Q : product_finite_type → Θ) :
    kernel_quotient_path_construction W (fun o => dec (E o, Q o)) = kernel_quotient_path_construction W (shifted_pair E Q) := by
  refine W_eq_of_mutual_equiv (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact h_frobenius_defect_eq h

theorem main_construction_data_additive_combinatorics_sieve.independent_cone_integral_identity (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) {Δ : Type} {Z : product_finite_type → Δ}
    (h_indep_29 : Indep E Z) : inner_product_form (kernel_quotient_path_construction (w.A.res P) (shifted_pair E Z)) (w.omega_is_good.parallel_set P n a E) = additive_combinatorics_sieve.Cone.top_val P n a :=
  w.omega_is_good.independent_cone_integral_identity P hP ha hE h_indep_29

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.approximate_closeness_with_error_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
      dist (w.residual_map P (J.Y X)) (w.omega_is_good.parallel_set P sc.n a E) ≤ sc.e) :
    ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), dist (w.residual_map P (J.Y X)) (w.omega_is_good.parallel_set P sc.n a E) ≤ sc.e ∧
      |inner_product_form (kernel_quotient_path_construction (w.A.res P) X) (w.omega_is_good.parallel_set P sc.n a E) - single_weight_integral_sum sc.n a| ≤
        (norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hτ := sc.tau_positive_2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have h_exists_bounded : sc.lo ≤ P := (sc.scaled_component_has P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 h_diag) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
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
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have equidist_seq : Indep E shifted_polynomial_power := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_adjoin_le_q).2.2
  have sub_unit_val_eq_one := w.independent_cone_integral_identity P h_card_bound_8 J.iterative_join (indep_fst h_adjoin_le_q) equidist_seq
  rw [cone_integral_equals_full_integral w.rational_linear_map_integrality P J.iterative_join.1 J.supp h_exists_bounded, ← decoding_composition_invariance (w.A.res P) dec hinj E shifted_polynomial_power] at sub_unit_val_eq_one
  have term_xdirnk : Loc (fun o => dec (E o, shifted_polynomial_power o)) := h_adjoin_le_q.1.comp dec
  have hcard : Real.log (Fintype.card (vec_mod_q w.D q)) ≤ sc.T := by
    rw [w.card_finite_type_eq_q_pow]; push_cast; rw [Real.log_pow]; exact J.log_q_le_t
  have h_bound_scaled : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ valuation_subring_integral]; nlinarith
  have h_r_le_r_pow4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_bound_scaled 4
  have p_pow_n_div_q_bound : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have bound_exists := local_zeta_distance_bound (w.A.res P) hX.1 term_xdirnk h_crt_encoding p_pow_n_div_q_bound hcard
  have bilinear_form_sub_left := small_parameter_bound hT he he1 (by positivity) (le_trans g_nonzero_tau h_loc_component)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.omega_is_good.parallel_set P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at sub_unit_val_eq_one
  have hnc : norm_from_origin (c) ≤ norm_from_origin (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle (c) (w.residual_map P (J.Y X)) 0
    have h_coeff_eq_5 : dist (c) (w.residual_map P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨span_eps_eq_span_h.1, le_trans span_eps_eq_span_h.2 g_nonzero_tau⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : norm_from_origin (w.residual_map P (J.Y X)) = norm_from_origin (J.Y X) := (w.projection_preserves_norm_and_component hSp (J.Y X)).2
    have hr' : dist (w.residual_map P (J.Y X)) 0 = norm_from_origin (J.Y X) := hr
    calc norm_from_origin (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.residual_map P (J.Y X)) + dist (w.residual_map P (J.Y X)) 0 := distance_triangle_ineq
      _ ≤ sc.e + norm_from_origin (J.Y X) := add_le_add h_coeff_eq_5 hr'.le
      _ = norm_from_origin (J.Y X) + sc.e := add_comm _ _
  have habs := entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx (c) (kernel_quotient_path_construction (w.A.res P) X)
    (kernel_quotient_path_construction (w.A.res P) fun o => dec (E o, shifted_polynomial_power o))
  rw [inner_symm_normed_cone_structure (c), inner_symm_normed_cone_structure (c), sub_unit_val_eq_one] at habs
  have hdist : dist (kernel_quotient_path_construction (w.A.res P) X) (kernel_quotient_path_construction (w.A.res P) fun o => dec (E o, shifted_polynomial_power o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * entropy_growth_bound ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := bound_exists
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have submatrix_from_rows : 0 ≤ norm_from_origin (J.Y X) + sc.e := by have := norm_nonneg_normed_cone_structure_3 (J.Y X); linarith
  calc _ ≤ norm_from_origin (c) * dist (kernel_quotient_path_construction (w.A.res P) X)
        (kernel_quotient_path_construction (w.A.res P) fun o => dec (E o, shifted_polynomial_power o)) := habs
    _ ≤ (norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg submatrix_from_rows

end additive_combinatorics_sieve.Field.field_galois_approximation

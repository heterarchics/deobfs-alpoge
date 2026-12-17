module
public import Proofs.branch_point_valuation
public import Proofs.valuation_exponential_condition

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendence_cone_data k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [transcendence_cone_data k K] in
private theorem valuation_bound_homogeneous_aeval_subst_coeff_lemmas (P : place_type_measure_minkowski_constructions k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_complex_scalar_zero])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [transcendence_cone_data k K] in
private theorem valuation_aeval_monic_exact (P : place_type_measure_minkowski_constructions k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_complex_scalar_zero]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem exists_approximating_poly {A : valuation_finsupp_type k K} (hA : 2 * (genus_2 k K : ℤ) ≤ A.degree) (Q : place_type_measure_minkowski_constructions k K) :
    ∃ f ∈ bounded_element_submodule A, valuation_exponential_condition A f Q := by
  have h1 := degree_plus_one_identity (D := A) (by omega)
  have h2 := degree_plus_one_identity (D := A - scaled_y0 Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : bounded_element_submodule (A - scaled_y0 Q) < bounded_element_submodule A := Submodule.lt_of_le_of_finrank_lt_finrank
    (frame_rank_monotone (sub_le_self _ (by simp))) (by change bounded_dimension _ < bounded_dimension _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, valuation_equals_exp_of_membership_split hf hf'⟩

omit [IsAlgClosed k] [transcendence_cone_data k K] in
private theorem dual_valuation_formula_linear_recurrence_and_polynomial_bounds_3 (D : valuation_finsupp_type k K) (P : place_type_measure_minkowski_constructions k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [transcendence_cone_data k K] in
private theorem positive_part_equals_max_zero (D : valuation_finsupp_type k K) (P : place_type_measure_minkowski_constructions k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [transcendence_cone_data k K] in
private theorem norm_lt_one_iff_positive_valuation (P : place_type_measure_minkowski_constructions k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.to_fin_conversion f := by
  rw [P.v_factors_through_W hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem branch_point_valuation_structure.evaluation_of_sl2_at_point (h : branch_point_valuation_structure ξ s π d a) (h_cc_nonzero : η ≠ 0) (hη : η ∈ def_zsmul_submodule k ξ w) (i : Fin r)
    (add_order_eq_n : ∀ P : place_type_measure_minkowski_constructions k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.to_fin_conversion η + w * finsupp_valuation k ξ P = 1) {e v : ℕ}
    (frame_derivative_formula : 4 * d + 2 ≤ v) {Q : place_type_measure_minkowski_constructions k K} (hQ : Q.to_fin_conversion (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ def_zsmul_submodule k ξ v, ∃ D ∈ def_zsmul_submodule k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      valuation_exponential_condition ((v : ℤ) • finsupp_valuation k ξ) T Q := by
  obtain ⟨g_nonzero_tau, total_coeff_degree, -, -, -⟩ := h.fiber_of_p (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (minimal_polynomial_degree_and_separability (k := k) h.separating_polynomial_def).1
  have hg := h.degree_at_least_two
  let E : valuation_finsupp_type k K := (monomial_weight k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.to_fin_conversion τ - e) 0 := fun P => by simp [E, valuation_of_element]
  have h_e_eq_zero : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * genus_2 k K - 8) * d : ℕ) : ℤ) = (8 * (genus_2 k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h_e_bounded : E.degree ≤ (8 * (genus_2 k K : ℤ) - 8) * d := by
    rw [← hc, ← total_coeff_degree]
    have := valuation_derivation_degree.V.transcendental_valuation_approximation.derivation_nonneg (D := (monomial_weight k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, positive_part_equals_max_zero, hE, valuation_of_element]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast frame_derivative_formula
  have H_product_rule := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * genus_2 k K - 2 by omega)
  obtain ⟨T, hT, a_mem_q⟩ := exists_approximating_poly (A := (v : ℤ) • finsupp_valuation k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have h_adjoin_le_q : E Q = 0 := by rw [hE, hQ]; simp
  have valuation_subring_integral_2 : T ≠ 0 := a_mem_q.map_ne_zero_2
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero valuation_subring_integral_2 (pow_ne_zero _ h_cc_nonzero)) g_nonzero_tau
  refine ⟨T, frame_rank_monotone (sub_le_self _ h_e_eq_zero) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have eta_bound := (mem_bounded_iff_valuation_lower_bound h_cc_nonzero).1 hη
    have hT' := (mem_bounded_iff_valuation_lower_bound valuation_subring_integral_2).1 hT
    refine (mem_bounded_iff_valuation_lower_bound hD0).2 fun P => ?_
    have ideal_sheaf_order_eq : P.to_fin_conversion (T * η ^ e / τ) + P.to_fin_conversion τ = P.to_fin_conversion T + e * P.to_fin_conversion η := by
      rw [← P.height_one_valuation_mul hD0 g_nonzero_tau, div_mul_cancel₀ _ g_nonzero_tau, P.height_one_valuation_mul valuation_subring_integral_2 (pow_ne_zero _ h_cc_nonzero), ← zpow_natCast,
        P.valuation_int_pow_scales]
    have a1 := hT' P
    have a2 := eta_bound P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := add_order_eq_n P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.to_fin_conversion τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.to_fin_conversion τ ≤ 0 := not_lt.1 fun c => hz ((norm_lt_one_iff_positive_valuation P g_nonzero_tau).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.to_fin_conversion η + w * finsupp_valuation k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold valuation_exponential_condition at a_mem_q ⊢
    rw [a_mem_q, Finsupp.sub_apply, h_adjoin_le_q, sub_zero]

theorem branch_point_valuation_structure.coprime_degree_bound_global_polynomial_existence (h : branch_point_valuation_structure ξ s π d a) (h_cc_nonzero : η ≠ 0) (i : Fin r)
    (add_order_eq_n : ∀ P : place_type_measure_minkowski_constructions k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.to_fin_conversion η + w * finsupp_valuation k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * genus_2 k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ def_zsmul_submodule k ξ (v e))
    (hD : ∀ e, D e ∈ def_zsmul_submodule k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : place_type_measure_minkowski_constructions k K), Q.to_fin_conversion (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      valuation_exponential_condition ((v e : ℤ) • finsupp_valuation k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ def_zsmul_submodule k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ def_zsmul_submodule k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨g_nonzero_tau, total_coeff_degree, hle, hfin, -⟩ := h.fiber_of_p (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := finsupp_valuation k ξ with h_span
  have hW := (minimal_polynomial_degree_and_separability (k := k) h.separating_polynomial_def).1
  have hg := h.degree_at_least_two
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have h_eq_num : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have h_fourth_component_3 : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have degree_bound_eq_2 : ∀ P : place_type_measure_minkowski_constructions k K, P.to_fin_conversion ξ = -1 → P.to_fin_conversion τ = -d := fun P hP => by
    have xi_ne_zero : ξ ≠ 0 := by rintro rfl; simp [place_type_measure_minkowski_constructions.to_fin_conversion] at hP
    have := valuation_aeval_monic_exact P (x := ξ) (by rw [P.v_factors_through_W xi_ne_zero, hP, neg_neg]) hq
    rw [h_eq_num, h_fourth_component_3] at this
    exact valuation_component_from_exp_value this
  have hreg : ∀ P : place_type_measure_minkowski_constructions k K, 0 ≤ P.to_fin_conversion ξ → 0 ≤ P.to_fin_conversion τ := fun P hP => by
    have := valuation_bound_homogeneous_aeval_subst_coeff_lemmas P ξ (π - C (a i))
    rw [h_eq_num, max_eq_left ((P.valuation_le_one_implies_int_val_nonneg _).1 hP), one_pow] at this
    exact (P.valuation_le_one_implies_int_val_nonneg _).2 this
  have hsP : ∀ P : place_type_measure_minkowski_constructions k K, P.to_fin_conversion s + 4 * W P = max (-P.to_fin_conversion ξ) 0 := fun P => by
    have := congrArg (fun D : valuation_finsupp_type k K => D P) h.divisor_identity
    simp only [dual_valuation_formula_linear_recurrence_and_polynomial_bounds_3, Finsupp.add_apply, Finsupp.smul_apply, valuation_of_element, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have s_pow_in_product : ∀ n : ℕ, s ^ n ∈ bounded_element_submodule (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (mem_bounded_iff_valuation_lower_bound (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.valuation_int_pow_scales, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.to_fin_conversion s := by have := hsP P; have := le_max_right (-P.to_fin_conversion ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with submatrix_def
  have h_bound_49 : U ≠ 0 := mul_ne_zero g_nonzero_tau (pow_ne_zero _ hs0)
  have u_maximal : ∀ P : place_type_measure_minkowski_constructions k K, 0 ≤ P.to_fin_conversion U + 4 * d * W P ∧ (P.to_fin_conversion τ ≤ 0 → P.to_fin_conversion U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.to_fin_conversion U = P.to_fin_conversion τ + d * P.to_fin_conversion s := by
      rw [submatrix_def, P.height_one_valuation_mul g_nonzero_tau (pow_ne_zero _ hs0), ← zpow_natCast, P.valuation_int_pow_scales]
    have e2 := hsP P
    rcases (h.quotient_formally_unramified_five_adic_dvr_construction P).eq_or_lt with h1 | h1
    · have eval_one_neg_three_sum_twelve := degree_bound_eq_2 P h1.symm
      have eval_one_plus_three_sum_twelve : P.to_fin_conversion s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have eval_zero_neg_poly_eq_t_minus_three_sq : P.to_fin_conversion U + 4 * d * W P = 0 := by linear_combination e1 + eval_one_neg_three_sum_twelve + (d : ℤ) * eval_one_plus_three_sum_twelve
      exact ⟨eval_zero_neg_poly_eq_t_minus_three_sq.ge, fun _ => eval_zero_neg_poly_eq_t_minus_three_sq⟩
    · have eval_one_neg_three_sum_twelve := hreg P (by omega)
      have eval_one_plus_three_sum_twelve : P.to_fin_conversion s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have eval_zero_neg_poly_eq_t_minus_three_sq : P.to_fin_conversion U + 4 * d * W P = P.to_fin_conversion τ := by linear_combination e1 + (d : ℤ) * eval_one_plus_three_sum_twelve
      exact ⟨by rw [eval_zero_neg_poly_eq_t_minus_three_sq]; exact eval_one_neg_three_sum_twelve, fun h' => by rw [eval_zero_neg_poly_eq_t_minus_three_sq]; omega⟩
  have h_min_image_4 : U ∈ bounded_element_submodule (((4 * d : ℕ) : ℤ) • W) := (mem_bounded_iff_valuation_lower_bound h_bound_49).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(u_maximal P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let psi_beta : ℤ := 4 * M - 4 * d - 2
  have left_kernel_of_one_minus_eps : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = psi_beta • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, psi_beta]
    linarith
  let φ : ((e : Fin c) → bounded_element_submodule (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((bounded_element_submodule (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have range_le_product : LinearMap.range φ ≤ bounded_element_submodule (psi_beta • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => left_kernel_of_one_minus_eps e ▸ divisor_shift_mul (divisor_shift_mul (hT e) (hD e)) (u e).2
  have hS : {P : place_type_measure_minkowski_constructions k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ bounded_element_submodule (psi_beta • W - scaled_y0 Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (norm_lt_one_iff_positive_valuation Q g_nonzero_tau).1 hQ
    have hnc : Q.to_fin_conversion τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.to_fin_conversion τ - 1).toNat, by omega⟩
    have he0 : Q.to_fin_conversion τ = e0.val + 1 := by simp only [e0]; omega
    have a_mem_q := hex e0 Q he0
    have valuation_subring_integral_2 := a_mem_q.map_ne_zero_2
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero valuation_subring_integral_2 (pow_ne_zero _ h_cc_nonzero) this.symm
    have h_diff_on_aeval : valuation_exponential_condition (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (relation_iff_eval_eq_neg hD0).2 (by
      have e1 := congrArg Q.to_fin_conversion (hfac e0)
      rw [Q.height_one_valuation_mul g_nonzero_tau hD0, Q.height_one_valuation_mul valuation_subring_integral_2 (pow_ne_zero _ h_cc_nonzero), ← zpow_natCast, Q.valuation_int_pow_scales] at e1
      have e2 := (relation_iff_eval_eq_neg valuation_subring_integral_2).1 a_mem_q
      have eval_one_neg_three_sum_twelve := add_order_eq_n Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * eval_one_neg_three_sum_twelve)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, h_approx_9⟩ := exists_approximating_poly (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (a_mem_q.mul h_diff_on_aeval).mul h_approx_9
    rw [left_kernel_of_one_minus_eps e0] at hxQ
    exact non_membership_from_valuation_equals_exp hxQ (hle' hx)
  obtain ⟨V, hV, h_matching_2⟩ := exists_element_matching_finite_valuations range_le_product hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : place_type_measure_minkowski_constructions k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (monomial_weight k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [positive_part_equals_max_zero, Finsupp.zero_apply, valuation_of_element]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((norm_lt_one_iff_positive_valuation P g_nonzero_tau).2 c))
    rw [h0, map_zero] at total_coeff_degree
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') total_coeff_degree.symm
  have hV0 : V ≠ 0 := valuation_exponential_condition.map_ne_zero_2 (A := psi_beta • W) (P := P₀)
    (h_matching_2 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have h_generic : ∀ P, valuation_exponential_condition (((4 * d : ℕ) : ℤ) • W) U P ∨ valuation_exponential_condition (psi_beta • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (h_matching_2 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((relation_iff_eval_eq_neg h_bound_49).2 ?_)
      have := (u_maximal P).2 (not_lt.1 fun c => hz ((norm_lt_one_iff_positive_valuation P g_nonzero_tau).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := kernel_decomposition_via_covers (D := ((4 * M : ℕ) : ℤ) • W) h_min_image_4 (range_le_product hV) h_bound_49 hV0 h_generic (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - psi_beta = 2 := by simp only [psi_beta]; push_cast; ring
    rw [this]; omega)
  have b_mem_m : s ^ M ∈ bounded_element_submodule (((4 * M : ℕ) : ℤ) • W) := s_pow_in_product M
  rw [hsup] at b_mem_m
  obtain ⟨y, ⟨al, implies_hecke_eigenvec_and_sl2_triple_3, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 b_mem_m
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := divisor_shift_mul (s_pow_in_product d) implies_hecke_eigenvec_and_sl2_triple_3
    rwa [add_sub_cancel] at this
  · have := divisor_shift_mul (u e).2 hbe
    refine frame_rank_monotone (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, psi_beta]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, submatrix_def, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

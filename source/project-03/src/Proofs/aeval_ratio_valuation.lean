module
public import Proofs.polynomial_eval_homogeneity
public import Proofs.valuation_transcendental_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.poly_degree_bound_structure → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem respects_divisibility (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    aeval_ratio_derivative_power x y H n w u = aeval_ratio_derivative_power x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [aeval_ratio_derivative_power, aeval_ratio_derivative_power, e]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem zero_equals_aeval (u : k[X][Y]) : aeval_ratio_derivative_power x y H n 0 u = aevalAeval x y u := by
  simp [aeval_ratio_derivative_power]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem additive_linear_recurrence_and_polynomial_bounds (w : ℕ) (u v : k[X][Y]) :
    aeval_ratio_derivative_power x y H n w (u + v) = aeval_ratio_derivative_power x y H n w u + aeval_ratio_derivative_power x y H n w v := by
  simp [aeval_ratio_derivative_power, add_div]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem sum_distributive {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    aeval_ratio_derivative_power x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, aeval_ratio_derivative_power x y H n w (u a) := by
  simp [aeval_ratio_derivative_power, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_pow_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k K) (f : K) (m : ℕ) : P.valuation_log_val (f ^ m) = m * P.valuation_log_val f := by
  rw [← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_lower_bound_linear_recurrence_and_polynomial_bounds {P : place_type_measure_minkowski_constructions k K} {D : derivation_structure_standard_etale_charts k K} {f : K} (hf : f ≠ 0) (h : f ∈ bounded_element_submodule D) :
    -D P ≤ P.valuation_log_val f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.v_as_polynomial_in_V hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_equality_characterization_linear_recurrence_and_polynomial_bounds {P : place_type_measure_minkowski_constructions k K} {D : derivation_structure_standard_etale_charts k K} {f : K} (hf : f ≠ 0) :
    valuation_exponential_condition D f P ↔ P.valuation_log_val f = -D P := by
  rw [valuation_exponential_condition, P.v_as_polynomial_in_V hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem nonzero_valued_function {P : place_type_measure_minkowski_constructions k K} {D : derivation_structure_standard_etale_charts k K} {f : K} (h : valuation_exponential_condition D f P) : f ≠ 0 := by
  rintro rfl
  rw [valuation_exponential_condition, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_order_comparison_linear_recurrence_and_polynomial_bounds {P : place_type_measure_minkowski_constructions k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.valuation_log_val b < P.valuation_log_val a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.v_as_polynomial_in_V ha, P.v_as_polynomial_in_V hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_bounded_on_mvpoly_eval (P : place_type_measure_minkowski_constructions k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial])

end Helpers

theorem tower_data_linear_recurrence_and_polynomial_bounds.tower_divisibility_conditions.core_branch_property {β : tower_data_linear_recurrence_and_polynomial_bounds σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.tower_divisibility_conditions (G σ.base_point_of_sigma) N π a) (hA : σ.extended_polynomial_valuation_conditions ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.branch_data_conditions ξ (σ.section_aeval_ratio ξ υ G N) π a := by
  obtain ⟨h_swap_eq_sum, hsep, hΔ⟩ := hA.core_evaluation_step.consequences_map_ring_hom_group
  have h_min_spec : aevalAeval ξ υ (G σ.base_point_of_sigma) = 0 := h_swap_eq_sum.aeval_eq_zero
  have pi_ne_zero_2 : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.degree_param_map_ring_hom_group
  set t := aeval ξ π with ht
  set f := σ.section_aeval_ratio ξ υ G N
  set s0 := σ.s σ.base_point_of_sigma 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have h_transcendental_4 : Transcendental k t := (transcendental_composition_degree hsep.1 pi_ne_zero_2).1
  have g_nonzero_tau : ∀ i, τ i ≠ 0 := fun i e => h_transcendental_4 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have cone_witt_cond : ∀ s, f s = aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (σ.wt s) (N s) := fun s => rfl
  have wt_nonneg : σ.wt s0 = 4 := σ.weight_eq_four _ _
  have decomp_vanishing : σ.triple_section_aeval_ratio ξ υ G N σ.base_point_of_sigma 0 = f s0 := by
    rw [cone_witt_cond, wt_nonneg]
    rfl
  have h_det_existence : f s0 ≠ 0 := decomp_vanishing ▸ hA.core_evaluation_step.ne_zero σ.base_point_of_sigma
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := respects_divisibility (n := n) (w := 4 * β.m) h_min_spec h.eta
    have L : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, eval_mul_decomposition, eval_pow_decomposition, zero_equals_aeval, map_prod, cone_witt_cond,
        wt_nonneg]
      simp [hτ, ht]
    have R : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.base_point_of_sigma) ^ σ.degree_param_map_ring_hom_group)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.wt_eta_eq, eval_mul_decomposition, cone_witt_cond]
      congr 1
      rw [aeval_ratio_derivative_power, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := respects_divisibility (n := n) (w := σ.wt (β.bot i e)) h_min_spec (h.factor i e)
    have L : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), eval_mul_decomposition, zero_equals_aeval]
      simp [hτ, ht, cone_witt_cond]
    have R : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.weight_zero_below_threshold, eval_mul_decomposition, eval_pow_decomposition]
    rw [← L, ← R]
    exact e'
  have eval_rename_sum_inr_eq_aeval_map : ∀ i, f s0 ^ β.M = τ i * f (β.poly_degree_bound_3 i) +
      ∑ e, f (β.poly_degree_bound_2 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := respects_divisibility (n := n) (w := 4 * β.M) h_min_spec (h.bezout_identity_for_norm_derivative i)
    have L : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, eval_pow_decomposition, cone_witt_cond, wt_nonneg]
    have R : aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) n (4 * β.M) (C (π - C (a i)) * N (β.poly_degree_bound_3 i) +
        ∑ e, N (β.poly_degree_bound_2 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.poly_degree_bound_3 i) + ∑ e, f (β.poly_degree_bound_2 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [additive_linear_recurrence_and_polynomial_bounds, sum_distributive]
      congr 1
      · rw [← β.weight_eq_four_m i, ← zero_add (σ.wt (β.poly_degree_bound_3 i)), eval_mul_decomposition, zero_equals_aeval]
        simp [hτ, ht, cone_witt_cond]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.weight_sum_eq i e, ← mul_assoc, eval_mul_decomposition, eval_mul_decomposition, mul_assoc]
    rw [← L, ← R]
    exact e'
  have h_c_times_e_ne_zero : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g_nonzero_tau i
  have prod_f_nonzero : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero h_c_times_e_ne_zero (pow_ne_zero _ h_det_existence)
  rw [e1] at prod_f_nonzero
  have h_nonneg_21 : f β.eta ≠ 0 := left_ne_zero_of_mul prod_f_nonzero
  have d_pi_ne_zero : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul prod_f_nonzero
  have hdt : dual_derivation k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, differential_at_tangent_vector_of_unit hsep, smul_eq_mul, mul_one]
  have height_one_spectrum_of_maximal : dual_separation_condition k t := (tangent_vector_iff_differential_nonzero hsep).2 (hdt ▸ d_pi_ne_zero)
  have h_val_eq_3 : ∀ P, valuation_via_derivation k t P = finsupp_valuation k ξ P + P.valuation_log_val (aeval ξ (derivative π)) := by
    intro P
    rw [← eq_char_p_frobenius_coefficients height_one_spectrum_of_maximal, additive_char_p_frobenius_coefficients_2 hsep height_one_spectrum_of_maximal, Finsupp.add_apply, valuation_of_element, hdt]
  have ideal_restriction_norm_bound : ∀ (P : place_type_measure_minkowski_constructions k K) s, f s ≠ 0 → -(σ.wt s * finsupp_valuation k ξ P) ≤ P.valuation_log_val (f s) := by
    intro P s hs
    have := valuation_lower_bound_linear_recurrence_and_polynomial_bounds (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have obtain_result_2 : ∀ P : place_type_measure_minkowski_constructions k K, P.valuation_log_val (∏ i, τ i) + β.m * P.valuation_log_val (f s0) =
      P.valuation_log_val (f β.eta) + P.valuation_log_val (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.valuation_log_val e1
    rwa [P.valuation_mul_brunn_minkowski_lattice h_c_times_e_ne_zero (pow_ne_zero _ h_det_existence), P.valuation_mul_brunn_minkowski_lattice h_nonneg_21 d_pi_ne_zero, valuation_pow_linear_recurrence_and_polynomial_bounds] at this
  have h_submodule_morphism : ∀ P : place_type_measure_minkowski_constructions k K, P.1 ξ ≤ 1 → P.valuation_log_val (f s0) = -(4 * finsupp_valuation k ξ P) := by
    intro P hP
    have hc := ((hA.adjoin_subalgebra σ.base_point_of_sigma).totriple_valuation_structure.valuation_bound_iff_condition P).1
      (by rw [← hyperbolic_graph_data.eval_at_gamma, hA.eval_at_gamma_eq]; exact hP)
    rw [decomp_vanishing] at hc
    rw [(valuation_equality_characterization_linear_recurrence_and_polynomial_bounds h_det_existence).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : place_type_measure_minkowski_constructions k K, ¬P.1 ξ ≤ 1 → P.valuation_log_val ξ = -1 ∧ P.valuation_log_val t = -β.d := by
    intro P hP
    have h1 := hA.valuation_extension_implies_opaque_prop P
    have h2 : P.valuation_log_val ξ < 0 := lt_of_not_ge fun c => hP ((P.valuation_le_one_implies_int_val_nonneg _).1 c)
    have hξ : P.valuation_log_val ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (valuation_composition_degree_scaling ξ pi_ne_zero_2)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, valuation_of_element, hξ] at e
    rw [hd] at e
    have moller_character_formula : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : place_type_measure_minkowski_constructions k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => valuation_bounded_on_mvpoly_eval P hP π
  have h_place_bound : ∀ (P : place_type_measure_minkowski_constructions k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds P _)
  have valuation_nonneg_2 : ∀ P : place_type_measure_minkowski_constructions k K, P.1 ξ ≤ 1 → 0 ≤ valuation_via_derivation k t P := fun P hP =>
    (P.valuation_le_one_implies_int_val_nonneg _).2 (residue_valuation_le_one P (hreg P hP))
  refine ⟨ha, height_one_spectrum_of_maximal, ?_, ?_, hinf⟩
  ·
    intro P hP aeval_residual_eq
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (h_place_bound P i hP) (not_lt.1 (aeval_residual_eq i))
    have hpr : P.valuation_log_val (∏ i, τ i) = 0 := by
      rw [place_type_measure_minkowski_constructions.valuation_log_val, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := obtain_result_2 P
    have h2 := h_submodule_morphism P hP
    have h3 := ideal_restriction_norm_bound P β.eta h_nonneg_21
    have h4 := h_val_eq_3 P
    have h5 := valuation_nonneg_2 P hP
    have hw := β.wt_eta_eq
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show valuation_via_derivation k t P = 0
    have key : valuation_via_derivation k t P = -(P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P) := by
      linear_combination h4 - h1 + (finsupp_valuation k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have h_valuation_ge_one : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le h_valuation_ge_one.le (valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds P _)
      have := (P.valuation_le_one_implies_int_val_nonneg t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact h_valuation_ge_one
    have hpr : P.valuation_log_val (∏ j, τ j) = P.valuation_log_val (τ i) := by
      unfold place_type_measure_minkowski_constructions.valuation_log_val
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have one_le_submodule : 1 ≤ P.valuation_log_val (τ i) := by
      have := (P.valuation_of_over_prime_positive (g_nonzero_tau i)).2 h_valuation_ge_one
      omega
    have h0 := h_submodule_morphism P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ h_det_existence
    have h_submodule_eq : P.valuation_log_val (f s0 ^ β.M) = -(4 * β.M * finsupp_valuation k ξ P) := by
      rw [valuation_pow_linear_recurrence_and_polynomial_bounds, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.poly_degree_bound_2 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.valuation_log_val (f (β.poly_degree_bound_2 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.valuation_log_val (f s0 ^ β.M) := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      have hlt : P.1 (τ i * f (β.poly_degree_bound_3 i) + ∑ e, f (β.poly_degree_bound_2 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (valuation_order_comparison_linear_recurrence_and_polynomial_bounds hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => valuation_order_comparison_linear_recurrence_and_polynomial_bounds hg0 (kernel_nonzero e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.valuation_mul_brunn_minkowski_lattice (g_nonzero_tau i) hc', h_submodule_eq]
        have hl := ideal_restriction_norm_bound P (β.poly_degree_bound_3 i) hc'
        have hw : ((σ.wt (β.poly_degree_bound_3 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.weight_eq_four_m i
        rw [hw] at hl
        linarith
      rw [← eval_rename_sum_inr_eq_aeval_map i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have product_valuation_bound_relation_valuation_construction := right_ne_zero_of_mul he0
    have height_of_finite_family_nonneg := left_ne_zero_of_mul product_valuation_bound_relation_valuation_construction
    have corollary_Q := right_ne_zero_of_mul product_valuation_bound_relation_valuation_construction
    rw [P.valuation_mul_brunn_minkowski_lattice hc0 product_valuation_bound_relation_valuation_construction, P.valuation_mul_brunn_minkowski_lattice height_of_finite_family_nonneg corollary_Q, h_submodule_eq] at he
    have lc := ideal_restriction_norm_bound P _ hc0
    have lt := ideal_restriction_norm_bound P _ height_of_finite_family_nonneg
    have lb := ideal_restriction_norm_bound P _ corollary_Q
    have hW : ((σ.wt (β.poly_degree_bound_2 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.weight_sum_eq i e
    have h_intro_35 : (σ.wt (β.poly_degree_bound_2 i e) : ℤ) * finsupp_valuation k ξ P + σ.wt (β.top i e) * finsupp_valuation k ξ P +
        σ.wt (β.bot i e) * finsupp_valuation k ξ P = 4 * β.M * finsupp_valuation k ξ P := by
      rw [← hW]
      ring
    have submodule_base_change_eq : P.valuation_log_val (f (β.top i e)) = -(σ.wt (β.top i e) * finsupp_valuation k ξ P) := by linarith
    have h_submodule_eq_2 : P.valuation_log_val (f (β.bot i e)) = -(σ.wt (β.bot i e) * finsupp_valuation k ξ P) := by linarith
    have hf2 := congrArg P.valuation_log_val (e2 i e)
    rw [P.valuation_mul_brunn_minkowski_lattice (g_nonzero_tau i) corollary_Q, P.valuation_mul_brunn_minkowski_lattice height_of_finite_family_nonneg (pow_ne_zero _ h_nonneg_21), valuation_pow_linear_recurrence_and_polynomial_bounds, submodule_base_change_eq, h_submodule_eq_2] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.weight_zero_below_threshold i e
    have hfac : P.valuation_log_val (τ i) = (e.val + 1) * (P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P) := by
      linear_combination hf2 + finsupp_valuation k ξ P * hwb
    have h1 := obtain_result_2 P
    rw [hpr, h0] at h1
    have h4 := h_val_eq_3 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.wt_eta_eq
    have key : valuation_via_derivation k t P = P.valuation_log_val (τ i) - (P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P) := by
      linear_combination h4 - h1 + finsupp_valuation k ξ P * hw'
    have homogeneous_poly_deriv_at_zero : dual_derivation k P.u (τ i) = dual_derivation k P.u t := by simp [hτ]
    have h_du_ne_zero : dual_derivation k P.u t ≠ 0 := (tangent_vector_iff_differential_nonzero (underlying_element_is_tangent_vector P)).1 height_one_spectrum_of_maximal
    have hb := valuation_shift_bound_char_p_frobenius_coefficients P (g_nonzero_tau i)
    rw [homogeneous_poly_deriv_at_zero, P.v_as_polynomial_in_V h_du_ne_zero, WithZero.exp_le_exp] at hb
    have hq : P.valuation_log_val (τ i) - 1 ≤ valuation_via_derivation k t P := by
      show _ ≤ P.valuation_log_val (dual_derivation k P.u t)
      linarith
    have h_eq_image : P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P = 1 := by
      have hle : P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.valuation_log_val (f β.eta) + σ.wt β.eta * finsupp_valuation k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, h_nonneg_21, h_eq_image, ?_, ?_⟩
    · show P.valuation_log_val (τ i) = _
      rw [hfac, h_eq_image, mul_one]
    · show valuation_via_derivation k t P = _
      rw [key, hfac, h_eq_image]
      ring
    · rw [valuation_equality_characterization_linear_recurrence_and_polynomial_bounds height_of_finite_family_nonneg, submodule_base_change_eq]
      simp [Finsupp.smul_apply]
    · rw [valuation_equality_characterization_linear_recurrence_and_polynomial_bounds corollary_Q, h_submodule_eq_2]
      simp [Finsupp.smul_apply]

theorem tower_data_linear_recurrence_and_polynomial_bounds.tower_solution.core_branch_property {β : tower_data_linear_recurrence_and_polynomial_bounds σ} {x : σ.constraint_type_map_ring_hom_group → k} {y : β.tower_index → k}
    (h : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution y x) (hA : hyperbolic_graph_data.evaluation_consistency_structure x ξ υ) :
    β.branch_data_conditions ξ (σ.section_aeval_ratio ξ υ (hyperbolic_graph_data.eqn_poly x) (hyperbolic_graph_data.num_poly_base x)) (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y)
      (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y) := by
  have total_coeff_degree : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.core_branch_property hA.toextended_polynomial_valuation_conditions ?_ fun i j hij => ?_
  · rw [tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra kernel_nonzero
    have := h.inverse i j kernel_nonzero
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

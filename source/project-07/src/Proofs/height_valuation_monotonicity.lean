module
public import Proofs.transcendental_degree_hypotheses

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

private theorem ht_nonneg_heights_valuations_kahler_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem nonneg_approximation_height_valuation {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _

private theorem natDegree_le_of_le {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : bounded_bivariate_polynomial P g) :
    bounded_bivariate_polynomial P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem condition_monotone_in_parameters {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : homogeneous_eval_membership_relation F t y g H f) : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, natDegree_le_of_le hg hA, h_l1_norm_height.trans hg, fun i j => (h_remaining_5 i j).trans hH,
    fun j => (h_m_bound j).trans hH, he⟩

private theorem monotone_in_G_heights_valuations_kahler_2 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : main_theorem_statement_heights_valuations_kahler G) : main_theorem_statement_heights_valuations_kahler G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (nonneg_approximation_height_valuation P).trans hH
  have h_thousand_le : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, real_inequality_convexity⟩ := h2 a b ha hb
  refine ⟨fun f hf => condition_monotone_in_parameters (h g) ?_ (r1 f hf), fun ha0 => ?_, fun algebra_map_prod => ?_⟩
  · exact mul_le_mul_of_nonneg_right h_thousand_le (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right h_thousand_le
        (by have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O t); have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((real_inequality_convexity algebra_map_prod).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right h_thousand_le (by have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O a); linarith)

private theorem monotone_in_G_heights_valuations_kahler_3 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : primitive_poly_zero_set_bound G) :
    primitive_poly_zero_set_bound G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem monotone_in_N_B {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : absolute_value_bound_heights_valuations_kahler w N x B) : absolute_value_bound_heights_valuations_kahler w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem monotone_in_G_heights_valuations_kahler_4 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : valuation_inequality_statement G) : valuation_inequality_statement G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (nonneg_approximation_height_valuation P).trans hS.height_le
  have h_thousand_le : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, h_stabilizer_3, hSc, log_bound⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(h_stabilizer_3 u hu).1, condition_monotone_in_parameters (h g)
    (mul_le_mul_of_nonneg_right h_thousand_le (by linarith)) (h_stabilizer_3 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right h_thousand_le (by linarith))⟩, ?_⟩
  intro O H' hPl boolean_component_weight w
  obtain ⟨ha, hb⟩ := log_bound O H' hPl boolean_component_weight w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => monotone_in_N_B (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem ht_nonneg_heights_valuations_kahler_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem nonneg_dup {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_2 _

private theorem monotone_in_g_H_dup {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_chart_def, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_chart_def i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem monotone_in_G_heights_valuations_kahler_5 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : nonvanishing_statement G) : nonvanishing_statement G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v boolean_component_weight
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => boolean_component_weight e he D h1 (h2.trans (h _))

private theorem monotone_property_a {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : coefficient_height_bound_heights_valuations_kahler G) :
    coefficient_height_bound_heights_valuations_kahler G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, nonneg_dup P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem monotone_property_b {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : derivative_coefficient_bound_heights_valuations_kahler G) :
    derivative_coefficient_bound_heights_valuations_kahler G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, nonneg_dup P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => monotone_in_g_H_dup (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem height_nonneg_heights_valuations_kahler_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem poly_height_nonneg_heights_valuations_kahler {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_heights_valuations_kahler_3 _

private theorem monotone_property_c {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : main_parametric_statement_heights_valuations_kahler G) : main_parametric_statement_heights_valuations_kahler G' := by
  intro N Q err h_witness_33 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD total_coeff_degree hH hq hcard h_mem_4 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, h_stabilizer_3⟩ := hP N Q err h_witness_33 F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD total_coeff_degree hH hq hcard
    h_mem_4 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ hs_component h_univ => ?_⟩
  have hS' := h_stabilizer_3 Ξ hs_component h_univ
  have hX : 0 ≤ 1 + H + ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y)) := by
    have h0 : 0 ≤ H := (poly_height_nonneg_heights_valuations_kahler P₀).trans hH
    have : 0 ≤ ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (height_nonneg_heights_valuations_kahler_3 _) (height_nonneg_heights_valuations_kahler_3 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem monotone_property_d_positive {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : reduction_step_statement G) : reduction_step_statement G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE det_bound_divisibility h_matrix_identity_2 log_height_rational_bound
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE det_bound_divisibility h_matrix_identity_2 log_height_rational_bound
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := poly_height_nonneg_heights_valuations_kahler P'
    have hg : (0 : ℝ) < G (kaehler_differential_rank F K) := by exact_mod_cast hpos _
    have : (G (kaehler_differential_rank F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem monotone_property_e {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : descent_with_bounded_fiber G) :
    descent_with_bounded_fiber G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, t₀, y₀, B, h1, h2, h3, hB, h5, reduction_coordinate_height_dichotomy⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, reduction_coordinate_height_dichotomy⟩

private theorem log_discriminant_nonneg_heights_valuations_kahler (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem integral_bound_monotone {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (h_sum_bound_3 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : general_height_bound_framework N Q err) :
    general_height_bound_framework N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : hom_dense_approximation (N g) T := fun H hH total_coeff_degree => hD H hH (total_coeff_degree.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := h_sum_bound_3 g (finrank ℚ F) _ (log_discriminant_nonneg_heights_valuations_kahler F)
  linarith

private theorem monotone_property_g {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : unconditional_height_bound_implicit_height_bound_framework G) : unconditional_height_bound_implicit_height_bound_framework G' := by
  refine integral_bound_monotone h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem monotone_property_h {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : degree_constrained_height_bound G) :
    degree_constrained_height_bound G' := by
  refine integral_bound_monotone h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem monotone_property_i {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : discriminant_and_height_bound G) :
    discriminant_and_height_bound G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem one_plus_log_discriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem monotone_property_j {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : polynomial_factorization_bound_heights_valuations_kahler G) :
    polynomial_factorization_bound_heights_valuations_kahler G' := by
  intro F _ _ K _ _ hC hg h_cone_admissibility
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) h_cone_admissibility)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (one_plus_log_discriminant_nonneg F)

private theorem monotone_property_k {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : fiber_count_bound_heights_valuations_kahler G) :
    fiber_count_bound_heights_valuations_kahler G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem monotone_property_l {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : zero_set_cardinality_bound_heights_valuations_kahler G) :
    zero_set_cardinality_bound_heights_valuations_kahler G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem opaque_theorem_10 : transcendental_degree_bound_hypothesis_chain := by
  intro h_alg_indep_basis h_intro_var_18 h_approximation h_log_height_6 hKr h_one_le_max h_le_hi galois_equivariance h_intro_var_4 w_omega_bound rank_bound_inequality hRE formally_smooth hSE h_one_le_prod h_hypothesis_4 e_le_c h_extra_hyp hFE h_sup_le_sup hBN h_tl_upper_bound h_cast_nonneg g_not_in_ideal
    hAB h_valuation_extension le_of_kernel h_remaining_2 h_bound_49 h_idempotent h_meromorphic_entries hr_applied h_bound_11 h_extend_w discriminant_height_bound h_zero_set_bound h_descent main_implication_5 hNF h_meet_step hypothesis_unused h_height_axiom h_wronskian_vanish h_surj_6 hNM three_div_sqrt_t hKW hUS h_u_le_d u_maximal G G' left_kernel_of_one_minus_eps
  obtain ⟨hG, h_left_kernel_3⟩ := left_kernel_of_one_minus_eps
  have h_val_ext_prop : valuation_polynomial_extension_property := h_valuation_extension h_log_height_6
  have hg_intro_var : valuation_power_series_division_property := le_of_kernel h_log_height_6
  have h_intro_44 : derivation_subring_existence_heights_valuations_kahler := h_idempotent h_approximation
  have frame_data_result : schanuel_bounded_degree_condition g_cubed_times_twelve := h_meromorphic_entries hSE formally_smooth
  obtain ⟨-, -, cell_bound, h_witness_32, -, -, -, h_eighth, h_conclusion, h_remaining, -⟩ := h_alg_indep_basis G hG
  obtain ⟨-, -, h_iterated_comp, -, -, -, -, -, h_obtained_4, iterated_composition_prop, -⟩ := h_alg_indep_basis (iterated_99_composition G) cell_bound
  obtain ⟨-, -, -, h_iterated_bound_4, -, -, -, h_iterated_bound_2, h_iterated_result, -, -⟩ := h_alg_indep_basis (iterated_99_composition (iterated_99_composition G)) h_iterated_comp
  have h_lift_3 : Lift G G^[99 ^ 1] := by
    have h := h_eighth 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have axiom_equivariance_2 : Lift G^[99 ^ 1] G^[99 ^ 2] := h_eighth 1 2 (by norm_num)
  have h_lift_iterates : Lift G^[99 ^ 2] G^[99 ^ 3] := h_eighth 2 3 (by norm_num)
  have le_of_eq_translate : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => h_witness_32 _ _ b b (by norm_num) le_rfl
  have iterate_bound : ∀ b, G^[99 ^ 1] b ≤ iterated_99_composition G b := fun b => h_conclusion 1 (by norm_num) b
  have h_iterated_bound_5 : ∀ b, G^[99 ^ 2] b ≤ iterated_99_composition G b := fun b => h_conclusion 2 (by norm_num) b
  have iterate_99_cubed_le : ∀ b, G^[99 ^ 3] b ≤ iterated_99_composition G b := fun b => h_conclusion 3 (by norm_num) b
  have g_le_iterated : ∀ b, G b ≤ iterated_99_composition G b := fun b => by
    have h := h_conclusion 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_level_relation_2 : level_relation 1 G (iterated_99_composition G) := by
    have h := h_remaining 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_level_relation_4 : level_relation 1 (iterated_99_composition G) (iterated_99_composition (iterated_99_composition G)) := by
    have h := iterated_composition_prop 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have iterated_composition_le : ∀ b, iterated_99_composition G b ≤ iterated_99_composition (iterated_99_composition G) b := fun b => by
    have h := h_obtained_4 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have lift_iterated_comp : Lift (iterated_99_composition (iterated_99_composition G)) (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] := by
    have h := h_iterated_bound_2 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have h_lift : Lift (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] (iterated_99_composition (iterated_99_composition G))^[99 ^ 2] := h_iterated_bound_2 1 2 (by norm_num)
  have h_lift_iterated : Lift (iterated_99_composition (iterated_99_composition G))^[99 ^ 2] (iterated_99_composition (iterated_99_composition G))^[99 ^ 3] := h_iterated_bound_2 2 3 (by norm_num)
  have h_iter_bound : ∀ b, iterated_99_composition (iterated_99_composition G) b ≤ (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] b := fun b => by
    have h := h_iterated_bound_4 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_iterated_composition_le : ∀ b, iterated_99_composition (iterated_99_composition G) b ≤ (iterated_99_composition (iterated_99_composition G))^[99 ^ 2] b := fun b => by
    have h := h_iterated_bound_4 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have eval_rename_sum_inr_eq_aeval_map : iterated_99_composition^[3] G = iterated_99_composition (iterated_99_composition (iterated_99_composition G)) := rfl
  have h_triple_iter_bound : ∀ b, iterated_99_composition (iterated_99_composition (iterated_99_composition G)) b ≤ G' b := fun b => by
    have h := (h_remaining 3 2).2 b
    rw [eval_rename_sum_inr_eq_aeval_map] at h
    exact h.trans (h_left_kernel_3 b)
  have iterated_comp_bound : ∀ b, (iterated_99_composition (iterated_99_composition G))^[99 ^ 2] b ≤ G' b := fun b => (h_iterated_result 2 (by norm_num) b).trans (h_triple_iter_bound b)
  have iterated_bound_2 : ∀ b, (iterated_99_composition (iterated_99_composition G))^[99 ^ 3] b ≤ G' b := fun b => (h_iterated_result 3 (by norm_num) b).trans (h_triple_iter_bound b)
  have heights_valuations : main_theorem_statement_heights_valuations_kahler G^[99 ^ 1] := hr_applied h_approximation G _ h_lift_3
  have valuation_pursuit_property : valuation_power_series_pursuit_property G^[99 ^ 1] := h_remaining_2 h_log_height_6 G _ h_lift_3
  have power_series_deriv_closure : power_series_annihilation_and_derivative_closure G^[99 ^ 1] := main_implication_5 G _ h_lift_3
  have disc_height_bound : discriminant_and_height_bound G^[99 ^ 1] := discriminant_height_bound G _ h_lift_3
  have primitive_poly_bound : primitive_poly_zero_set_bound G^[99 ^ 1] := h_zero_set_bound rank_bound_inequality G _ h_lift_3
  have descent_bounded_fiber : descent_with_bounded_fiber G^[99 ^ 1] := h_descent h_approximation galois_equivariance h_intro_var_4 w_omega_bound G _ h_lift_3
  have reduction_step_applied : reduction_step_statement G^[99 ^ 1] := hNM h_approximation formally_smooth frame_data_result G _ h_lift_3
  have valuation_inequality : valuation_inequality_statement G^[99 ^ 2] := h_extend_w h_approximation formally_smooth _ _ axiom_equivariance_2 heights_valuations
  have sorting_network_permutation_bounds : growth_bound_condition_heights_valuations_kahler G^[99 ^ 2] := h_meet_step h_approximation _ _ axiom_equivariance_2 heights_valuations
  have h_nonvanishing : nonvanishing_statement G^[99 ^ 2] := hNF hKr hAB formally_smooth h_tl_upper_bound h_approximation _ _ axiom_equivariance_2 heights_valuations power_series_deriv_closure
  have h_derivative_bound_2 : derivative_coefficient_bound_heights_valuations_kahler G^[99 ^ 2] :=
    h_height_axiom h_one_le_prod h_hypothesis_4 h_intro_44 e_le_c h_extra_hyp hFE h_sup_le_sup hBN h_tl_upper_bound h_log_height_6 h_val_ext_prop hg_intro_var _ _ axiom_equivariance_2 heights_valuations valuation_pursuit_property
  have param_heights_valuations : main_parametric_statement_heights_valuations_kahler G^[99 ^ 2] := h_wronskian_vanish h_approximation h_intro_44 h_intro_var_18 _ _ axiom_equivariance_2 heights_valuations
  have bounded_fiber_count_basis_existence_decomposition : main_theorem_statement_heights_valuations_kahler G^[99 ^ 2] := monotone_in_G_heights_valuations_kahler_2 le_of_eq_translate heights_valuations
  have h_coeff_height : coefficient_height_bound_heights_valuations_kahler G^[99 ^ 3] := hypothesis_unused h_approximation _ _ h_lift_iterates bounded_fiber_count_basis_existence_decomposition sorting_network_permutation_bounds
  have h_schanuel_property : valuation_ax_schanuel_property (iterated_99_composition G) := h_bound_49 h_alg_indep_basis h_log_height_6 h_val_ext_prop G _ h_level_relation_2
  have h_main_thm : main_theorem_statement_heights_valuations_kahler (iterated_99_composition G) := monotone_in_G_heights_valuations_kahler_2 iterate_bound heights_valuations
  have h_val_ineq : valuation_inequality_statement (iterated_99_composition G) := monotone_in_G_heights_valuations_kahler_4 h_iterated_bound_5 valuation_inequality
  have nonvanishing_iter : nonvanishing_statement (iterated_99_composition G) := monotone_in_G_heights_valuations_kahler_5 h_iterated_bound_5 h_nonvanishing
  have h_coefficient_height_bound : coefficient_height_bound_heights_valuations_kahler (iterated_99_composition G) := monotone_property_a iterate_99_cubed_le h_coeff_height
  have h_derivative_bound : derivative_coefficient_bound_heights_valuations_kahler (iterated_99_composition G) := monotone_property_b h_iterated_bound_5 h_derivative_bound_2
  have h_aux_parametric : auxiliary_parametric_statement (iterated_99_composition (iterated_99_composition G)) :=
    h_surj_6 h_alg_indep_basis h_approximation h_one_le_prod h_intro_44 h_tl_upper_bound formally_smooth h_cast_nonneg g_not_in_ideal h_log_height_6 h_val_ext_prop h_intro_var_18 _ _ h_level_relation_4 h_main_thm h_val_ineq nonvanishing_iter h_coefficient_height_bound h_derivative_bound h_schanuel_property
  have h_height_valuation : basis_existence_statement_heights_valuations_kahler_2 (iterated_99_composition (iterated_99_composition G)) := h_bound_11 h_alg_indep_basis hRE rank_bound_inequality formally_smooth _ _ h_level_relation_4 h_main_thm
  have h_heights_valuations : main_theorem_statement_heights_valuations_kahler (iterated_99_composition (iterated_99_composition G)) := monotone_in_G_heights_valuations_kahler_2 iterated_composition_le h_main_thm
  have valuation_ineq : valuation_inequality_statement (iterated_99_composition (iterated_99_composition G)) := monotone_in_G_heights_valuations_kahler_4 iterated_composition_le h_val_ineq
  have kahler_heights_2 : main_parametric_statement_heights_valuations_kahler (iterated_99_composition (iterated_99_composition G)) := monotone_property_c (fun b => (h_iterated_bound_5 b).trans (iterated_composition_le b)) param_heights_valuations
  have pow_pow_pos : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := h_witness_32 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have h_reduction_step : reduction_step_statement (iterated_99_composition (iterated_99_composition G)) :=
    monotone_property_d_positive pow_pow_pos (fun b => (iterate_bound b).trans (iterated_composition_le b)) reduction_step_applied
  have expanded_bound : combined_bound_statement (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] := hKW h_approximation formally_smooth h_one_le_prod _ _ lift_iterated_comp h_heights_valuations h_height_valuation kahler_heights_2 h_aux_parametric h_reduction_step
  have filtration_structure_module_map_teichmuller_2 : cardinality_bound_statement (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] := three_div_sqrt_t h_approximation formally_smooth _ _ lift_iterated_comp h_heights_valuations h_height_valuation valuation_ineq kahler_heights_2
  have h_iterated_composition_bound : ∀ b, G b ≤ (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] b := fun b =>
    ((g_le_iterated b).trans (iterated_composition_le b)).trans (h_iter_bound b)
  have iterate_bound_6 : ∀ b, G^[99 ^ 1] b ≤ (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] b := fun b =>
    ((iterate_bound b).trans (iterated_composition_le b)).trans (h_iter_bound b)
  constructor
  · intro h_fiber_count
    have US := hUS h_one_le_max _ _ h_lift filtration_structure_module_map_teichmuller_2 expanded_bound (monotone_property_g h_iterated_composition_bound h_fiber_count)
    exact monotone_property_j iterated_comp_bound US
  · intro h_10
    have h_bound_13 := h_u_le_d h_approximation h_one_le_max h_le_hi _ _ h_lift (monotone_property_i iterate_bound_6 disc_height_bound) (monotone_property_e iterate_bound_6 descent_bounded_fiber) filtration_structure_module_map_teichmuller_2 expanded_bound
      (monotone_property_h h_iterated_composition_bound h_10)
    have h_iterated_composition : ∀ b, G^[99 ^ 1] b ≤ (iterated_99_composition (iterated_99_composition G))^[99 ^ 2] b := fun b =>
      ((iterate_bound b).trans (iterated_composition_le b)).trans (h_iterated_composition_le b)
    have ultrafilter_limit_structure_probabilistic_independence_bounds_2 := u_maximal _ _ h_lift_iterated (monotone_in_G_heights_valuations_kahler_3 h_iterated_composition primitive_poly_bound) h_bound_13
    exact ⟨monotone_property_k iterated_comp_bound h_bound_13, monotone_property_l iterated_bound_2 ultrafilter_limit_structure_probabilistic_independence_bounds_2⟩

end valuation_height_bounds_4.heights_valuations_kahler

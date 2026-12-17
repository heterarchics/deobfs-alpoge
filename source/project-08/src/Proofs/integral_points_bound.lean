module
public import Proofs.integral_point_height_bounds
public import Proofs.integral_point_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

def integral_points_bound_def (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (elliptic_curve_integral_points a b c).encard ≤ G (finrank ℚ F + H)

private lemma log_abs_discriminant_nonneg_integral_point_heights_3 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma iterate_monotone_bound_integral_point_heights {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b hij le_rfl)

private lemma max_bound_iterate_99 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (d H X B₀ B₁ derivation_height_bounds_2 : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_second_component_10 : derivation_height_bounds_2 = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + derivation_height_bounds_2) + G (d + derivation_height_bounds_2))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ h_second_component_10
  obtain ⟨-, -, -, hmono, h_growth_3, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    iterate_monotone_bound_integral_point_heights hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_sub_ne_zero b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (h_growth_3 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have variable_inl := (h_growth_3 4 b _ _ s1 s1).2.2.2.2.2
  have identity_in_h := (h_growth_3 3 b _ _ (hc 1 (by norm_num)) hH).1
  have h_var_inl_result := (h_growth_3 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) variable_inl).2.1
  have h_up_bound := (h_growth_3 6 b _ _ h_var_inl_result (up 6 identity_in_h (by norm_num))).2.1
  have a1 := (h_growth_3 3 b _ _ hH (hc 2400 (by norm_num))).1
  have index_three := (h_growth_3 7 b _ _ (up 7 a1 (by norm_num)) h_up_bound).1
  have p2 := (h_growth_3 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) variable_inl).2.1
  have h_proj := (h_growth_3 6 b _ _ p2 (up 6 identity_in_h (by norm_num))).2.1
  have c1 := (h_growth_3 8 b _ _ index_three (up 8 hH (by norm_num))).1
  have c2 := (h_growth_3 9 b _ _ c1 (up 9 h_proj (by norm_num))).1
  have exponential_size_bound := (h_growth_3 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (h_growth_3 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) index_three).1
  have e2 := (h_growth_3 11 b _ _ (up 11 e1 (by norm_num)) exponential_size_bound).1
  have hb := (h_growth_3 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have polynomial_hom_add_variable := (h_growth_3 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (h_growth_3 14 b _ _ polynomial_hom_add_variable polynomial_hom_add_variable).2.2.2.2.2
  have h_first_component_6 := (h_growth_3 15 b _ _ gg gg).1
  have unit_inverse_in_group := (h_growth_3 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have degree_formula_local_embedding_approximation := (h_growth_3 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) unit_inverse_in_group).2.1
  have h_degree_bound_8 := (h_growth_3 5 b _ _ degree_formula_local_embedding_approximation (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have degree_formula_bound := (h_growth_3 5 b _ _ degree_formula_local_embedding_approximation (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_growth_3 16 b _ _ (up 16 h_degree_bound_8 (by norm_num)) h_first_component_6).1
  exact max_le (up 99 degree_formula_bound (by norm_num)) (up 99 tot (by norm_num))

private lemma encard_bound_main_lemma (filtration_shift_parameters : height_properties_and_invariance) (h_point_height : point_height_inequality)
    (sum : small_height_point_existence) {G : ℕ → ℕ} (facts : discriminant_and_height_bound G) (fibre : unconditional_height_bound_implicit_height_bound_framework G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (h_card_mul_le : ht c ≤ H) (l_le_l_plus_kq : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ derivation_height_bounds_2 : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (h_second_component_10 : derivation_height_bounds_2 = 100 * (1 + B₀ + B₁)) :
    (elliptic_curve_integral_points a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + derivation_height_bounds_2) + G (finrank ℚ F + derivation_height_bounds_2))) : ℕ) := by
  by_cases h_j_bound_2 : (elliptic_curve_integral_points a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_j_bound_2.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := exists_scaling_bounding_height filtration_shift_parameters h_point_height sum fibre hc hΔ (not_le.1 h_j_bound_2)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have l_pos : 0 ≤ L := log_abs_discriminant_nonneg_integral_point_heights_3 F
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h_alg_indep_apply : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have deriv_integrable : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_log_height_nonneg_2
  have h_b_zero_eq : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have h_b1_eq_b0 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have derivation_height_eq : (derivation_height_bounds_2 : ℝ) = 100 * (1 + B₀ + B₁) := by rw [h_second_component_10]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨cover_data_lift_frame_transfer, -, hh⟩ := filtration_shift_parameters
  have h_delta_eq_5 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have delta_ne_zero_5 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_delta_eq_5]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneous_component_preserved_under_move : ∀ p ∈ elliptic_curve_integral_points a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ normalized_log_height_integral_point_heights (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = normalized_log_height_integral_point_heights a b p.1 := by
    intro p hp
    have h_separation : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_separation, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : elliptic_curve_integral_points a b c ⊆ {p ∈ elliptic_curve_integral_points a b c | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1} ∪
      {p ∈ elliptic_curve_integral_points a b c | normalized_log_height_integral_point_heights a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (normalized_log_height_integral_point_heights a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ elliptic_curve_integral_points a b c | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ elliptic_curve_integral_points a b c | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ elliptic_curve_integral_points a b c | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}) trivial hc delta_ne_zero_5 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneous_component_preserved_under_move q hq.1).1, fun w reduction_coordinate_height_dichotomy hc' ha hb hw => hq.1.2 w u reduction_coordinate_height_dichotomy hc' ha hb ?_⟩
        rwa [← h_delta_eq_5])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(homogeneous_component_preserved_under_move q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have h_b0_nonneg : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ elliptic_curve_integral_points a b c | normalized_log_height_integral_point_heights a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + derivation_height_bounds_2) + G (finrank ℚ F + derivation_height_bounds_2) := by
    have hN := (facts F).2 derivation_height_bounds_2
    refine (encard_bound_on_curve_set _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ derivation_height_bounds_2}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_separation, hw⟩ := homogeneous_component_preserved_under_move p hp.1
    have h2 := (h_point_height F _ _ _ _ h_separation delta_ne_zero_5).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (derivation_height_bounds_2 : ℝ)
    linarith
  calc (elliptic_curve_integral_points a b c).encard
      ≤ {p ∈ elliptic_curve_integral_points a b c | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}.encard +
        {p ∈ elliptic_curve_integral_points a b c | normalized_log_height_integral_point_heights a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + derivation_height_bounds_2) + G (finrank ℚ F + derivation_height_bounds_2) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem integral_points_bound_theorem (filtration_shift_parameters : height_properties_and_invariance) (h_point_height : point_height_inequality) (sum : small_height_point_existence)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : discriminant_and_height_bound G) (fibre : unconditional_height_bound_implicit_height_bound_framework G) : integral_points_bound_def G' := by
  intro F _ _ a b c H hc h_card_mul_le l_le_l_plus_kq hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨derivation_height_bounds_2, h_second_component_10⟩ : ∃ derivation_height_bounds_2, derivation_height_bounds_2 = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (encard_bound_main_lemma filtration_shift_parameters h_point_height sum facts fibre hc h_card_mul_le l_le_l_plus_kq hΔ hX hB₀ hB₁ h_second_component_10).trans ?_
  exact_mod_cast (max_bound_iterate_99 hL.1 _ H X B₀ B₁ derivation_height_bounds_2 hX hB₀ hB₁ h_second_component_10).trans (hL.2 _)

end valuation_height_bounds_4.Integral

module
public import Proofs.integral_point_height_bounds
public import Proofs.elliptic_curve_torsion_height
public import Proofs.mordell_integral_points_2
public import Proofs.mordell_integral_points
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem exists_scaling_bounding_height (filtration_shift_parameters : height_properties_and_invariance) (h_point_height : point_height_inequality)
    (sum : small_height_point_existence) {G : ℕ → ℕ} (fibre : unconditional_height_bound_implicit_height_bound_framework G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (elliptic_curve_integral_points a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨cover_data_lift_frame_transfer, -, hH⟩ := filtration_shift_parameters
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ elliptic_curve_integral_points a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : elliptic_curve_integral_points a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (elliptic_curve_integral_points a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (elliptic_curve_rational_points_encard_bound a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have nonempty_set : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have h_separation : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => normalized_log_height_integral_point_heights a b p.1) '' S
  have h_bound_60 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (h_separation p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (nonempty_set.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ normalized_log_height_integral_point_heights a b p.1 := fun p hp => csInf_le h_bound_60 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have height_bounds_all := (h_point_height F a b P₀.1 P₀.2 (h_separation P₀ hP₀) hdisc).2
  have ball_weighted_finsupp : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← ball_weighted_finsupp]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * h_separation p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, h_val_le_one_3⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [ball_weighted_finsupp]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (h_separation p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at h_val_le_one_3
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have h_e_eq_zero : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F])
  rw [max_eq_right h_e_eq_zero] at h_val_le_one_3
  have h1 := hinf p hp
  have h_deep_component : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [h_deep_component]
  push_cast at h_val_le_one_3
  linarith

private lemma iterate_upper_bound_transitivity_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b hij le_rfl)

private lemma linear_bound_by_99_iterates {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, h_growth_3, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (h_sub_ne_zero d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (h_growth_3 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (h_growth_3 4 d _ _ h4 h4).2.2.2.2.2
  have reduction_coordinate_height_dichotomy := (h_growth_3 5 d _ _ (iterate_upper_bound_transitivity_teichmuller_lift_construction hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (h_growth_3 6 d _ _ (iterate_upper_bound_transitivity_teichmuller_lift_construction hG d 6 (hc 2400 (by norm_num)) (by norm_num)) reduction_coordinate_height_dichotomy).1
  exact iterate_upper_bound_transitivity_teichmuller_lift_construction hG d 99 h7 (by norm_num)

private lemma max_expression_bounded_by_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, h_growth_3, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => iterate_upper_bound_transitivity_teichmuller_lift_construction hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (h_sub_ne_zero 0)
  have unit_inverse_in_group := (h_growth_3 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have variable_inl := (h_growth_3 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have index_three := (h_growth_3 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (h_growth_3 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) variable_inl).2.1).1
  have C0prime_lower_bound := (h_growth_3 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) variable_inl).2.1
  have exponential_size_bound := (h_growth_3 7 0 _ _ (h_growth_3 6 0 _ _ index_three (up 6 C0prime_lower_bound (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (h_growth_3 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 index_three (by norm_num))).1
  have s2 := (h_growth_3 8 0 _ _ s1 exponential_size_bound).1
  have hH := (h_growth_3 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (h_growth_3 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have difference_times_scaled_square := (h_growth_3 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (h_growth_3 12 0 _ _ difference_times_scaled_square difference_times_scaled_square).1
  have degree_formula_local_embedding_approximation := (h_growth_3 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) unit_inverse_in_group).2.1
  have h_degree_bound_8 := (h_growth_3 5 0 _ _ degree_formula_local_embedding_approximation (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have degree_formula_bound := (h_growth_3 5 0 _ _ degree_formula_local_embedding_approximation (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (h_growth_3 13 0 _ _ (up 13 h_degree_bound_8 (by norm_num)) gg).1
  exact max_le (up 99 degree_formula_bound (by norm_num)) (up 99 tot (by norm_num))

private lemma encard_bounded_by_max_expression (filtration_shift_parameters : height_properties_and_invariance) (h_point_height : point_height_inequality)
    (sum : small_height_point_existence) {G : ℕ → ℕ} (facts : discriminant_and_height_bound G) (fibre : unconditional_height_bound_implicit_height_bound_framework G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (elliptic_curve_integral_points a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set derivation_height_bounds_2 := 100 * (1 + B₀ + B₁)
  by_cases h_j_bound_2 : (elliptic_curve_integral_points a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact h_j_bound_2.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := exists_scaling_bounding_height filtration_shift_parameters h_point_height sum fibre one_ne_zero hΔ (not_le.1 h_j_bound_2)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨cover_data_lift_frame_transfer, -, hh⟩ := filtration_shift_parameters
  have h_delta_eq_5 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have delta_ne_zero_4 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_delta_eq_5]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneous_component_preserved_under_move : ∀ p ∈ elliptic_curve_integral_points a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ normalized_log_height_integral_point_heights (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = normalized_log_height_integral_point_heights a b p.1 := by
    intro p hp
    have h_separation : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_separation, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : elliptic_curve_integral_points a b 1 ⊆ {p ∈ elliptic_curve_integral_points a b 1 | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1} ∪
      {p ∈ elliptic_curve_integral_points a b 1 | normalized_log_height_integral_point_heights a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (normalized_log_height_integral_point_heights a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ elliptic_curve_integral_points a b 1 | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ elliptic_curve_integral_points a b 1 | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ elliptic_curve_integral_points a b 1 | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}) trivial one_ne_zero delta_ne_zero_4 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneous_component_preserved_under_move q hq.1).1, fun w reduction_coordinate_height_dichotomy hc' ha hb hw => hq.1.2 w u reduction_coordinate_height_dichotomy hc' ha hb ?_⟩
        rwa [← h_delta_eq_5])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(homogeneous_component_preserved_under_move q hq.1).2] at hp
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ elliptic_curve_integral_points a b 1 | normalized_log_height_integral_point_heights a b p.1 ≤ B₁}.encard ≤ G (1 + derivation_height_bounds_2) + G (1 + derivation_height_bounds_2) := by
    have hN := (facts ℚ).2 derivation_height_bounds_2
    rw [hd] at hN
    refine (encard_bound_on_curve_set _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ derivation_height_bounds_2}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨h_separation, hw⟩ := homogeneous_component_preserved_under_move p hp.1
    have h2 := (h_point_height ℚ _ _ _ _ h_separation delta_ne_zero_4).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (derivation_height_bounds_2 : ℝ)
    simp only [derivation_height_bounds_2]
    push_cast
    linarith
  calc (elliptic_curve_integral_points a b 1).encard
      ≤ {p ∈ elliptic_curve_integral_points a b 1 | (B₁ : ℝ) < normalized_log_height_integral_point_heights a b p.1}.encard +
        {p ∈ elliptic_curve_integral_points a b 1 | normalized_log_height_integral_point_heights a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + derivation_height_bounds_2) + G (1 + derivation_height_bounds_2) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem integral_points_transfer_lifting_general : lift_integral_points_transfer := by
  intro filtration_shift_parameters h_point_height sum G G' hlift facts fibre
  have hG := hlift.1
  have h_height_error_eq : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (linear_bound_by_99_iterates hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ h_main_bound => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have h_local_obtain : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (integral_points_subset_integral_span                        h_main_bound)).trans
      ((encard_bounded_by_max_expression filtration_shift_parameters h_point_height sum                              facts fibre h_local_obtain).trans ?_)
    exact_mod_cast (max_expression_bounded_by_iterate hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := exists_scaling_bounding_height filtration_shift_parameters h_point_height sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast h_height_error_eq) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (linear_bound_by_99_iterates hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end valuation_height_bounds_4.Integral

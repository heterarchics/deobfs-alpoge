module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

private lemma height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem bounded_rational_points_count (filtration_shift_parameters : height_properties_and_invariance) (facts : number_field_height_lemmas_height_bound_conjecture_chain_3)
    (sum : ∀ d, mordell_equation_integral_points_approximation {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) (A : ℝ) : ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (a b : K) (G : Set K) (T : Set (K × K)) (H : ℝ), finrank ℚ K ≤ d →
      4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IntermediateField.adjoin ℚ G = ⊤ → 0 ≤ H → (∀ z ∈ G, ht z ≤ A * (1 + H)) →
      ht a + ht b ≤ A * (1 + H) → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ H ≤ normalized_log_height_integral_point_heights a b p.1 ∧
        ∀ w : FinitePlace K, w 6 = 1 → w (c : K) = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
      T.encard ≤ L := by
  obtain ⟨cover_data_lift_frame_transfer, h_cover_lift, h_module_ext⟩ := filtration_shift_parameters
  obtain ⟨hdisc, h_disc, hinv⟩ := facts
  obtain ⟨cd, hcd⟩ := hdisc d
  choose bounded_analytic_matrix_approximation h_polarization using h_disc d
  set A' : ℝ := max A 0 with hA'
  set c' : ℝ := max cd 0 with hc'
  set hc0 : ℝ := ht ((c : ℕ) : ℚ) with h_24
  set η : ℝ := 1 / (2 * (1 + A' * (1 + c'))) with hη
  have h_poly_coeff_nonneg : 0 ≤ A' := le_max_right _ _
  have h_ratio_bound_3 : 0 ≤ c' := le_max_right _ _
  have h_cc_nonzero : 0 < η := by positivity
  have h_deriv_sum : η * (A' * (1 + c')) ≤ 1 / 2 := by
    rw [hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg h_poly_coeff_nonneg (by linarith : (0 : ℝ) ≤ 1 + c')]
  have tree_sum_eval : ∀ ε > (0 : ℝ), ∀ d' : ℕ, ∃ (N : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] (a b c : F)
      (T : Set (F × F)), finrank ℚ F = d' → c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 →
        w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, normalized_log_height_integral_point_heights a b p.1 ≤ ε * (ht a + ht b + ht c + max 0 (Real.log |(discr F : ℝ)| + C)) + N := by
    intro ε hε d'
    obtain ⟨N, hN⟩ := sum d' ε hε
    obtain ⟨C, hC⟩ := hN d' rfl
    exact ⟨N, C, hC⟩
  choose N₁ C₁ hN₁ using tree_sum_eval η h_cc_nonzero
  choose N₂ C₂ hN₂ using tree_sum_eval 1 one_pos
  set B : ℕ → ℝ := fun d' => 1 + 2 * (η * (hc0 + c' + |C₁ d'|) + N₁ d') with hB
  set B₂ : ℕ → ℝ := fun d' => A' * (1 + B d') + hc0 + c' * (1 + A' * (1 + B d')) + |C₂ d'| + N₂ d' with hB₂
  set B₃ : ℕ → ℝ := fun d' => cover_data_lift_frame_transfer * (1 + A' * (1 + B d') + B₂ d') with h_b3_exists
  refine ⟨∑ d' ∈ Finset.range (d + 1), (N₁ d' + (N₂ d' + bounded_analytic_matrix_approximation (B₃ d') ^ 2)), ?_⟩
  intro K _ _ a b G T H hd hΔ hG hH h_ga_le_as hab hT
  set d' := finrank ℚ K with hd'
  set D : ℝ := Real.log |(discr K : ℝ)| with hD
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h_alg_map_in_e : ht (c : K) = hc0 := by
    rw [h_24, ← hinv ℚ K (algebraMap ℚ K) ((c : ℕ) : ℚ), map_natCast]
  have c_ne_zero_2 : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hab' : ht a + ht b ≤ A' * (1 + H) :=
    hab.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have h_divisor_exists : D ≤ c' * (1 + A' * (1 + H)) := by
    have hX : 0 ≤ A' * (1 + H) := by positivity
    refine (hcd K G (A' * (1 + H)) hd hG hX fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    exact (h_ga_le_as z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hT' : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w (c : K) = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have hmem : d' ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  have hL : ((N₁ d' + (N₂ d' + bounded_analytic_matrix_approximation (B₃ d') ^ 2) : ℕ) : ℕ∞) ≤
      ((∑ d' ∈ Finset.range (d + 1), (N₁ d' + (N₂ d' + bounded_analytic_matrix_approximation (B₃ d') ^ 2)) : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (Finset.single_le_sum (f := fun d' => N₁ d' + (N₂ d' + bounded_analytic_matrix_approximation (B₃ d') ^ 2))
      (fun _ _ => Nat.zero_le _) hmem)
  refine le_trans ?_ hL
  rcases le_or_gt T.encard (N₁ d') with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := hN₁ d' K a b (c : K) T rfl c_ne_zero_2 hΔ hT' h1
  have defect_bound_2 : max 0 (D + C₁ d') ≤ D + |C₁ d'| := max_le (by positivity) (by linarith [le_abs_self (C₁ d')])
  have hsum : ht a + ht b + ht (c : K) + max 0 (D + C₁ d') ≤
      A' * (1 + c') * (1 + H) + (hc0 + c' + |C₁ d'|) := by
    have : A' * (1 + c') * (1 + H) = A' * (1 + H) + c' * (A' * (1 + H)) := by ring
    nlinarith
  have sum_nonneg_2 : H ≤ B d' := by
    have h2 := (hT p hp).2.1
    have h3 := mul_le_mul_of_nonneg_left hsum h_cc_nonzero.le
    have h4 : η * (A' * (1 + c') * (1 + H)) ≤ 1 / 2 * (1 + H) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_deriv_sum (by linarith)
    simp only [hB]
    nlinarith
  have h_intro_var2_2 : D ≤ c' * (1 + A' * (1 + B d')) := h_divisor_exists.trans (by gcongr)
  have h_ht_sum_bound : ht a + ht b ≤ A' * (1 + B d') := hab'.trans (by gcongr)
  set T₂ : Set (K × K) := {p ∈ T | B₂ d' < normalized_log_height_integral_point_heights a b p.1} with hT₂
  have t_card_le : T₂.encard ≤ N₂ d' := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨q, hq, hwq⟩ := hN₂ d' K a b (c : K) T₂ rfl c_ne_zero_2 hΔ (fun q hq => hT' q hq.1) hlt
    have h_le_max_right : max 0 (D + C₂ d') ≤ c' * (1 + A' * (1 + B d')) + |C₂ d'| :=
      max_le (by linarith [abs_nonneg (C₂ d')]) (by linarith [le_abs_self (C₂ d')])
    have := hq.2
    simp only [hB₂] at this
    rw [h_alg_map_in_e] at hwq
    linarith
  set S : Set K := {x | ht x ≤ B₃ d'} with hS
  have hsub : T ⊆ T₂ ∪ S ×ˢ S := by
    intro q hq
    by_cases h_det_norm_lower_bound : B₂ d' < normalized_log_height_integral_point_heights a b q.1
    · exact Or.inl ⟨hq, h_det_norm_lower_bound⟩
    · replace h_det_norm_lower_bound := not_lt.mp h_det_norm_lower_bound
      have norm_inv_two_rat_le_one := (h_module_ext K a b q.1 q.2 (hT q hq).1 hΔ).2.1
      have hle : ht q.1 + ht q.2 ≤ B₃ d' := norm_inv_two_rat_le_one.trans (mul_le_mul_of_nonneg_left (by linarith) h_cover_lift)
      have height_zero_one_bound := height_nonneg_height_reduction_main_theorem q.1
      have h_height_bound_16 := height_nonneg_height_reduction_main_theorem q.2
      exact Or.inr ⟨show ht q.1 ≤ B₃ d' by linarith, show ht q.2 ≤ B₃ d' by linarith⟩
  have hSB : S.encard ≤ bounded_analytic_matrix_approximation (B₃ d') := h_polarization (B₃ d') K hd
  calc T.encard ≤ T₂.encard + (S ×ˢ S).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ N₂ d' + (bounded_analytic_matrix_approximation (B₃ d') : ℕ∞) * bounded_analytic_matrix_approximation (B₃ d') := by
      rw [Set.encard_prod]
      gcongr
    _ ≤ _ := by
      push_cast
      rw [sq]
      exact le_add_self

end valuation_height_bounds_4.Integral

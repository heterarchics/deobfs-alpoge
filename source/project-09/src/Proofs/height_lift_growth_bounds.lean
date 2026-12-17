module
public import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates
open bounded_height_framework.V.algebraic_independence_bounding

theorem height_bound_inequality_1 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth_4 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have moller_character_formula : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have nonvanishing_log_representation : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have r_nonneg : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) r_nonneg)
        (mul_nonneg hL moller_character_formula.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ moller_character_formula.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ moller_character_formula]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem height_bound_inequality_2 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth_4 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C) := by
  have moller_character_formula : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have nonvanishing_log_representation : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := mul_nonneg hm0 hE
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC moller_character_formula.le
    nlinarith
  rw [div_le_iff₀ moller_character_formula]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + m * L + C * d := by
    field_simp
    ring
  rw [e1]
  have h3 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H + L + E) =
      m * ((1 / (g₁ + 1) : ℝ) * H) + m * L + m * E := by ring
  linarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem lift_growth_properties (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R eval_composed_with_w_nonzero, m ≤ g → R ≤ G g → m * G (G g + eval_composed_with_w_nonzero) + (m + 2) * R ≤ G' (g + eval_composed_with_w_nonzero)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (iterate_monotone_teichmuller_lift_construction_3 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (iterate_bound_sum_product hG h1 le_rfl).1
    exact (iterate_bound_apply_g hG (iterate_bound_apply_g hG h2)).trans (top 5 g (by norm_num))
  · intro m R eval_composed_with_w_nonzero hm hR
    set b := g + eval_composed_with_w_nonzero
    have hg : g ≤ G^[0] b := Nat.le_add_right g eval_composed_with_w_nonzero
    have hdn : eval_composed_with_w_nonzero ≤ G^[1] b :=
      (Nat.le_add_left eval_composed_with_w_nonzero g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 1) b)
    have h_thousand_le : G g ≤ G^[1] b := iterate_bound_apply_g hG hg
    have h2 : G g + eval_composed_with_w_nonzero ≤ G^[2] b := (iterate_bound_sum_product hG h_thousand_le hdn).1
    have h3 : G (G g + eval_composed_with_w_nonzero) ≤ G^[3] b := iterate_bound_apply_g hG h2
    have m_ge_three : m ≤ G^[3] b := (hm.trans hg).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + eval_composed_with_w_nonzero) ≤ G^[4] b := (iterate_bound_sum_product hG m_ge_three h3).2
    have exponential_inverse_for_level_two : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (grows_at_least_b_plus_two hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (iterate_bound_sum_product hG exponential_inverse_for_level_two (hR.trans h_thousand_le)).2.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) b)
    exact (iterate_bound_sum_product hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

theorem lift_growth_bounds_at_g_plus_d (hL : Lift G G') (g d : ℕ) :
    G (G g + d) ≤ G' (g + d) ∧ G (G (G g + G (G g + d))) ≤ G' (g + d) ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g + d) + (m + 2) * R ≤ G' (g + d)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + d + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (iterate_monotone_teichmuller_lift_construction_3 hG hi b).trans (hL.2 b)
  have hw := lift_growth_properties hL g
  set b := g + d
  have hg : g ≤ G^[0] b := Nat.le_add_right g d
  have hd : d ≤ G^[1] b := (Nat.le_add_left d g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 1) b)
  have h_thousand_le : G g ≤ G^[1] b := iterate_bound_apply_g hG hg
  have h2 : G g + d ≤ G^[2] b := (iterate_bound_sum_product hG h_thousand_le hd).1
  have h3 : G (G g + d) ≤ G^[3] b := iterate_bound_apply_g hG h2
  refine ⟨h3.trans (top 3 b (by norm_num)), ?_, fun m R hm hR => hw.2.2.1 m R d hm hR, ?_⟩
  · have iterate_bound_2 : G g ≤ G^[3] b := h_thousand_le.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) b)
    have h4 : G g + G (G g + d) ≤ G^[4] b := (iterate_bound_sum_product hG iterate_bound_2 h3).1
    exact (iterate_bound_apply_g hG (iterate_bound_apply_g hG h4)).trans (top 6 b (by norm_num))
  · intro m hm
    have := hw.2.2.2 m hm
    omega

end Bounds

end bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates

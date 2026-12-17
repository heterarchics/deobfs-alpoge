import Proofs.multiplicity_chart_invariance

noncomputable section

open Set Filter

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.limsup_ratio_bounds

private lemma ratio_bounded_by_two {N : ℕ} {F : ℝ → ℝ} {C : ℝ} (hC : ∀ᶠ s in atTop, F s ≤ C * s ^ N) :
    ∀ᶠ s in atTop, F s / s ^ N ≤ C := by
  filter_upwards [hC, eventually_gt_atTop 0] with s hs hpos
  rw [div_le_iff₀ (pow_pos hpos N)]
  exact hs

private lemma limsup_mul_bound {e : ℕ} {f g : ℝ → ℝ} {C : ℝ} (hfC : ∀ᶠ s in atTop, f s ≤ C) (hg0 : ∀ᶠ s in atTop, 0 ≤ g s) (hgf : ∀ᶠ s in atTop, g s ≤ e * f s) :
    0 ≤ limsup g atTop ∧ limsup g atTop ≤ e * limsup f atTop := by
  have hfb : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of_eventually_le hfC
  have g_plus_two_le_error : ∀ᶠ s in atTop, g s ≤ e * C := by
    filter_upwards [hgf, hfC] with s h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg e))
  have hgb : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_of_eventually_le g_plus_two_le_error
  have alg_elem_in_bot_over_alg_closed : IsCoboundedUnder (· ≤ ·) atTop g := isCoboundedUnder_le_of_eventually_le atTop hg0
  refine ⟨le_limsup_of_frequently_le hg0.frequently hgb, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have he1 : (0 : ℝ) < e + 1 := by positivity
  have hlt : ∀ᶠ s in atTop, f s < limsup f atTop + δ / (e + 1) :=
    eventually_lt_of_limsup_lt (by linarith [div_pos hδ he1]) hfb
  have h_j_bound_5 : (e : ℝ) * (δ / (e + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ he1]
    nlinarith
  refine limsup_le_of_le alg_elem_in_bot_over_alg_closed ?_
  filter_upwards [hgf, hlt] with s h1 h2
  calc g s ≤ e * f s := h1
    _ ≤ e * (limsup f atTop + δ / (e + 1)) := mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg e)
    _ ≤ e * limsup f atTop + δ := by rw [mul_add]; linarith

theorem limsup_ratio_bound (N e : ℕ) (A B : ℝ → ℝ → ℝ)
    (h_poly_coeff_nonneg : ∀ ε s, 0 ≤ A ε s)
    (hB : ∀ ε > (0 : ℝ), ∃ C, ∀ᶠ s in atTop, B ε s ≤ C * s ^ N)
    (hAB : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, A ε s ≤ e * B (2 * ε) s) :
    ⨅ ε : Ioi (0 : ℝ), limsup (fun s => A ε s / s ^ N) atTop ≤
      e * ⨅ ε : Ioi (0 : ℝ), limsup (fun s => B ε s / s ^ N) atTop := by
  have key : ∀ ε > (0 : ℝ), 0 ≤ limsup (fun s => A ε s / s ^ N) atTop ∧
      limsup (fun s => A ε s / s ^ N) atTop ≤ e * limsup (fun s => B (2 * ε) s / s ^ N) atTop := by
    intro ε hε
    obtain ⟨C, hC⟩ := hB (2 * ε) (by positivity)
    refine limsup_mul_bound (ratio_bounded_by_two hC) ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun s hs => div_nonneg (h_poly_coeff_nonneg ε s) (pow_pos hs N).le
    · filter_upwards [hAB ε hε, eventually_gt_atTop 0] with s hs hpos
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hs (pow_pos hpos N).le
  have hbdd : BddBelow (range fun ε : Ioi (0 : ℝ) => limsup (fun s => A ε s / s ^ N) atTop) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ε, rfl⟩
    exact (key ε ε.2).1
  have half_r_s_eq : ∀ ε : Ioi (0 : ℝ), ⨅ ε' : Ioi (0 : ℝ), limsup (fun s => A ε' s / s ^ N) atTop ≤
      e * limsup (fun s => B ε s / s ^ N) atTop := by
    intro ε
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos ε.2
    refine (ciInf_le hbdd ⟨(ε : ℝ) / 2, hε2⟩).trans ?_
    have h := (key _ hε2).2
    have h2 : 2 * ((ε : ℝ) / 2) = ε := by ring
    rw [h2] at h
    exact h
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp only [Nat.cast_zero, zero_mul] at half_r_s_eq ⊢
    exact half_r_s_eq ⟨1, mem_Ioi.2 one_pos⟩
  · have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast he
    rw [← div_le_iff₀' coroot_commutes_with_other_e]
    exact le_ciInf fun ε => (div_le_iff₀' coroot_commutes_with_other_e).2 (half_r_s_eq ε)

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.limsup_ratio_bounds

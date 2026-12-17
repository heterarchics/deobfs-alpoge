module
public import Proofs.height_bound_auxiliary
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem pair_polynomial_zeroth_coeff_is_one {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : structure_equivalence_under_substitution P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem eval_vanishes_monotone {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem height_bound_from_degree_discriminant {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have nonvanishing_log_representation : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
  have hd : (finrank ℚ F : ℝ) ≤ b := by exact_mod_cast hb
  rw [div_le_iff₀ hpos] at hy
  have hE : (E : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ E * (1 + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hX : (0 : ℝ) ≤ a * b + E * (1 + b) := by positivity
  push_cast
  calc h ≤ (A * t + E * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := hy
    _ ≤ (a * b + E * (1 + b)) * finrank ℚ F := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a * b + E * (1 + b)) * b := mul_le_mul_of_nonneg_left hd hX
    _ = _ := by ring

theorem lift_combines_bounds_to_main_result : lift_combines_bounds_to_main := by
  intro G G' hL h_factorization_7 h_bound_35 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have delta_ne_zero_4 : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have alg_elem_in_bot_over_alg_closed : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.le_iterate_self 1 _)
  have h_eq_9 : 1 + b ≤ G^[1] (g + b) := by
    have := hG.grows_at_least_b_plus_two (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.c_plus_8_le_C (hG.entropy_subadditive (hG.1 alg_elem_in_bot_over_alg_closed) hb1) (hG.entropy_subadditive (le_refl (G (g + b))) h_eq_9)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.entropy_subadditive (hG.up hb1 (by norm_num)) hsum
  have h_extra_43 : G g ≤ G' g :=
    (hG.lift_iterate_monotone (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      structure_equivalence_under_substitution P.x y ∧ ¬ bounded_algebraic_dependence (G' g) (y ∘ T) ∧ P.defect_sum y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨pair_polynomial_zeroth_coeff_is_one hy, ?_⟩
    have hex' : ¬ bounded_algebraic_dependence (G g) (y ∘ T) := fun h => hex (eval_vanishes_monotone h_extra_43 h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine height_bound_from_degree_discriminant hd delta_ne_zero_4 ?_
          ((h_bound_35 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine height_bound_from_degree_discriminant (A := ((0 : ℕ) : ℝ)) hd delta_ne_zero_4 ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have h_impl_prop : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.le_iterate_self 4 _)
  have iterate_lower_bound : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.iterate_bound_apply_g le_rfl).trans
      ((hG.lift_iterate_monotone (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := h_factorization_7 _ P.M F h_impl_prop
    _ ≤ G' (g + b) := by exact_mod_cast iterate_lower_bound

end bounded_height_framework.height_bound_counting_lift

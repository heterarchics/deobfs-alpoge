module
public import Proofs.parametrized_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : main_estimates_and_descent a P)
    (hab : a ≤ b) : main_estimates_and_descent b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem evaluation_exponent_monotone {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : has_small_degree_annihilator a t) (hab : a ≤ b) : has_small_degree_annihilator b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hab, ht⟩

private theorem approx_degree_monotone {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : bounded_rational_expression a w x) (hab : a ≤ b) : bounded_rational_expression b w x :=
  let ⟨u, v, hu, boolean_component_weight, kernel_nonzero, he⟩ := h
  ⟨u, v, poly_degree_monotone_algebraic_independence_bounding hu hab, poly_degree_monotone_algebraic_independence_bounding boolean_component_weight hab, kernel_nonzero, he⟩

private theorem pair_index_bound_monotone {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : pair_good_condition a P T) (hab : a ≤ b) : pair_good_condition b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => evaluation_exponent_monotone (h.2.2.1 i) hab,
    fun j => poly_degree_monotone_algebraic_independence_bounding (h.2.2.2 j) hab⟩

private theorem cone_config_bound_monotone {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f} {a b : ℕ} (h : construction_good_condition a 𝒞) (hab : a ≤ b) : construction_good_condition b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨poly_degree_monotone_algebraic_independence_bounding (h.2.1 t).1 hab, poly_degree_monotone_algebraic_independence_bounding (h.2.1 t).2 hab⟩,
    fun t i c => poly_degree_monotone_algebraic_independence_bounding (h.2.2.1 t i c) hab,
    fun t c l i => approx_degree_monotone (h.2.2.2 t c l i) hab⟩

private theorem pair_weight_nonneg_parametrized_height_bounds_2 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.height_from_valuations y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem lift_preserves_height_bound_parametrized_height_bounds_2_2 : lift_preserves_height_bound_error := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (pair_index_bound_monotone hP hgg)
    (cone_config_bound_monotone h𝒞 hgg) (fun i => poly_degree_monotone_algebraic_independence_bounding (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.c_plus_8_le_C h2 (hG.le_iterate_self 2 g)
  rcases hH F y hy with hE | cone_witt_cond
  · exact Or.inl (evaluation_exponent_monotone hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | h_right_case
  · exact Or.inl (evaluation_exponent_monotone hE (hGG'.le (hG.apply_G_le_next_iterate h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.le_iterate_self 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.entropy_subadditive (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.iterate_grow_monotone_two_arg le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.apply_G_le_next_iterate ?_
    rw [two_mul, add_assoc]; exact hG.c_plus_8_le_C hb2 (hG.le_iterate_self 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.c_plus_8_le_C (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.entropy_subadditive h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := pair_weight_nonneg_parametrized_height_bounds_2 P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [shifted_bound_function_algebraic_independence_bounding, Nat.cast_zero, zero_add] at h_right_case ⊢
  push_cast at h_right_case ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have h_height_bound_23 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := cone_witt_cond
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_thousand_le : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.height_from_valuations y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left h_right_case h_thousand_le, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg h_thousand_le (by linarith : (0 : ℝ) ≤ D - 1)]

end bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds

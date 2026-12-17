module
public import Proofs.iterate_admissibility_conjectures

public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding MvPolynomial

namespace degree_monotonicity_and_quadratic_forms

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem approx_monotone_in_bound_v2 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, heq⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, heq⟩

theorem pair_bound_monotone {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => eval_vanishes_monotone h (hP.2.2.1 b), fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

theorem cover_condition_monotone_in_g {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : bounded_height_framework.V.height_bound_specialization.implicit_function_data_main_multivariable_approximation P m k f} (h𝒞 : construction_good_condition g 𝒞) : construction_good_condition g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.1 t).1, poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.1 t).2⟩,
    fun t i a => poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.2.1 t i a), fun t a l i => approx_monotone_in_bound_v2 h (h𝒞.2.2.2 t a l i)⟩

theorem linear_bound_propagation {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (h_eps_sum_bound : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have h_e_eq_zero : 0 ≤ E := le_trans (by positivity) hE
  have valuation_compat_3 : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg h_e_eq_zero ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem pair_quadratic_form_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.height_from_valuations y := by
  unfold Pair.height_from_valuations
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end degree_monotonicity_and_quadratic_forms

open degree_monotonicity_and_quadratic_forms in
theorem main_module_theorem_iterated_operator_height_bounds : degree_monotonicity_and_quadratic_forms := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have power_series_homogenized_eval : c ≤ G c := hG.le_iterate_self 1 c
  have alg_elem_in_bot_over_alg_closed : G g ≤ G c := hG.1 (by omega)
  have wronskian_valuation_bounds_2 : G g ≤ G^[1] c := alg_elem_in_bot_over_alg_closed
  have hg_at_two : 2 * G c ≤ G^[2] c := hG.entropy_subadditive (i := 1) (by have := hG.grows_at_least_b_plus_two c; simp; omega) le_rfl
  have g_prime_le_g3 : G (2 * G c) ≤ G^[3] c := hG.iterate_bound_apply_g hg_at_two
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (eval_vanishes_monotone (hL.le wronskian_valuation_bounds_2 (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (pair_bound_monotone (by omega) hP)
      (cover_condition_monotone_in_g (by omega) h𝒞) (fun i => poly_degree_monotone_algebraic_independence_bounding (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (eval_vanishes_monotone (hL.le g_prime_le_g3 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.grows_at_least_b_plus_two g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine linear_bound_propagation hA (by have := pair_quadratic_form_nonneg P y; have := log_discriminant_nonneg_lift_growth_bounds F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast alg_elem_in_bot_over_alg_closed
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.entropy_subadditive (i := 1) (by have := hG.grows_at_least_b_plus_two g; simp; omega) le_rfl
    have exponential_inverse_for_level_two : m ≤ G^[2] g := by have := hG.le_iterate_self 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.entropy_subadditive h2 exponential_inverse_for_level_two) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.c_plus_8_le_C (hG.up (show 1 ≤ G^[3] c by
      have := hG.le_iterate_self 3 c; have := hG.grows_at_least_b_plus_two c; have := hG.lift_iterate_monotone (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) g_prime_le_g3
    have h5 : 2 * G g ≤ G^[5] c := hG.entropy_subadditive (hG.up (show 2 ≤ G^[1] c by have := hG.grows_at_least_b_plus_two c; simp; omega)
      (by norm_num)) (hG.up wronskian_valuation_bounds_2 (by norm_num))
    have reduction_coordinate_height_dichotomy : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.entropy_subadditive h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast reduction_coordinate_height_dichotomy

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

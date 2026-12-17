module

public import Proofs.lift_height_bound_props

public section

namespace bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding MvPolynomial

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem approx_monotone_in_bound_v2 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, heq⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, heq⟩

private theorem pair_bound_monotone {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => eval_vanishes_monotone h (hP.2.2.1 b), fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

private theorem cone_config_bound_monotone {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f} (h𝒞 : construction_good_condition g 𝒞) : construction_good_condition g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.1 t).1, poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.1 t).2⟩,
    fun t i a => poly_degree_monotone_algebraic_independence_bounding h (h𝒞.2.2.1 t i a), fun t a l i => approx_monotone_in_bound_v2 h (h𝒞.2.2.2 t a l i)⟩

private theorem quadratic_le_self_power_bound (x : ℕ) : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  rw [h2]
  nlinarith

private theorem lower_bound_quadratic {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x :=
  (quadratic_le_self_power_bound x).trans (hG.2 x)

private theorem function_dominates_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 3 * x ≤ G x := by
  have := lower_bound_quadratic hG x
  nlinarith

private theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : ∀ k, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((function_dominates_linear hG _).trans' (by omega))
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb k)

private theorem growth_iterate_leq_lift {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (iterate_monotone_in_argument hL.1 hk b).trans (hL.2 b)

private theorem linear_bound_propagation {X Y A t B L m E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + 1 / (2 * A) * X + B * (1 + L)) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C * (1 + L) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * B * (1 + L) := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + B * (1 + L)) = A * (m * t) + X / 2 + A * B * (1 + L) := by
      field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  have h5 : 2 * A * (1 + B) * (1 + L) ≤ C * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

private theorem pair_quadratic_form_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.height_from_valuations y := by
  unfold Pair.height_from_valuations
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem lift_preserves_height_bound_error_main : lift_preserves_height_bound_error := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = 2 * G g := ⟨2 * G g - 1, by have := lower_bound_quadratic hG g; omega⟩
  have h_g_dominates : g ≤ G g := (function_dominates_linear hG g).trans' (by omega)
  have h_g_le_2 : G g ≤ g' := by have := lower_bound_quadratic hG g; omega
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (eval_vanishes_monotone (growth_iterate_leq_lift hL (k := 1) (by norm_num) g) hE)
  rcases hV g' P T m 0 (P.n + 1) f 𝒞 p q (pair_bound_monotone (h_g_dominates.trans h_g_le_2) hP)
      (cone_config_bound_monotone (h_g_dominates.trans h_g_le_2) h𝒞) (fun i => poly_degree_monotone_algebraic_independence_bounding h_g_le_2 (hpq i).1) (fun i => (hpq i).2)
      F y hy with hE | hV1
  · refine Or.inl (eval_vanishes_monotone ?_ hE)
    have h1 : g' ≤ G (G g) := by have := function_dominates_linear hG (G g); omega
    exact (hG.1 h1).trans (growth_iterate_leq_lift hL (k := 3) (by norm_num) g)
  right
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := lower_bound_quadratic hG g; exact_mod_cast (show 0 < G g by omega)
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G g : ℝ) := by exact_mod_cast hg'
  simp only [shifted_bound_function_algebraic_independence_bounding, Nat.cast_zero, zero_add, hc] at hV1 ⊢
  refine linear_bound_propagation hA (pair_quadratic_form_nonneg P y) (log_discriminant_nonneg_lift_growth_bounds F) ?_ hV1 ?_ ?_
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h1 : 2 * G g * m ≤ G (G g) := by have := lower_bound_quadratic hG (G g); nlinarith
    have h2 := growth_iterate_leq_lift     hL (k := 2) (by norm_num) g
    exact_mod_cast (show 2 * G g * m ≤ G' g from h1.trans h2)
  · set c := g + finrank ℚ F
    set x := G^[3] c
    have hx3 : x = G (G (G c)) := rfl
    have alg_elem_in_bot_over_alg_closed : G g ≤ G c := hG.1 (by omega)
    have hcx : c ≤ G c := (function_dominates_linear hG c).trans' (by omega)
    have hB : G (g' + finrank ℚ F) ≤ x := by
      have : g' + finrank ℚ F ≤ G (G c) := by have := function_dominates_linear hG (G c); omega
      exact hx3 ▸ hG.1 this
    have hx : 2 * G g * (1 + G (g' + finrank ℚ F)) ≤ G x := by
      have := lower_bound_quadratic hG x
      have : G g ≤ x := by
        have := function_dominates_linear hG (G c)
        have := function_dominates_linear hG (G (G c))
        omega
      nlinarith
    have h5 : G x ≤ G' c := growth_iterate_leq_lift hL (k := 4) (by norm_num) c
    exact_mod_cast hx.trans h5

end bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main

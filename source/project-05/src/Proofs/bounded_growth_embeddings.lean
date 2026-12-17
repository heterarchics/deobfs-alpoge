module
public import Proofs.algebraic_height_bounds_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem two_le_x_mul_r {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem ring_hom_eq_aeval_algebraic_height_bounds_5 {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem aeval_norm_bound_algebraic_height_bounds_5 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (mv_polynomial_l1_norm_polynomial_l1_norm_height P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, mv_polynomial_l1_norm_polynomial_l1_norm_height, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace bounded_growth_embeddings
variable {X a b s : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s}

theorem mono (h : bounded_growth_embeddings X a y) (hX : 2 ≤ X) (hab : a ≤ b) : bounded_growth_embeddings X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [two_le_x_mul_r hX hr]) hab)

theorem tag_negate (h : bounded_growth_embeddings X b y) : bounded_growth_embeddings X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') (hX : 2 ≤ X) : bounded_growth_embeddings X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := two_le_x_mul_r hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') : bounded_growth_embeddings X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem of_bounded_growth_embeddings_3 (hX : 2 ≤ X) {P : mv_poly_over_int s} (hP : choice_admissibility X b P) : bounded_growth_embeddings X b (poly_to_integral_closure_map P) := by
  intro χ r hr ht
  rw [show χ (poly_to_integral_closure_map P) = _ from ring_hom_eq_aeval_algebraic_height_bounds_5 (χ.comp poly_to_integral_closure_map) P]
  refine (aeval_norm_bound_algebraic_height_bounds_5 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem aeval_valuation_bound_mul (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → integral_closure_of_poly_in_alg_closure s} (hP : choice_admissibility X a P)
    (boolean_component_weight : ∀ i, bounded_growth_embeddings X b (v i)) : bounded_growth_embeddings X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [two_le_x_mul_r hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using ring_hom_eq_aeval_algebraic_height_bounds_5 (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (aeval_norm_bound_algebraic_height_bounds_5 P _ hR (fun i => boolean_component_weight i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have h_analytic_at : (mv_polynomial_l1_norm_polynomial_l1_norm_height P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (mv_polynomial_l1_norm_polynomial_l1_norm_height P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right h_analytic_at (pow_nonneg (by linarith) _)

theorem valuation_ring_equiv_map (h : bounded_growth_embeddings X b y) (φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s ≃ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (hφ : IsIntegral (mv_poly_over_int s) (φ y)) :
    bounded_growth_embeddings X b (⟨φ y, hφ⟩ : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr ht
  let f : integral_closure_of_poly_in_alg_closure s →ₐ[mv_poly_over_int s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s :=
    ((φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s →ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s).restrictScalars (mv_poly_over_int s)).comp
      (integralClosure (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).val
  let ψ : integral_closure_of_poly_in_alg_closure s →ₐ[mv_poly_over_int s] integral_closure_of_poly_in_alg_closure s := f.codRestrict (integralClosure (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) fun w =>
    IsIntegral.map ((φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s →ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s).restrictScalars (mv_poly_over_int s)) w.2
  have hψ : ∀ p, ψ (poly_to_integral_closure_map p) = poly_to_integral_closure_map p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : integral_closure_of_poly_in_alg_closure s →+* integral_closure_of_poly_in_alg_closure s)) r hr fun i => by
    show ‖χ (ψ (poly_to_integral_closure_map (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end bounded_growth_embeddings

theorem integral_element_height_axioms_hold : height_axiom_system_algebraic_height_and_house_bound := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.tag_negate, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => bounded_growth_embeddings.of_bounded_growth_embeddings_3 hX hP, fun ι P v hP boolean_component_weight => bounded_growth_embeddings.aeval_valuation_bound_mul hX hP boolean_component_weight,
    fun φ hφ h => h.valuation_ring_equiv_map φ hφ⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

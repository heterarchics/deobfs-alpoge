module

public import Proofs.reflect_translate_polynomial

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

structure poly_degree_bound_structure (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  formal_derivative_of_bivariate_poly : x.natDegree ≤ D
  vanishing_on_invertible_R_matrices : y.natDegree ≤ D
  kernel_intersection_below_degree : ∀ v ∈ N, divisibility_at_point (b v) D (m v) (linear_combination_at_point (l v) x y)

def one_point_elim_poly (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem resultant_mul_left_x (l : OnePoint k) (c x y : k[X]) : linear_combination_at_point l (c * x) (c * y) = c * linear_combination_at_point l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem resultant_sub_sub (l : OnePoint k) (x y x' y' : k[X]) :
    linear_combination_at_point l (x - x') (y - y') = linear_combination_at_point l x y - linear_combination_at_point l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem resultant_degree_bound_polynomial_degree_bounds_3_2 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (linear_combination_at_point l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem discriminant_degree_bound_polynomial_degree_bounds_3_2 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (one_point_elim_poly l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem derivation_product_cyclic_omega (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = one_point_elim_poly l x y * linear_combination_at_point l x' y' - linear_combination_at_point l x y * one_point_elim_poly l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem even_exponent_reduction {n : ι → ℕ} : bounded_with_local_conditions n N b l D x y ↔ poly_degree_bound_structure (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v frame_derivative_formula => (relation_iff_vanishing (resultant_degree_bound_polynomial_degree_bounds_3_2 _ h.1 h.2.1)).2 (h.2.2 v frame_derivative_formula)⟩,
    fun h => ⟨h.formal_derivative_of_bivariate_poly, h.vanishing_on_invertible_R_matrices, fun v frame_derivative_formula => (relation_iff_vanishing (resultant_degree_bound_polynomial_degree_bounds_3_2 _ h.formal_derivative_of_bivariate_poly h.vanishing_on_invertible_R_matrices)).1 (h.kernel_intersection_below_degree v frame_derivative_formula)⟩⟩

theorem poly_degree_bound_structure.ratio_pair (h : poly_degree_bound_structure m N b l D x y) (v : ι) : (linear_combination_at_point (l v) x y).natDegree ≤ D := resultant_degree_bound_polynomial_degree_bounds_3_2 _ h.formal_derivative_of_bivariate_poly h.vanishing_on_invertible_R_matrices

theorem poly_degree_bound_structure.mul {m' : ι → ℕ} (h : poly_degree_bound_structure m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, divisibility_at_point (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    poly_degree_bound_structure m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.formal_derivative_of_bivariate_poly), natDegree_mul_le.trans (add_le_add hc h.vanishing_on_invertible_R_matrices), fun v frame_derivative_formula => by
    rw [resultant_mul_left_x]
    exact (divisibility_at_point.mul hc (h.ratio_pair v) (he v frame_derivative_formula) (h.kernel_intersection_below_degree v frame_derivative_formula)).mono (hm v frame_derivative_formula)⟩

theorem poly_degree_bound_structure.degree_bound_smul (h : poly_degree_bound_structure m N b l D x y) (a : k) : poly_degree_bound_structure m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.formal_derivative_of_bivariate_poly, (natDegree_C_mul_le _ _).trans h.vanishing_on_invertible_R_matrices, fun v frame_derivative_formula => by
    rw [resultant_mul_left_x]
    exact (h.kernel_intersection_below_degree v frame_derivative_formula).degree_bound_smul a⟩

theorem poly_degree_bound_structure.sub_2 (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D x' y') : poly_degree_bound_structure m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.formal_derivative_of_bivariate_poly h'.formal_derivative_of_bivariate_poly), (natDegree_sub_le _ _).trans (max_le h.vanishing_on_invertible_R_matrices h'.vanishing_on_invertible_R_matrices),
    fun v frame_derivative_formula => by
      rw [resultant_sub_sub]
      exact (h.kernel_intersection_below_degree v frame_derivative_formula).sub_2 (h'.kernel_intersection_below_degree v frame_derivative_formula)⟩

theorem poly_degree_bound_structure.predicate_cross_product_factorization (hb : Set.InjOn b N) (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = product_of_local_factors_polynomial_degree_bounds_3 m N b * r := by
  refine multi_point_factorization m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.formal_derivative_of_bivariate_poly h'.vanishing_on_invertible_R_matrices)) (natDegree_mul_le.trans (add_le_add h.vanishing_on_invertible_R_matrices h'.formal_derivative_of_bivariate_poly))))
    fun v frame_derivative_formula => ?_
  rw [derivation_product_cyclic_omega (l v)]
  refine divisibility_at_point.sub_2 ?_ ?_
  · simpa using divisibility_at_point.mul (discriminant_degree_bound_polynomial_degree_bounds_3_2 (l v) h.formal_derivative_of_bivariate_poly h.vanishing_on_invertible_R_matrices) (h'.ratio_pair v) (valuation_ge_zero_of_any_poly _ _ _) (h'.kernel_intersection_below_degree v frame_derivative_formula)
  · exact divisibility_at_point.mul (m' := 0) (h.ratio_pair v) (discriminant_degree_bound_polynomial_degree_bounds_3_2 (l v) h'.formal_derivative_of_bivariate_poly h'.vanishing_on_invertible_R_matrices) (h.kernel_intersection_below_degree v frame_derivative_formula) (valuation_ge_zero_of_any_poly _ _ _)

theorem poly_degree_bound_structure.norm_sum_le_sup (hb : Set.InjOn b N) (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.predicate_cross_product_factorization hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem poly_degree_bound_structure.height_shift_x (h : poly_degree_bound_structure m N b l D x y) (frame_derivative_formula : divisibility_at_point (b v) D (m v + 1) (linear_combination_at_point (l v) x y)) :
    poly_degree_bound_structure (m + Pi.single v 1) N b l D x y :=
  ⟨h.formal_derivative_of_bivariate_poly, h.vanishing_on_invertible_R_matrices, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using frame_derivative_formula
    · simpa [e] using h.kernel_intersection_below_degree w hw⟩

theorem poly_degree_bound_structure.predicate_increment_with_linear_factor (h : poly_degree_bound_structure m N b l D x y) (v : ι) :
    poly_degree_bound_structure (m + Pi.single v 1) N b l (1 + D) (valuation_eventually_max (b v) * x) (valuation_eventually_max (b v) * y) := by
  refine h.mul (uniformizer_nat_degree_le_one (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using uniformizer_pow_valuation_ge (b w) 1
  · simpa [e] using valuation_ge_zero_of_any_poly _ _ _

theorem poly_degree_bound_structure.borel_step (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (frame_derivative_formula : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ poly_degree_bound_structure (m + Pi.single v 1) N b l E z w ∧
      poly_degree_bound_structure (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : valuation_eventually_max (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (linear_factor_at_point_is_monic _).ne_zero hd
  by_cases hx : divisibility_at_point (b v) D (m v + 1) (linear_combination_at_point (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.height_shift_x hx, h'.predicate_increment_with_linear_factor v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : poly_degree_bound_structure m N b l (e + D) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * x) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * y) :=
      h.mul (taylor_coeff_nat_degree_le _ _) (e := 0) (fun w _ => valuation_ge_zero_of_any_poly _ _ _) fun w _ => by simp
    have hu' : ¬ divisibility_at_point (b v) (e + D) (m v + 1) (linear_combination_at_point (l v) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * x) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * y)) := by
      rwa [resultant_mul_left_x, divisibility_at_point, reflect_or_translate_mul _ (taylor_coeff_nat_degree_le _ _) (h.ratio_pair v), e_coeff_eq_one, one_mul]
    obtain ⟨a, ha⟩ := (hu.kernel_intersection_below_degree v frame_derivative_formula).divisibility_subtraction_step (h'.kernel_intersection_below_degree v frame_derivative_formula) hu'
    rw [← resultant_mul_left_x, ← resultant_sub_sub] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.predicate_increment_with_linear_factor v, (h'.sub_2 (hu.degree_bound_smul a)).height_shift_x ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem poly_degree_bound_structure.order (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ poly_degree_bound_structure m N b l E z w ∧ poly_degree_bound_structure m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem geodesic_point_bound (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ poly_degree_bound_structure m N b l D x y ∧ poly_degree_bound_structure m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v frame_derivative_formula => ?_⟩, ⟨by simp, by simp, fun v frame_derivative_formula => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v frame_derivative_formula]
      exact valuation_ge_zero_of_any_poly _ _ _
  | succ s ih =>
    obtain ⟨v, frame_derivative_formula, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', frame_derivative_formula] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', kernel_induced_distance⟩ := h.borel_step h' hD hd frame_derivative_formula
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' kernel_induced_distance
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem exists_power_basis (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ poly_degree_bound_structure m N b l D x y ∧ poly_degree_bound_structure m N b l D' x' y' ∧
      x * y' - y * x' = product_of_local_factors_polynomial_degree_bounds_3 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := geodesic_point_bound m N b l
  obtain ⟨e, r, he, hr, det_bound_divisibility⟩ := h.predicate_cross_product_factorization hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [det_bound_divisibility, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.degree_bound_smul _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = product_of_local_factors_polynomial_degree_bounds_3 m N b * C (c * c⁻¹) := by rw [det_bound_divisibility, C_mul]; ring
    _ = product_of_local_factors_polynomial_degree_bounds_3 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

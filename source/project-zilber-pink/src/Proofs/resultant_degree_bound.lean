module
public import Proofs.reflect_translate_polynomial

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

structure poly_degree_bound_structure (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  standard_derivative_on_ratfunc : x.natDegree ≤ D
  vanishing_on_invertible_R_matrices : y.natDegree ≤ D
  adic_complete_add_hom_zero : ∀ v ∈ N, divisibility_at_point (b v) D (m v) (linear_combination_at_point (l v) x y)

def one_point_elim_poly (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

private theorem resultant_at_infty_eq_f (f g : k[X]) : linear_combination_at_point OnePoint.infty f g = f := rfl
private theorem resultant_at_finite_point (c : k) (f g : k[X]) : linear_combination_at_point (c : OnePoint k) f g = g - C c * f := rfl

theorem resultant_mul_scalar (l : OnePoint k) (c x y : k[X]) : linear_combination_at_point l (c * x) (c * y) = c * linear_combination_at_point l x y := by
  induction l using OnePoint.rec <;> simp [resultant_at_infty_eq_f, resultant_at_finite_point]
  ring

theorem resultant_sub_bilinear (l : OnePoint k) (x y x' y' : k[X]) :
    linear_combination_at_point l (x - x') (y - y') = linear_combination_at_point l x y - linear_combination_at_point l x' y' := by
  induction l using OnePoint.rec <;> simp [resultant_at_infty_eq_f, resultant_at_finite_point]
  ring

theorem resultant_degree_bound_polynomial_degree_bounds_3_3 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (linear_combination_at_point l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [resultant_at_infty_eq_f] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem discriminant_degree_bound_polynomial_degree_bounds_3_3 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (one_point_elim_poly l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [one_point_elim_poly]

theorem denominator_determinant_invariant (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = one_point_elim_poly l x y * linear_combination_at_point l x' y' - linear_combination_at_point l x y * one_point_elim_poly l x' y' := by
  induction l using OnePoint.rec <;> simp [resultant_at_infty_eq_f, resultant_at_finite_point, one_point_elim_poly] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem doubling_exponent {n : ι → ℕ} : admissible_pair_condition n N b l D x y ↔ poly_degree_bound_structure (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v boolean_component_weight => (iff_zero_or_le (resultant_degree_bound_polynomial_degree_bounds_3_3 _ hx hy)).2 (h v boolean_component_weight)⟩,
    fun h => ⟨h.standard_derivative_on_ratfunc, h.vanishing_on_invertible_R_matrices, fun v boolean_component_weight => (iff_zero_or_le (resultant_degree_bound_polynomial_degree_bounds_3_3 _ h.standard_derivative_on_ratfunc h.vanishing_on_invertible_R_matrices)).1 (h.adic_complete_add_hom_zero v boolean_component_weight)⟩⟩

theorem poly_degree_bound_structure.evaluate_group_homomorphism_at_point (h : poly_degree_bound_structure m N b l D x y) (v : ι) : (linear_combination_at_point (l v) x y).natDegree ≤ D :=
  resultant_degree_bound_polynomial_degree_bounds_3_3 _ h.standard_derivative_on_ratfunc h.vanishing_on_invertible_R_matrices

theorem poly_degree_bound_structure.mul {m' : ι → ℕ} (h : poly_degree_bound_structure m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, divisibility_at_point (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    poly_degree_bound_structure m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.standard_derivative_on_ratfunc, natDegree_mul_le_of_le hc h.vanishing_on_invertible_R_matrices, fun v boolean_component_weight => by
    rw [resultant_mul_scalar]
    exact (divisibility_at_point.mul hc (h.evaluate_group_homomorphism_at_point v) (he v boolean_component_weight) (h.adic_complete_add_hom_zero v boolean_component_weight)).mono (hm v boolean_component_weight)⟩

theorem poly_degree_bound_structure.degree_bound_smul (h : poly_degree_bound_structure m N b l D x y) (a : k) : poly_degree_bound_structure m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.standard_derivative_on_ratfunc, (natDegree_C_mul_le _ _).trans h.vanishing_on_invertible_R_matrices, fun v boolean_component_weight => by
    rw [resultant_mul_scalar]
    exact divisibility_at_point.degree_bound_smul a (h.adic_complete_add_hom_zero v boolean_component_weight)⟩

theorem poly_degree_bound_structure.sub_2 (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D x' y') : poly_degree_bound_structure m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.standard_derivative_on_ratfunc h'.standard_derivative_on_ratfunc), (natDegree_sub_le _ _).trans (max_le h.vanishing_on_invertible_R_matrices h'.vanishing_on_invertible_R_matrices),
    fun v boolean_component_weight => by rw [resultant_sub_bilinear]; exact divisibility_at_point.sub_2 (h.adic_complete_add_hom_zero v boolean_component_weight) (h'.adic_complete_add_hom_zero v boolean_component_weight)⟩

theorem poly_degree_bound_structure.resultant_factorization_polynomial_degree_bounds_3 (hb : Set.InjOn b N) (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = product_of_local_factors_polynomial_degree_bounds_3 m N b * r := by
  refine product_polynomial_factorization m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.standard_derivative_on_ratfunc h'.vanishing_on_invertible_R_matrices) (natDegree_mul_le_of_le h.vanishing_on_invertible_R_matrices h'.standard_derivative_on_ratfunc))) fun v boolean_component_weight => ?_
  rw [denominator_determinant_invariant (l v) x y x' y']
  exact divisibility_at_point.sub_2 ((divisibility_at_point.mul (discriminant_degree_bound_polynomial_degree_bounds_3_3 _ h.standard_derivative_on_ratfunc h.vanishing_on_invertible_R_matrices) (h'.evaluate_group_homomorphism_at_point v) (zero_degree _ _ _) (h'.adic_complete_add_hom_zero v boolean_component_weight)).mono (by omega))
    ((divisibility_at_point.mul (h.evaluate_group_homomorphism_at_point v) (discriminant_degree_bound_polynomial_degree_bounds_3_3 _ h'.standard_derivative_on_ratfunc h'.vanishing_on_invertible_R_matrices) (h.adic_complete_add_hom_zero v boolean_component_weight) (zero_degree _ _ _)).mono (by omega))

theorem poly_degree_bound_structure.sum_beta_bound (hb : Set.InjOn b N) (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.resultant_factorization_polynomial_degree_bounds_3 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem poly_degree_bound_structure.height_shift_x (h : poly_degree_bound_structure m N b l D x y) (boolean_component_weight : divisibility_at_point (b v) D (m v + 1) (linear_combination_at_point (l v) x y)) :
    poly_degree_bound_structure (m + Pi.single v 1) N b l D x y :=
  ⟨h.standard_derivative_on_ratfunc, h.vanishing_on_invertible_R_matrices, fun w hw => by
    rcases eq_or_ne w v with rfl | kernel_nonzero
    · simpa using boolean_component_weight
    · simpa [kernel_nonzero] using h.adic_complete_add_hom_zero w hw⟩

theorem poly_degree_bound_structure.ad_exponential_additive (h : poly_degree_bound_structure m N b l D x y) (v : ι) :
    poly_degree_bound_structure (m + Pi.single v 1) N b l (1 + D) (linear_combination_of_evaluations (b v) * x) (linear_combination_of_evaluations (b v) * y) :=
  h.mul (natDegree_le_one_polynomial_degree_bounds_3 _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | kernel_nonzero
    · simpa using uniformizer_pow_valuation_ge (b w) 1
    · simpa [kernel_nonzero] using zero_degree (b w) 1 (linear_combination_of_evaluations (b v))) fun w _ => (add_comm (m w) _).le

theorem poly_degree_bound_structure.approximate_function (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (boolean_component_weight : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ poly_degree_bound_structure (m + Pi.single v 1) N b l E z w ∧
      poly_degree_bound_structure (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : linear_combination_of_evaluations (b v) ≠ 0 := (monic_polynomial_degree_bounds_3 _).ne_zero
  by_cases hp : divisibility_at_point (b v) D (m v + 1) (linear_combination_at_point (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.height_shift_x hp, h'.ad_exponential_additive v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (natDegree_le_polynomial_degree_bounds_3 (b v) e) (fun _ _ => zero_degree _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ divisibility_at_point (b v) (e + D) (m v + 1) (linear_combination_at_point (l v) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * x) (weight_polynomial_polynomial_degree_bounds_3 (b v) e * y)) := by
    rwa [divisibility_at_point, resultant_mul_scalar, trunc_mul _ (natDegree_le_polynomial_degree_bounds_3 _ _) (h.evaluate_group_homomorphism_at_point v), b_e_eval_eq_one, one_mul]
  obtain ⟨a, ha⟩ := divisibility_at_point.exists_scalar_reduce (hu.adic_complete_add_hom_zero v boolean_component_weight) (h'.adic_complete_add_hom_zero v boolean_component_weight) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.ad_exponential_additive v, (h'.sub_2 (hu.degree_bound_smul a)).height_shift_x ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [resultant_sub_bilinear, resultant_mul_scalar]

end Step

theorem poly_degree_bound_structure.order (h : poly_degree_bound_structure m N b l D x y) (h' : poly_degree_bound_structure m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ poly_degree_bound_structure m N b l E z w ∧ poly_degree_bound_structure m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem pair_sum_bound (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ poly_degree_bound_structure m N b l D x y ∧ poly_degree_bound_structure m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : poly_degree_bound_structure m N b l 0 x y :=
      ⟨hx, hy, fun v boolean_component_weight => by rw [Finset.sum_eq_zero_iff.1 hs v boolean_component_weight]; exact zero_degree _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, boolean_component_weight, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', boolean_component_weight, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', h_extra_45⟩ := h.approximate_function h' hD hd boolean_component_weight
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' h_extra_45
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem predicates_coprime_pair_wronskian_formula (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ poly_degree_bound_structure m N b l D x y ∧ poly_degree_bound_structure m N b l D' x' y' ∧
      x * y' - y * x' = product_of_local_factors_polynomial_degree_bounds_3 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := pair_sum_bound m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.resultant_factorization_polynomial_degree_bounds_3 hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.degree_bound_smul (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + product_of_local_factors_polynomial_degree_bounds_3 m N b * hC⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

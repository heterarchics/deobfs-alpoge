module
public import Proofs.bounded_polynomial_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial
open scoped Polynomial.Bivariate

namespace approximable_by_bounded_polys

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {u v w : K}
include hG

private theorem approx_sum_of_poly {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, approximable_by_bounded_polys F J x y (G^[i] b) (a j)) (boolean_component_weight : approximable_by_bounded_polys F J x y (G^[i] b) v) :
    approximable_by_bounded_polys F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.iterate_G_sum_bound 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine approximable_by_bounded_polys.finsum_x hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact approximable_by_bounded_polys.mul hG (i := i + 1) (approximable_by_bounded_polys.up hG (ha j) (Nat.le_succ i))
    (approximable_by_bounded_polys.pow hG boolean_component_weight (hj'.trans hd))

theorem aeval {p : F[X]} (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (hp : (make_size_from_height_scaled F J).poly_height_instance.size p ≤ G^[i] b) :
    approximable_by_bounded_polys F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine approximable_by_bounded_polys.up hG (approx_sum_of_poly hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((make_size_from_height_scaled F J).natDegree_bounded_by_family hG hp) (Nat.le_succ i)
  · exact fun j => const ((make_size_from_height_scaled F J).coeff_bound_via_house hG hp j)
  · exact approximable_by_bounded_polys.up hG h (Nat.le_succ i)

theorem approx_aevalAeval {P : F[X][Y]} (hu : approximable_by_bounded_polys F J x y (G^[i] b) u)
    (boolean_component_weight : approximable_by_bounded_polys F J x y (G^[i] b) v) (hP : (make_size_from_height_scaled F J).half_module.size P ≤ G^[i] b) :
    approximable_by_bounded_polys F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine approximable_by_bounded_polys.up hG (approx_sum_of_poly hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((make_size_from_height_scaled F J).poly_height_instance.natDegree_bounded_by_family hG hP) (by omega)
  · exact fun j => approximable_by_bounded_polys.aeval hG (i := i + 1) (approximable_by_bounded_polys.up hG hu (Nat.le_succ i))
      ((make_size_from_height_scaled F J).poly_height_instance.coeff_bound_via_house hG hP j)
  · exact approximable_by_bounded_polys.up hG boolean_component_weight (by omega)

theorem trans (h : approximable_by_bounded_polys F J u v (G^[i] b) w) (hu : approximable_by_bounded_polys F J x y (G^[i] b) u)
    (boolean_component_weight : approximable_by_bounded_polys F J x y (G^[i] b) v) : approximable_by_bounded_polys F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ h_log_height_nonneg_2]
  rw [hw]
  exact approximable_by_bounded_polys.div_at_succ hG (i := i + 10) (approximable_by_bounded_polys.approx_aevalAeval hG hu boolean_component_weight hP)
    (approximable_by_bounded_polys.approx_aevalAeval hG hu boolean_component_weight hQ)

theorem clear_rational_denominators {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, approximable_by_bounded_polys F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (make_size_from_height_scaled F J).half_module.size (P a) ≤ G^[i + 2] b) ∧
      (make_size_from_height_scaled F J).half_module.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold approximable_by_bounded_polys at hf
  choose P Q hP hQ h_log_height_nonneg_2 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h_antidiag_card_bound : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (make_size_from_height_scaled F J).half_module.dual_scalar_mul_le hG (hG.up (hP a) (Nat.le_succ i))
      ((make_size_from_height_scaled F J).half_module.valuation_prod_le_prod hG (h_antidiag_card_bound a) fun c _ => hQ c)
  · exact hG.up ((make_size_from_height_scaled F J).half_module.valuation_prod_le_prod hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => h_log_height_nonneg_2 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end approximable_by_bounded_polys

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

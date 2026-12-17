module

public import Proofs.weighted_local_contributions
import Proofs.polynomial_defect_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section Split
variable {k : Type} [Field k] {ι : Type}
open polynomial_degree_bounds in
theorem exists_polynomial_pair_with_determinant (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ admissible_pair_condition n N b l (∑ v ∈ N, n v - G) x y ∧
      admissible_pair_condition n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = arithmetic_polynomial n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := predicates_coprime_pair_wronskian_formula (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, doubling_exponent.2 (by convert h using 1; omega),
    doubling_exponent.2 (by convert h' using 1; omega), product_polynomial_doubling_exponents n N b ▸ hd⟩
open polynomial_degree_bounds in
theorem coprime_pair_bound {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : admissible_pair_condition n N b l (∑ v ∈ N, n v - G) x y)
    (h' : admissible_pair_condition n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = arithmetic_polynomial n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → approx_error (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → approx_error (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ product_polynomial_doubling_exponents n N b ▸ product_polynomial_nonzero _ N b
  rw [sum_identity_polynomial_degree_bounds_3]
  have s := doubling_exponent.1 h; have s' := doubling_exponent.1 h'
  exact ⟨fun e => by have := coprime_fraction_equals_degree hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := weight_sum_bound_polynomial_degree_bounds_3 hb s e; omega⟩
private theorem exists_polynomial_pair_even_exponent {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → global_weighted_sum a N f g = 2 * G) ∧ (f * y ≠ g * x → global_weighted_sum a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    exists_polynomial_pair_with_determinant (fun v => a v / 2) N id id (Set.injOn_id _)
  have idempotent_commutes_with_a : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => idempotent_commutes_with_a ▸ coprime_pair_bound (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact polynomial_degree_bounds.product_polynomial_nonzero (fun v => 2 * (a v / 2)) N id
    (by rw [polynomial_degree_bounds.product_polynomial_doubling_exponents, ← hd, hxy.1, hxy.2]; ring)
theorem exists_coprime_pair_nonneg (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, optimal_coprime_pair a N f g ∧ 0 ≤ global_weighted_sum a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := exists_polynomial_pair_even_exponent ha N
  obtain ⟨f, g, hfg, e⟩ := polynomial_degree_bounds.exists_additive_equiv_composition x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem positive_implies_proportional {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < global_weighted_sum a N f g)
    (hp' : 0 < global_weighted_sum a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := exists_polynomial_pair_even_exponent ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem well_defined_on_proportional {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : reduce_modulo_place f g = reduce_modulo_place f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    polynomial_degree_bounds.coprime_factorization_polynomial_degree_bounds_3 h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (polynomial_degree_bounds.scalar_invariance_of_polynomial_degree_bounds_3_3 hu.ne_zero f g).symm
theorem lipschitz_in_exponent (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |global_weighted_sum a N f g - global_weighted_sum a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [global_weighted_sum, approx_error, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => polynomial_degree_bounds.lipschitz_in_a _ _ _ _ f g)
end Split

end entropy_decomposition_determinant.probabilistic_independence_bounds

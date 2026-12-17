module

public import Proofs.local_deficiency_weighted
import Proofs.resultant_defect_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section Split
variable {k : Type} [Field k] {ι : Type}
theorem existence_bounded_polynomial_pair (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ bounded_with_local_conditions n N b l (∑ v ∈ N, n v - G) x y ∧
      bounded_with_local_conditions n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = product_of_local_factors_probabilistic_independence_bounds n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := polynomial_degree_bounds.exists_wronskian_pair_injective (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, polynomial_degree_bounds.even_exponent_reduction.2 ?_, polynomial_degree_bounds.even_exponent_reduction.2 ?_,
    hd.trans (polynomial_degree_bounds.product_of_local_factors_doubling n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem coprime_pair_invariant_bound {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : bounded_with_local_conditions n N b l (∑ v ∈ N, n v - G) x y)
    (h' : bounded_with_local_conditions n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = product_of_local_factors_probabilistic_independence_bounds n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → approx_error (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → approx_error (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [polynomial_degree_bounds.even_exponent_reduction] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have moller_character_formula : x * y' - y * x' ≠ 0 := by
    rw [hd, ← polynomial_degree_bounds.product_of_local_factors_doubling]
    exact polynomial_degree_bounds.product_of_local_factors_ne_zero _ N b
  rw [polynomial_degree_bounds.defect_sum_formula]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := polynomial_degree_bounds.resultant_equals_defect_when_complementary hb h h' (by omega) moller_character_formula hfg e
    omega
  · have := polynomial_degree_bounds.weight_sum_bound_via_resultant hb h e
    omega
private theorem existence_even_multiplicity_bound {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → global_weighted_sum a N f g = 2 * G) ∧ (f * y ≠ g * x → global_weighted_sum a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := existence_bounded_polynomial_pair n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => coprime_pair_invariant_bound (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← polynomial_degree_bounds.product_of_local_factors_doubling] at hd
  exact polynomial_degree_bounds.product_of_local_factors_ne_zero _ _ _ hd.symm
theorem nonneg_invariant_for_even_multiplicity (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, optimal_coprime_pair a N f g ∧ 0 ≤ global_weighted_sum a N f g := by
  obtain ⟨G, x, y, -, distance_p1X_2L⟩ := existence_even_multiplicity_bound ha N
  obtain ⟨f, g, hfg, e⟩ := polynomial_degree_bounds.exists_B_matching_F x y
  have hG := (distance_p1X_2L f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (distance_p1X_2L f' g' h').1 e']
  · have := (distance_p1X_2L f' g' h').2 e'
    omega
theorem positive_invariant_uniqueness {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < global_weighted_sum a N f g) (hp' : 0 < global_weighted_sum a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, distance_p1X_2L⟩ := existence_even_multiplicity_bound ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < global_weighted_sum a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (distance_p1X_2L f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem invariant_well_defined_on_ratios {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    reduce_modulo_place f g = reduce_modulo_place f' g' := by
  obtain ⟨c, rfl, rfl⟩ := polynomial_degree_bounds.coprime_factorization_of_proportional_pair h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (polynomial_degree_bounds.polynomial_resultant_scale_invariant hu.ne_zero f g).symm
theorem invariant_lipschitz_in_multiplicity (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |global_weighted_sum a N f g - global_weighted_sum a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [global_weighted_sum, global_weighted_sum, approx_error, approx_error, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => polynomial_degree_bounds.weight_function_lipschitz _ _ _ _ f g)
end Split

end entropy_decomposition_determinant.probabilistic_independence_bounds

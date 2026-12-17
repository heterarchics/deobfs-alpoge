import Proofs.algebraic_height_properties
import Proofs.monomial_degree_bounds

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

section column_truncation_submodule
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_norm_equals_log_span_norm (x : 𝓞 F) : normalized_norm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold normalized_norm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem abs_norm_span_product {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem log_ideal_norm_product {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    normalized_norm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * normalized_norm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [log_abs_norm_equals_log_span_norm, abs_norm_span_product]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, log_abs_norm_equals_log_span_norm]

theorem sum_range_succ_double (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem ex_sum_bounded_by_r_pow_four {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := sum_range_succ_double (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have reduction_coordinate_height_dichotomy : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem log_height_one_nonpositive (hL : height_axioms_prop_algebraic_height_and_house_bound_3) : log_house (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [negation_vector]

theorem log_height_power_subadditive (hL : height_axioms_prop_algebraic_height_and_house_bound_3) (x : 𝓞 F) (k : ℕ) : log_house (x ^ k) ≤ k * log_house x := by
  induction k with
  | zero => simpa using log_height_one_nonpositive hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem log_height_product_subadditive (hL : height_axioms_prop_algebraic_height_and_house_bound_3) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    log_house (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * log_house (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using log_height_one_nonpositive hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, log_height_power_subadditive hL (u a) (k a)]

end column_truncation_submodule

end bounded_height_framework.F

module

public import Proofs.sl2_rational_approximation
public import Proofs.sl2_filtration_cover
public import Proofs.coprime_pair_weighted_sum
import Proofs.step_filtration_decomp

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : finite_strict_complete_distance.{0} K}

theorem sl2f_structure.eq_matrix_block_congruence (S : sl2f_structure M) {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) {k : ℕ} (D D' : matrix_step_function_data_structure M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.filter_structure_shift_lift_convexity ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.sl2f_apply_one_point (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_w_lt_one : ∀ f' g', IsCoprime f' g' →
      approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.prime_power_vanishing.box_sum_over_finite_set (s, 1) =
      ((approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.sl2f_apply_one_point (reduce_modulo_place f g s) ⊞₂ D.prime_power_vanishing.box_sum_over_finite_set (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (filtration_weighted_representation.one_point_injective_from_span hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_polynomial_pair_with_determinant n Finset.univ _ l hb
  have key {f g} := coprime_pair_bound (f := f) (g := g) hb hG h h' hd
  have fib {f g} := filtration_weighted_representation.filtration_decomposition_coprime (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases embed_extended_into_augmented : f * y = g * x
  · rw [(key hfg).1 embed_extended_into_augmented, fib hfg embed_extended_into_augmented s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := h_w_lt_one f₀ g₀ h₀; have h2 := (key hfg).2 embed_extended_into_augmented
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [normed_smul_metric_space.zero_smul']

end entropy_decomposition_determinant.probabilistic_independence_bounds

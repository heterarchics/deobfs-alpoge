module

public import Proofs.regular_point_evaluation
public import Proofs.sl2_group_action_map
public import Proofs.coprime_polynomial_invariants
import Proofs.coprime_step_filtration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : finite_strict_complete_distance.{0} K}

theorem sl2_compatible_structure.coprime_polynomial_valuation_identity (S : sl2_compatible_structure M) {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) {k : ℕ} (D D' : matrix_step_function_data_structure M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.filter_structure_shift_lift_convexity ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.one_point_to_flag (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_w_lt_one : ∀ f' g', IsCoprime f' g' → approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.mk_step_function_data.support_pair (s, 1) = ((approx_error (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.one_point_to_flag (reduce_modulo_place f g s) ⊞₂ D.mk_step_function_data.support_pair (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    filtration_weighted_representation.b_is_injective hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := existence_bounded_polynomial_pair n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @filtration_weighted_representation.coprime_step_filtration_identity _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have distance_p1X_2L := coprime_pair_invariant_bound hb hG h h' hd hfg
  by_cases embed_extended_into_augmented : f * y = g * x
  · rw [distance_p1X_2L.1 embed_extended_into_augmented, split hfg embed_extended_into_augmented s]
    congr 3
  ·
    obtain ⟨f', g', hc, h_matching⟩ := filtration_weighted_representation.exists_B_matching_F (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, filtration_weighted_representation.product_equals_square, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (filtration_weighted_representation.prod_linear_factors_ne_zero b n) (filtration_weighted_representation.prod_linear_factors_ne_zero b n) hd.symm
    have uniform_valuation_bound_valuation_bound_construction := h_w_lt_one f' g' hc
    rw [(coprime_pair_invariant_bound hb hG h h' hd hc).1 h_matching] at uniform_valuation_bound_valuation_bound_construction
    have low := distance_p1X_2L.2 embed_extended_into_augmented
    obtain rfl : G = 0 := by omega
    rw [split hc h_matching s, Int.toNat_eq_zero.2 (by omega)]
    simp
end entropy_decomposition_determinant.probabilistic_independence_bounds

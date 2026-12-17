module
public import Proofs.galois_filtration_valuation_ext
public import Proofs.weighted_entropy_sections
public import Proofs.coboundary_entropy
import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_of_over_finset_field_galois_approximation {h : masking_structure L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (span_of_finset_pairwise s p).step_mean = ∑ i ∈ s, (p i).step_mean := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem zero_coboundary_is_identity {h : masking_structure L} {y : h.W.M.F} (hm : y.step_mean = 0) : y.is_rat_of = y := by
  have h1 : dist y.is_rat_of y = |y.step_mean| := by
    rw [dist_comm]
    exact measure_minkowski_constructions.asymptotic_bounds_and_scaling.dist_eq_abs_val (by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem loc_construction_vanishes {h : masking_structure L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, saturation_set → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 h.W Z t).step_mean = 0 := by
  unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
  rw [sum_of_over_finset_field_galois_approximation]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, additive_combinatorics_sieve.localized_coboundary_vanishes h.W (hL j), mul_zero]

end additive_combinatorics_sieve.Field.field_galois_approximation

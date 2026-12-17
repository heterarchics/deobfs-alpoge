module
public import Proofs.submodule_step_truncation
public import Proofs.height_map_lower_bound
public import Proofs.function_value_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_coloring_bounds
open submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem step_function_bound_submodule_step_coloring_bounds (hk : 1 ≤ k) (E : h.matrix_family_structure k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.antitone_word_structure E s W) (n : ℤ) :
    finite_strict_complete_distance.theta_log_map ((sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule
        (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
  have reduce_polynomial_identity_to_S : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [finite_strict_complete_distance.rank_direct_sum_additive, matrix_step_filtration_foundations.card_pi_unit_eq_sum]
  have h1 := function_value_bound.bound_on_function_value E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => finite_strict_complete_distance.rank_monotone_in_naturals (reduce_polynomial_identity_to_S p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), finite_strict_complete_distance.theta_log_map (W (n - 3)) = (∑ v, s v : ℕ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end submodule_step_coloring_bounds
end additive_combinatorics_sieve.Field

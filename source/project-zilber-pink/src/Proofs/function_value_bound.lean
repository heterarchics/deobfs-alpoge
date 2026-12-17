module
public import Proofs.submodule_step_truncation
import Proofs.valuation_interpolation_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.submodule_step_coloring_bounds.function_value_bound
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem bound_on_function_value (E : h.matrix_family_structure k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.antitone_word_structure E s W) (hk : 1 ≤ k) (n : ℤ) :
    finite_strict_complete_distance.theta_log_map (submodule_step_entropy_bounds.sub_infimum E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
  classical
  have reduce_polynomial_identity_to_S : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      finite_strict_complete_distance.theta_log_map ((E.z v).step ((m : ℝ) * s v - i)) ≤ finite_strict_complete_distance.theta_log_map (W (m - 2)) := by
    intro v m i hi
    apply finite_strict_complete_distance.rank_monotone_in_naturals
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.theta_log_map ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.theta_log_map ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (reduce_polynomial_identity_to_S v m i (Finset.mem_range.mp hi)).trans (finite_strict_complete_distance.rank_monotone_in_naturals (hW.anti (by omega)))
      _ = (s v : ℝ) * finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : finite_strict_complete_distance.theta_log_map (submodule_step_entropy_bounds.sub_infimum E s (n - 2) 1) ≤ finite_strict_complete_distance.theta_log_map (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : submodule_step_entropy_bounds.sub_infimum E s (n - 2) 1 ≤ submodule_step_entropy_bounds.sub_step E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (finite_strict_complete_distance.rank_monotone_in_naturals hle).trans ?_
    unfold submodule_step_entropy_bounds.sub_step
    rw [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.ker_invertible_matrix_trivial (matrix_step_filtration_foundations.matrix_map_det_nonzero (E.det v0) 1)), matrix_step_filtration_foundations.card_pi_unit_eq_sum,
      Fin.sum_univ_one]
    apply finite_strict_complete_distance.rank_monotone_in_naturals
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := submodule_step_entropy_bounds.filtration_interpolation.valuation_degree_subadditivity E s (n - 1) (∑ v, s v + 1)
  have h2 := submodule_step_entropy_bounds.filtration_interpolation.valuation_degree_subadditivity E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end additive_combinatorics_sieve.Field.submodule_step_coloring_bounds.function_value_bound

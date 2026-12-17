module

public import Proofs.integral_element_embedding
public import Proofs.submodule_map_preimage
public import Proofs.step_submodule_bounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem exists_constant_bound_for_weighted_sum_inequality (d : entropy_structure A) (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) (n : ℤ) :
    d.deg (sub_infimum E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (finite_strict_complete_distance.is_pow_of_succ (W (n - 3)) - finite_strict_complete_distance.is_pow_of_succ (W (n + 2))) -
        36 * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (sub_infimum E s (n + 1) (3 * ∑ v, s v + 1)) := by
  have h := adapted_step_submodule_bounds.degree_step_difference_bound d hk E h₀ hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by ring] at h
  have hsum : ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) =
      ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  rw [hsum] at h
  exact h

end additive_combinatorics_sieve

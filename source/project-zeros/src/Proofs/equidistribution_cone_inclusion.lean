module
public import Proofs.cone_decomposition_equidistribution
import Proofs.equidistribution_density
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem equidistribution_preserved_under_inclusion {m N : ℕ} [NeZero N] {E : product_finite_type → Unit × Fin (m + 1) → ZMod N} (hE : uniform_random_variable E) :
    uniform_random_variable fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.indep_equiv_map hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem from_cone_construction {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (r m k n : ℕ) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => span_of_finset_pairwise Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • kernel_quotient_path_construction (w.core P).W' fun o => E o α) ⊞₂
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    approx_pair_shift_probabilistic_independence_bounds_2 δ x (build_cone_element_from (w := w) r m k n g i₀ kl uniform_zero_bound P) := by
  intro E E' hE
  have h_k_exists_2 : uniform_random_variable E' := independent_family_measure.pair_independent_snd hE
  rw [main_decomposition_via_unit_prod_fin r m k n g i₀ kl uniform_zero_bound P hP hmn E' (equidistribution_preserved_under_inclusion h_k_exists_2)]
  exact h E E' hE

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution

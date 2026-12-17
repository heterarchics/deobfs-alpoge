module

public import Proofs.fiber_partition_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.constant_map_degeneracy

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem constant_map_Y_eq_smul {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : product_finite_type → Γ) :
    (Z_F_property (fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 f) n).Y X = (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o))
    rw [Nat.cast_zero, normed_smul_metric_space.zero_smul']
  | succ n ih =>
    show (Z_F_property (fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 f) n).Y X ⊞₂ (fiber_indicator_fiber_partition_decomposition (w := w) 1 f).Y X = _
    rw [ih, fiber_indicator_y_eval, entropy_decomposition_determinant.normed_smul_metric_space.op_smul_add]
    push_cast
    rfl

theorem add_degeneracy_property {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    corner_distance_structure (add (Z_F_property (fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 T) r) (fiber_indicator_fiber_partition_decomposition ρ₀ T)) (scaled_transform_bundle ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((Z_F_property (fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 T) r).Y X ⊞₂ (fiber_indicator_fiber_partition_decomposition (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)) ≤ 0
  rw [constant_map_Y_eq_smul, fiber_indicator_y_eval, entropy_decomposition_determinant.normed_smul_metric_space.op_smul_add, dist_self]

end spectral_character_approximation.sieve_equidistribution.constant_map_degeneracy

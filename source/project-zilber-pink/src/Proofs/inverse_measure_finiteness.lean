module
public import Proofs.add_circle_log_map

@[expose] public section

open MeasureTheory
noncomputable section
namespace additive_combinatorics_sieve.frobenius_energy_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime]

theorem measure_of_univ_eq_log : inverse_measure_on_Ico p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.log_pushforward_of_Ico (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem is_finite_measure_frobenius_energy_measure : IsFiniteMeasure (inverse_measure_on_Ico p) :=
  ⟨by rw [measure_of_univ_eq_log]; exact ENNReal.ofReal_lt_top⟩

theorem entropy_real_part : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
  rw [Measure.real, measure_of_univ_eq_log, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end additive_combinatorics_sieve.frobenius_energy_measure

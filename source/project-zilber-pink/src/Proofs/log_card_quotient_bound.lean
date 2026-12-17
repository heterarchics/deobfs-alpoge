module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.cardinality_log_quotient_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_quotient_bound {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ r_val := by
  classical
  have hd : Module.finrank ℤ (𝓞 L) = Fintype.card w.D := Module.finrank_eq_card_basis w.ω
  have hle : Ideal.span {((p.1.P : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact prime_in_ker p.1.ι
  have hN : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Fintype.card w.D := by
    have hcast : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) ≤ (p.1.P : ℕ) ^ Fintype.card w.D := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN] at h1
    have h2 := Nat.le_of_dvd (pow_pos p.1.P.2.pos _) h1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
  have hT : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ r_val :=
    calc (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ (((p.1.P : ℕ) ^ Fintype.card w.D : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = (prime_ideal_degree p : ℝ) ^ Fintype.card w.D := by push_cast; rfl
      _ ≤ r_val := K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.cardinality_log_quotient_bounds

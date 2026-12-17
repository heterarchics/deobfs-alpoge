module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_norm_log_identity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA commuting_subalgebra_def : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, saturation_set → uniform_ball w.D (q α)}
  {V : ∀ α, saturation_set → Θ α} {Ps : Finset (transcendental_witness L)}

open Classical in
theorem field_norm_log_identity_2 (p : transcendental_witness L) :
    1 ≤ prime_power_exponent p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (prime_power_exponent p) + Real.log (prime_ideal_degree p : ℝ) := by
  have hPp : (prime_ideal_degree p).Prime := p.1.P.2
  have hP1 : 1 < prime_ideal_degree p := hPp.one_lt
  have hq_inv : (0 : ℝ) < (prime_ideal_degree p : ℝ) := by exact_mod_cast hPp.pos
  have hle : Ideal.span {((prime_ideal_degree p : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact prime_in_ker p.1.ι
  have hnorm : Ideal.absNorm (Ideal.span {((prime_ideal_degree p : ℕ) : 𝓞 L)}) =
      prime_ideal_degree p ^ Module.finrank ℤ (𝓞 L) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap]
    simp
  have hdvd : Ideal.absNorm (RingHom.ker p.1.ι) ∣ prime_ideal_degree p ^ Module.finrank ℤ (𝓞 L) :=
    hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact RingHom.ker_ne_top p.1.ι (Ideal.absNorm_eq_one_iff.1 (by simpa using hm))
  have hf : prime_ideal_conductor p = m := by
    change Nat.log (prime_ideal_degree p) (Ideal.absNorm (RingHom.ker p.1.ι)) = m
    rw [hm]
    exact Nat.log_pow hP1 m
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = prime_ideal_degree p ^ m := by
    rw [← hm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : prime_power_exponent p = (prime_ideal_degree p : ℝ) ^ (m - 1) := by
    rw [prime_power_exponent, hf]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact one_le_pow₀ (by exact_mod_cast hP1.le)
  · rw [hcard, hQ, ← Real.log_mul (pow_pos hq_inv _).ne' hq_inv.ne', ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
    push_cast
    rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_norm_log_identity

module
public import Proofs.interpolation_swap_structure
public import Proofs.bounded_independent_elements
public import Proofs.frobenius_ideal_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_fintype_with_injectivity_and_house_bound (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ Fintype.card C = prime_ideal_degree p ^ prime_ideal_conductor p ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧
      (∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v => p.1.ι (τ • ul v)) ∧
        ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  obtain ⟨C, hF, hD, c₀, ul, h0, hcard, -, hT, hinj, hneg, h_coeff_bound_2⟩ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.bounded_independent_elements_existence.existence_small_house_elements K
  have hq : Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfix : ∀ n : ℤ, σ • (n : 𝓞 L) = n := fun n => by
    have h := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
    rwa [MulSemiringAction.toRingHom_apply] at h
  refine ⟨C, hF, hD, c₀, ul, h0, hcard, ?_, hT, ?_, h_coeff_bound_2⟩
  · have hN : Ideal.absNorm (RingHom.ker p.1.ι) =
        (p.1.P : ℕ) ^ ramification_index_log L p.1.P (RingHom.ker p.1.ι) := (absNorm_equals_prime_pow_degree p).1
    show Fintype.card C = (p.1.P : ℕ) ^ ramification_index_log L p.1.P (RingHom.ker p.1.ι)
    rw [← hcard, ← hq]
    exact hN
  · intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨hinj, hneg⟩
    · refine ⟨fun v v' h => hinj ?_, fun v n hn h => hneg v n hn ?_⟩
      · have h' : p.1.ι (ul v) = p.1.ι (ul v') := by simpa only [one_smul] using h
        show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
        rw [K.frob, K.frob, h']
      · have h' : ul v = (n : 𝓞 L) := by simpa only [one_smul] using h
        rw [h', hfix]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_parameter_bounds_and_existence

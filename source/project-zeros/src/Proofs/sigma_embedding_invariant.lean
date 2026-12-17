module

public import Proofs.automorphism_energy
import Proofs.cone_decomposition_validity
import Proofs.p_adic_sieve_approximation
import Proofs.row_operation_weight_decomp
import Proofs.row_update_equidistribution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sigma_modify_embedding_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L)

def modify_embedding_sigma {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem product_invariant_under_sigma_modify {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, decreasing_truncated_sequence_prop n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → product_finite_type → 𝓞 L}
    (hE : w.evasion_condition_field_sieve_construction_2 P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (A i) (modify_embedding_sigma σ E i)) =
      span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : uniform_random_variable fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_neg h7]
  change w.omega_is_good.cone_module_from_family P n A (modify_embedding_sigma σ E) = w.omega_is_good.cone_module_from_family P n A E
  rw [main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P h7, main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve _ P h7]
  congr 1
  have kernel_nonzero_2 : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = update_add_multiple_additive_combinatorics_sieve (H T) (0, a) (1, a) σ := by
    intro T a h_18
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, update_add_multiple_additive_combinatorics_sieve, h_18]
      · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply, h]
    · simp [H, update_add_multiple_additive_combinatorics_sieve, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (uniform_random_variable fun o i => H T i o) ∧
      Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A (fun o i => H T i o) = Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T h_18 ih =>
      rw [step T a h_18]
      refine ⟨additive_combinatorics_sieve.row_update_energy_increment.independence_add_right ih.1 (kernel_nonzero_2 a) σ, ?_⟩
      rw [← ih.2]
      have h_nilpotent_3 : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have h_approx_cond_14 := Cone.invariant_under_update (w.omega_is_good.sys P h7) hA (kernel_nonzero_2 a) (0 : Fin 2) h_nilpotent_3 1 σ ih.1
      rw [← h_approx_cond_14]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [update_add_multiple_additive_combinatorics_sieve]
      · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_apply, hi]
  have cubic_diophantine_bound_for_helper_fn : modify_embedding_sigma σ E = H Finset.univ := by funext i o; simp [H, modify_embedding_sigma]
  rw [cubic_diophantine_bound_for_helper_fn]
  exact (key Finset.univ).2

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sigma_modify_embedding_invariance

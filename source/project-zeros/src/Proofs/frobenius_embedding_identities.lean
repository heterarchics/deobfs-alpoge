module

public import Proofs.spectral_approximation_main
public import Proofs.frobenius_ideal_norm

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem embedding_abs_norm_identity (p : place_type_measure_minkowski_constructions L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.ker_2 = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.absNorm_equals_prime_pow_degree p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (kernel_is_maximal_lies_over_p (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.ker_2 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have kernel_nonzero_2 : Ideal.absNorm p.1.ker_2 ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ kernel_nonzero_2)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem frobenius_power_embedding_identity (E : main_structure_spectral_character_approximation L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem aut_trivial_on_embedding (E : main_structure_spectral_character_approximation L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := exists_unique_artin_frobenius (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms = 1 * E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem frobenius_order_bound (E : main_structure_spectral_character_approximation L) (f : ℕ) (hf : Ideal.absNorm E.p.1.ker_2 = E.P ^ f) :
    E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.absNorm_equals_prime_pow_degree E.p
  have hfd : ramification_index_log L E.p.1.P E.p.1.ker_2 = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.aut_trivial_on_embedding _ fun a => ?_, ?_⟩
  · rw [frobenius_power_embedding_identity]
    have h := embedding_abs_norm_identity E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem auts_differ_by_frobenius_power (E : main_structure_spectral_character_approximation L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (same_kernel_characterized_by_frobenius (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have existence_special_eigenvector : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, frobenius_power_embedding_identity, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.aut_trivial_on_embedding (τ' * (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, existence_special_eigenvector, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end spectral_character_approximation.main_structure_spectral_character_approximation

end


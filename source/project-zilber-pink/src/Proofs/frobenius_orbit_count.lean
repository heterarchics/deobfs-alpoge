import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.frobenius_uniqueness

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem frobenius_orbit_count_centralizer (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (boolean_component_weight : v ∈ arith_frob_set σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨Q_nonneg_diagonal, h_lies_over, h_low_deg_rep, nonvanishing_cond, h_weight_result_2⟩ := boolean_component_weight
  have : Q_nonneg_diagonal.IsPrime := h_lies_over.isPrime
  have h_eval_nonzero_2 : Q_nonneg_diagonal ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← h_low_deg_rep, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have vandermonde_nonvanishing_2 : ∀ g : Gal(L/K), g • Q_nonneg_diagonal ≠ ⊥ := by
    intro g h
    apply h_eval_nonzero_2
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have centralizer_contains : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) Q_nonneg_diagonal := by
    ext I
    constructor
    · rintro ⟨Q, ⟨h_q_exists_6, weighted_sum_def, h_parity_preserving⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        Q_nonneg_diagonal Q.asIdeal (by rw [h_low_deg_rep, h_q_exists_6])
      have h1 := h_weight_result_2.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := arith_frob_uniqueness_artin_l_function_frobenius weighted_sum_def h1 h_parity_preserving
      have h_u_mem_2 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, h_u_mem_2⟩, hg.symm⟩
    · rintro ⟨⟨g, h_u_mem_2⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp h_u_mem_2, mul_inv_cancel_right]
      refine ⟨⟨g • Q_nonneg_diagonal, inferInstance, vandermonde_nonvanishing_2 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • Q_nonneg_diagonal).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact h_low_deg_rep
      · change (g • Q_nonneg_diagonal).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, nonvanishing_cond, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • Q_nonneg_diagonal)
        have h3 := h_weight_result_2.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) Q_nonneg_diagonal =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← frob_stabilizer_is_zpowers nonvanishing_cond h_weight_result_2, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe centralizer_contains).toEquiv, Subgroup.index_mul_card]

end

end artin_l_function_frobenius
end invariant_function_structure

module
public import Proofs.dual_derivations_transcendence_2
public import Proofs.transcendence_basis_bot

@[expose] public section
namespace bounded_height_framework.distance_completeness.transcendence_basis_derivation

private def eval_at_derivation {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dual_derivations_linearly_independent_transcendence_basis_dual_derivations {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (eval_at_derivation (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [eval_at_derivation, hD] using h
  · intro j _ hji
    simp [eval_at_derivation, hD, hji]
  · intro h'
    exact absurd hi h'

theorem transcendence_basis_dual_derivations {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : bounded_height_framework.V.derivation_logarithmic_matrix.existence_dual_derivations) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, shift_deriv c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, h_d_in_adjoin⟩ := hD K ⊥ T (↑) ((transcendence_basis_bot_iff _).mpr hT)
  have h_linear_map_3 : LinearIndependent K D := dual_derivations_linearly_independent_transcendence_basis_dual_derivations (x := (↑)) h_d_in_adjoin
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (h_linear_map_3.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have reindexed_eq_t : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs h_tendsto_6 => ?_⟩
    rw [hrange] at h_tendsto_6 ⊢
    simpa using hT.2 s hs (by simpa using h_tendsto_6)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((transcendence_basis_bot_iff _).mpr reindexed_eq_t)
  refine ⟨reindexed_eq_t, basisOfLinearIndependentOfCardEqFinrank' E (dual_derivations_linearly_independent_transcendence_basis_dual_derivations hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end bounded_height_framework.distance_completeness.transcendence_basis_derivation

module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n c : ℕ}

private lemma dual_matrix_rows_independent (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) : LinearIndependent K (Matrix.of fun i j => ψ i (D j)).row :=
  hψ.map' (D.constr K).symm.toLinearMap (D.constr K).symm.ker

private lemma dual_matrix_cols_span (D : Basis (Fin n) K V) {ψ : Fin c → V →ₗ[K] K}
    (hψ : LinearIndependent K ψ) :
    Submodule.span K (Set.range (Matrix.of fun i j => ψ i (D j)).col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card (dual_matrix_rows_independent D hψ), Module.finrank_fin_fun, Fintype.card_fin]

private lemma dual_matrix_independent_cols_exist (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ) :
    ∃ τ : Fin c → Fin n, Function.Injective τ ∧
      LinearIndependent K ((Matrix.of fun i j => ψ i (D j)).col ∘ τ) := by
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' K (Matrix.of fun i j => ψ i (D j)).col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hκ : Fintype.card κ = c := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, h_deformation,
      dual_matrix_cols_span D hψ, finrank_top, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hκ
  exact ⟨a ∘ e.symm, ha.comp e.symm.injective, hli.comp _ e.symm.injective⟩

private lemma dual_kernel_dim_complement {m : ℕ} (D : Basis (Fin n) K V)
    {ψ : Fin c → V →ₗ[K] K} (hψ : LinearIndependent K ψ)
    (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) : c + m = n := by
  have : FiniteDimensional K V := Module.Finite.of_basis D
  have hrange : LinearMap.range (LinearMap.pi ψ) = ⊤ := by
    rw [eq_top_iff, ← dual_matrix_cols_span D hψ, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨D j, by ext i; rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  rwa [hrange, finrank_top, Module.finrank_fin_fun, LinearMap.ker_pi, hm,
    Module.finrank_eq_card_basis D, Fintype.card_fin] at h

theorem dual_matrix_nonsingular_subblock {m : ℕ} (D : Basis (Fin n) K V) (ψ : Fin c → V →ₗ[K] K)
    (hψ : LinearIndependent K ψ) (hm : finrank K ↥(⨅ i, LinearMap.ker (ψ i)) = m) :
    ∃ C : Fin c ⊕ Fin m ≃ Fin n, (Matrix.of fun i j => ψ i (D (C (.inl j)))).det ≠ 0 := by
  classical
  obtain ⟨τ, hτ, hli⟩ := dual_matrix_independent_cols_exist D hψ
  have preservation := dual_kernel_dim_complement D hψ hm
  have hcard : Fintype.card {j // j ∉ Set.range τ} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Set.card_range_of_injective hτ).trans (Fintype.card_fin c)]
    omega
  let C : Fin c ⊕ Fin m ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective τ hτ) (Fintype.equivFinOfCardEq hcard).symm).trans
      (Equiv.sumCompl (· ∈ Set.range τ))
  refine ⟨C, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  convert hli using 1
  ext j i
  simp only [Matrix.col, C, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl, Equiv.ofInjective_apply]
  rfl

end valuation_height_bounds_3.derivations_and_power_series_independence

module
public import Proofs.prime_ideal_factorization
import Proofs.linear_form_nonvanishing
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations

open Module Fintype

public theorem submodule_rank_matrix_nonsingular_result : submodule_rank_matrix_nonsingular := by
  intro L κ μ _ _ _ r n V hn h_solution_exists hV
  classical
  set W : Submodule L (κ → L) := Submodule.span L (Set.range r)
  let ψ : Module.Dual L (κ → L) →ₗ[L] (κ → L) :=
    LinearMap.pi fun j => LinearMap.applyₗ (Pi.single j (1 : L))
  have hψ : ∀ ξ j, ψ ξ j = ξ (Pi.single j 1) := fun _ _ => rfl
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ ξ ∈ W.dualAnnihilator, ψ ξ ∈ V := by
    intro ξ hξ
    refine h_solution_exists _ fun i => ?_
    have h0 : ξ (r i) = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsum := congrArg ξ ((Pi.basisFun L κ).sum_repr (r i))
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at hsum
    simpa [hψ, hsum] using h0
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    refine (Pi.basisFun L κ).ext fun j => ?_
    simpa [hψ] using congr_fun hξ j
  let f : W.dualAnnihilator →ₗ[L] V :=
    (ψ.comp W.dualAnnihilator.subtype).codRestrict V fun ξ => map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ξ.1 ξ.2
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have hdim : card κ ≤ finrank L W + n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨T, h_symplectic_invariance, h_linear_indep_3, h_indep_14⟩ := exists_linearIndependent L (Set.range r)
  haveI : Fintype T := (LinearIndependent.setFinite h_indep_14).fintype
  have finrank_eq_card_4 : finrank L W = card T := by
    change finrank L (Submodule.span L (Set.range r)) = card T
    rw [← h_linear_indep_3, ← finrank_span_eq_card h_indep_14, Subtype.range_coe]
  set m := card κ - n with hm
  have h_applied_15 : m ≤ card T := by omega
  let emb : Fin m ↪ T := (Fin.castLEEmb h_applied_15).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin m → κ → L := fun k => (emb k : κ → L)
  have hρ : LinearIndependent L ρ := h_indep_14.comp emb emb.injective
  have height_bound_bilinear : ∀ k, ∃ i, r i = ρ k := fun k => h_symplectic_invariance (emb k).2
  choose row h_row using height_bound_bilinear
  obtain ⟨col, hcol⟩ := tangent_approximation_valuation_bounds.linear_independent_column_existence_alias L κ m ρ hρ
  have h_col_injective : Function.Injective col := by
    intro a b hab
    by_contra kernel_nonzero
    exact hcol (Matrix.det_zero_of_column_eq kernel_nonzero fun k => by simp [hab])
  let B : Finset κ := Finset.univ.image col
  have hB : ∀ x, x ∈ B ↔ x ∈ Set.range col := fun x => by simp [B]
  let τ : B ≃ Fin m := (Equiv.subtypeEquivRight hB).trans (Equiv.ofInjective col h_col_injective).symm
  have hτ : ∀ b : B, col (τ b) = b := fun b =>
    Equiv.apply_ofInjective_symm h_col_injective ⟨b, (hB b).mp b.2⟩
  refine ⟨B, fun b => row (τ b), ?_, ?_⟩
  · have : B.card = m := by
      rw [Finset.card_image_of_injective _ h_col_injective, Finset.card_univ, Fintype.card_fin]
    omega
  · have hsub : (Matrix.of fun i j : B => r (row (τ i)) j) =
        (Matrix.of fun k k' => ρ k (col k')).submatrix τ τ := by
      ext i j
      simp [h_row, hτ]
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hcol

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations

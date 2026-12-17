module
public import Proofs.fubini_integral_extension
public import Mathlib.RingTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace linear_disjointness_fubini

open scoped TensorProduct

variable {F C : Type} [Field F] [Algebra dual_algebraic_closure_Q F] [CommRing C] [Algebra dual_algebraic_closure_Q C]

private theorem linear_disjoint_extension {A B : Subalgebra dual_algebraic_closure_Q F} (H : A.LinearDisjoint B)
    (f : A →ₐ[dual_algebraic_closure_Q] C) (g : B →ₐ[dual_algebraic_closure_Q] C) :
    ∃ h : ↥(A ⊔ B) →ₐ[dual_algebraic_closure_Q] C, (∀ (x : F) (hx : x ∈ A) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = f ⟨x, hx⟩) ∧
      ∀ (x : F) (hx : x ∈ B) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = g ⟨x, hx⟩ := by
  refine ⟨(Algebra.TensorProduct.productMap f g).comp H.mulMap.symm.toAlgHom, ?_, ?_⟩
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (⟨x, hx⟩ ⊗ₜ[dual_algebraic_closure_Q] 1) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (1 ⊗ₜ[dual_algebraic_closure_Q] ⟨x, hx⟩) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp

private theorem linear_independence_downgrade {K : IntermediateField dual_algebraic_closure_Q F} {A : Subalgebra dual_algebraic_closure_Q F}
    (hA : A ≤ K.toSubalgebra) {ι : Type*} {v : ι → F} (boolean_component_weight : LinearIndependent K v) :
    LinearIndependent A v := by
  rw [linearIndependent_iff'] at boolean_component_weight ⊢
  intro s g hg i hi
  have := boolean_component_weight s (fun j => ⟨g j, hA (g j).2⟩) (by
    rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_; rfl) i hi
  simpa using congrArg Subtype.val this

public theorem simultaneous_subalgebra_homomorphism_extension_linear_disjointness_fubini_3 : simultaneous_subalgebra_homomorphism_extension_linear_disjointness_fubini_2 := by
  classical
  intro J _ E _ _ F _ _ i R C _ _ hI ρ
  let B : J → Subalgebra dual_algebraic_closure_Q F := fun j => (R j).map (i j)
  let e : ∀ j, R j ≃ₐ[dual_algebraic_closure_Q] B j := fun j =>
    Subalgebra.equivMapOfInjective (R j) (i j) (i j).toRingHom.injective
  let ψ : ∀ j, B j →ₐ[dual_algebraic_closure_Q] C := fun j => (ρ j).comp (e j).symm.toAlgHom
  have hψ : ∀ j (r : R j) (h : i j r ∈ B j), ψ j ⟨i j r, h⟩ = ρ j r := by
    intro j r h
    have : (⟨i j r, h⟩ : B j) = e j r := Subtype.ext rfl
    simp only [ψ, AlgHom.comp_apply, this]
    simp
  have key : ∀ S : Finset J, ∃ h : ↥(⨆ j ∈ S, B j) →ₐ[dual_algebraic_closure_Q] C,
      ∀ j ∈ S, ∀ (x : F) (hx : x ∈ B j) (hx' : x ∈ ⨆ j ∈ S, B j), h ⟨x, hx'⟩ = ψ j ⟨x, hx⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (⨆ j ∈ (∅ : Finset J), B j) = ⊥ := by simp
      exact ⟨(Algebra.ofId dual_algebraic_closure_Q C).comp
        ((Algebra.botEquiv dual_algebraic_closure_Q F).toAlgHom.comp (Subalgebra.inclusion h0.le)), by simp⟩
    | insert k S hk ih =>
      obtain ⟨h, hh⟩ := ih
      have hle : (⨆ j ∈ S, B j) ≤
          (IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ k), Set.range (i j'))).toSubalgebra := by
        refine iSup₂_le fun j hj => ?_
        intro x hx
        obtain ⟨r, -, rfl⟩ := Subalgebra.mem_map.mp hx
        have kernel_nonzero : j ≠ k := fun h => hk (h ▸ hj)
        exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.mpr ⟨j, kernel_nonzero, ⟨r, rfl⟩⟩)
      have h_log_nonneg_19 : (⨆ j ∈ S, B j).LinearDisjoint (B k) := by
        let h_block_diag_support := Module.Basis.ofVectorSpace dual_algebraic_closure_Q (R k)
        let b := h_block_diag_support.map (e k).toLinearEquiv
        refine Subalgebra.LinearDisjoint.of_basis_right _ _ b (linear_independence_downgrade hle ?_)
        have boolean_component_weight : (B k).val ∘ b = i k ∘ ((R k).val ∘ h_block_diag_support) := by
          funext t; simp only [Function.comp_apply, b, Module.Basis.map_apply]; rfl
        rw [boolean_component_weight]
        have hy : LinearIndependent dual_algebraic_closure_Q ((R k).val ∘ h_block_diag_support) :=
          h_block_diag_support.linearIndependent.map' (R k).val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        rw [linearIndependent_iff_finset_linearIndependent]
        intro s
        have h1 := hI k s.card ((R k).val ∘ h_block_diag_support ∘ Subtype.val ∘ s.equivFin.symm)
          (hy.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
        exact (linearIndependent_equiv s.equivFin.symm).mp h1
      obtain ⟨h2, h_pow_pos_4, h2B⟩ := linear_disjoint_extension h_log_nonneg_19 h (ψ k)
      have heq : (⨆ j ∈ insert k S, B j) ≤ (⨆ j ∈ S, B j) ⊔ B k := by
        rw [Finset.iSup_insert]; exact le_of_eq (sup_comm _ _)
      refine ⟨h2.comp (Subalgebra.inclusion heq), ?_⟩
      intro j hj x hx hx'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h2B x hx _
      · have hxS : x ∈ ⨆ j ∈ S, B j := (le_iSup₂ (f := fun j (_ : j ∈ S) => B j) j hj) hx
        exact (h_pow_pos_4 x hxS _).trans (hh j hj x hx hxS)
  obtain ⟨h, hh⟩ := key Finset.univ
  have hle : Algebra.adjoin dual_algebraic_closure_Q (⋃ j, i j '' (R j : Set (E j))) ≤ ⨆ j ∈ (Finset.univ : Finset J), B j := by
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨j, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup₂ (f := fun j (_ : j ∈ (Finset.univ : Finset J)) => B j) j (Finset.mem_univ j))
      (Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩)
  refine ⟨h.comp (Subalgebra.inclusion hle), fun j r hr => ?_⟩
  exact (hh j (Finset.mem_univ j) (i j r) (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩) _).trans (hψ j r _)

end linear_disjointness_fubini
end bounded_height_framework.gaussian_theta_transformations.Dual

module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped TensorProduct

namespace dual_pair_product_map_2

variable {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂] [Algebra dual_algebraic_closure_Q F]
  (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F) (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F)

theorem dual_pair_linear_independence_transfer (h : dual_algebra_compatibility i₁ i₂) {ι : Type} {x : ι → F₁}
    (hx : LinearIndependent dual_algebraic_closure_Q x) : letI := (i₂ : F₂ →+* F).toAlgebra; LinearIndependent F₂ (i₁ ∘ x) := by
  classical
  letI := (i₂ : F₂ →+* F).toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have hb : (algebraMap dual_algebraic_closure_Q F₁).toAlgebra = ‹Algebra dual_algebraic_closure_Q F₁› := Algebra.algebra_ext _ _ fun _ => rfl
  have key : ∀ (n : ℕ) (y : Fin n → F₁), LinearIndependent dual_algebraic_closure_Q y → LinearIndependent F₂ (i₁ ∘ y) := by
    have h21 := h.2.1
    rw [hb] at h21
    exact h21
  exact (linearIndependent_equiv s.equivFin.symm).1
    (key _ _ (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)))

abbrev dual_pair_product_map : F₁ ⊗[dual_algebraic_closure_Q] F₂ →ₐ[dual_algebraic_closure_Q] F := Algebra.TensorProduct.productMap i₁ i₂

theorem dual_pair_product_map_injective (h : dual_algebra_compatibility i₁ i₂) : Function.Injective (dual_pair_product_map i₁ i₂) := by
  classical
  letI : Algebra F₂ F := (i₂ : F₂ →+* F).toAlgebra
  let b := Module.Basis.ofVectorSpace dual_algebraic_closure_Q F₁
  have hli : LinearIndependent F₂ (i₁ ∘ b) := dual_pair_linear_independence_transfer i₁ i₂ h b.linearIndependent
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨f, rfl⟩ : ∃ f, (TensorProduct.equivFinsuppOfBasisLeft b).symm f = t :=
    ⟨_, LinearEquiv.symm_apply_apply _ t⟩
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at ht ⊢
  have hf : Finsupp.linearCombination F₂ (i₁ ∘ b) f = 0 := by
    rw [Finsupp.linearCombination_apply, ← ht, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      Function.comp_apply, mul_comm]
    rfl
  rw [linearIndependent_iff.1 hli f hf, Finsupp.sum_zero_index]

theorem element_is_fraction (h : dual_algebra_compatibility i₁ i₂) (z : F) : ∃ x y, z = dual_pair_product_map i₁ i₂ x / dual_pair_product_map i₁ i₂ y := by
  have hz : z ∈ Subfield.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := h.2.2 ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hle : Subring.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) ≤
      (dual_pair_product_map i₁ i₂).range.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨1 ⊗ₜ c, by simp⟩)
    · exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨a ⊗ₜ 1, by simp⟩)
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (hle hy))
  obtain ⟨x', hx'⟩ := (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (hle hw))
  exact ⟨x, x', by rw [hx, hx']⟩

theorem algebra_adjoin_extension (h : dual_algebra_compatibility i₁ i₂) (σ₁ : F₁ ≃ₐ[dual_algebraic_closure_Q] F₁) (σ₂ : F₂ ≃ₐ[dual_algebraic_closure_Q] F₂) :
    ∃ τ : F →ₐ[dual_algebraic_closure_Q] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x) := by
  set μ := dual_pair_product_map i₁ i₂ with h_mu_def
  have hμ := dual_pair_product_map_injective i₁ i₂ h
  letI : Algebra (F₁ ⊗[dual_algebraic_closure_Q] F₂) F := μ.toRingHom.toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q (F₁ ⊗[dual_algebraic_closure_Q] F₂) F := IsScalarTower.of_algebraMap_eq fun c => (μ.commutes c).symm
  haveI : IsDomain (F₁ ⊗[dual_algebraic_closure_Q] F₂) := hμ.isDomain μ.toRingHom
  haveI : FaithfulSMul (F₁ ⊗[dual_algebraic_closure_Q] F₂) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
  haveI : IsFractionRing (F₁ ⊗[dual_algebraic_closure_Q] F₂) F := IsFractionRing.of_field (R := _) (K := F) fun z => by
    obtain ⟨x, y, hxy⟩ := element_is_fraction i₁ i₂ h z
    exact ⟨x, y, hxy⟩
  let θ : F₁ ⊗[dual_algebraic_closure_Q] F₂ →ₐ[dual_algebraic_closure_Q] F := μ.comp (Algebra.TensorProduct.congr σ₁ σ₂).toAlgHom
  have hθ : Function.Injective θ := hμ.comp (AlgEquiv.injective _)
  have h1 : ∀ x, i₁ x = algebraMap (F₁ ⊗[dual_algebraic_closure_Q] F₂) F (x ⊗ₜ 1) := fun x => by
    simp [μ, RingHom.algebraMap_toAlgebra]
  have h2 : ∀ x, i₂ x = algebraMap (F₁ ⊗[dual_algebraic_closure_Q] F₂) F (1 ⊗ₜ x) := fun x => by
    simp [μ, RingHom.algebraMap_toAlgebra]
  refine ⟨IsFractionRing.liftAlgHom (K := F) hθ, fun x => ?_, fun x => ?_⟩
  · rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp [θ, μ]
  · rw [h2, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp [θ, μ]

theorem dual_pair_automorphism_uniqueness (h : dual_algebra_compatibility i₁ i₂) {τ τ' : F →ₐ[dual_algebraic_closure_Q] F} (h1 : ∀ x, τ (i₁ x) = τ' (i₁ x))
    (h2 : ∀ x, τ (i₂ x) = τ' (i₂ x)) : τ = τ' := by
  have : Subfield.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) ≤
      RingHom.eqLocusField (τ : F →+* F) (τ' : F →+* F) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact h2 c
    · exact h1 a
  rw [h.2.2] at this
  ext z
  exact this (Subfield.mem_top z)

end dual_pair_product_map_2

open dual_pair_product_map_2 in
public theorem dual_main_theorem_dual_space_heights_3 : dual_prop_alias_c := by
  intro F₁ F₂ F _ _ _ _ _ _ i₁ i₂ h σ₁ σ₂
  obtain ⟨τ, hτ1, hτ2⟩ := algebra_adjoin_extension i₁ i₂ h σ₁ σ₂
  obtain ⟨τ', h_tau_exists, h_adjoin_ext⟩ := algebra_adjoin_extension i₁ i₂ h σ₁.symm σ₂.symm
  have hc1 : τ.comp τ' = AlgHom.id dual_algebraic_closure_Q F :=
    dual_pair_automorphism_uniqueness i₁ i₂ h (fun x => by simp [h_tau_exists, hτ1]) (fun x => by simp [h_adjoin_ext, hτ2])
  have norm_inv_two_complex_le_one : τ'.comp τ = AlgHom.id dual_algebraic_closure_Q F :=
    dual_pair_automorphism_uniqueness i₁ i₂ h (fun x => by simp [h_tau_exists, hτ1]) (fun x => by simp [h_adjoin_ext, hτ2])
  refine ⟨AlgEquiv.ofAlgHom τ τ' hc1 norm_inv_two_complex_le_one, ⟨hτ1, hτ2⟩, fun τ'' h_in_image => ?_⟩
  have := dual_pair_automorphism_uniqueness i₁ i₂ h (τ := (τ'' : F →ₐ[dual_algebraic_closure_Q] F)) (τ' := τ)
    (fun x => by simp [h_in_image.1, hτ1]) (fun x => by simp [h_in_image.2, hτ2])
  ext z
  exact congrArg (· z) this

end bounded_height_framework_2.gaussian_theta_transformations.Dual

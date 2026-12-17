import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section h_section_4

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F dual_algebraic_closure_Q K]

lemma number_field_is_galois [NumberField F] : IsGalois F dual_algebraic_closure_Q := by
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F dual_algebraic_closure_Q := ⟨inferInstance, this⟩
  exact {}

def pushout_automorphism_lift [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ dual_algebraic_closure_Q K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ dual_algebraic_closure_Q K).restrictScalars F))

lemma pushout_lift_commutes_with_equiv [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q)
    (t : K₀ ⊗[F] dual_algebraic_closure_Q) :
    pushout_automorphism_lift (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ dual_algebraic_closure_Q K t) =
      Algebra.IsPushout.equiv F K₀ dual_algebraic_closure_Q K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [pushout_automorphism_lift]

lemma pushout_lift_on_product [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (a : K₀)
    (c : dual_algebraic_closure_Q) :
    pushout_automorphism_lift (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap dual_algebraic_closure_Q K c) =
      algebraMap K₀ K a * algebraMap dual_algebraic_closure_Q K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ dual_algebraic_closure_Q K a c, pushout_lift_commutes_with_equiv,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma pushout_lift_on [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) :
    pushout_automorphism_lift (K₀ := K₀) γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c) := by
  have h := pushout_lift_on_product (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma pushout_lift_fixes_K0 [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (a : K₀) :
    pushout_automorphism_lift (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := pushout_lift_on_product (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma pushout_lift_uniqueness [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap dual_algebraic_closure_Q K c) = g (algebraMap dual_algebraic_closure_Q K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := dual_algebraic_closure_Q)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def pushout_alg_equiv_to_ring_equiv_monoid_hom [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] : (dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) →* (K ≃+* K) where
  toFun γ := (pushout_automorphism_lift (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change pushout_automorphism_lift (K₀ := K₀) 1 x = x
    exact pushout_lift_uniqueness (K₀ := K₀) (pushout_automorphism_lift (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, pushout_lift_on]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, pushout_lift_fixes_K0]; rfl) x
  map_mul' γ δ := by
    ext x
    change pushout_automorphism_lift (K₀ := K₀) (γ * δ) x =
      pushout_automorphism_lift (K₀ := K₀) γ (pushout_automorphism_lift (K₀ := K₀) δ x)
    exact pushout_lift_uniqueness (K₀ := K₀) (pushout_automorphism_lift (K₀ := K₀) (γ * δ)).toAlgHom
      ((pushout_automorphism_lift (K₀ := K₀) γ).toAlgHom.comp (pushout_automorphism_lift (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, pushout_lift_on, pushout_lift_on, pushout_lift_on]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, pushout_lift_fixes_K0, pushout_lift_fixes_K0, pushout_lift_fixes_K0]) x

end h_section_4

theorem scheme_prop_j_theorem : scheme_prop_j := by
  intro scheme_data_property F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD
  have l_prime_exists : IsGalois F dual_algebraic_closure_Q := number_field_is_galois
  have halg : Algebra.IsAlgebraic F dual_algebraic_closure_Q := inferInstance
  have hpo : Algebra.IsPushout F K₀ dual_algebraic_closure_Q K := (scheme_data_property.pushout_preserves F K₀ dual_algebraic_closure_Q K h_le_hi halg hadj).1
  have hbc : IsBaseChange dual_algebraic_closure_Q (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨pushout_alg_equiv_to_ring_equiv_monoid_hom (K₀ := K₀), fun γ c => pushout_lift_on γ c,
    fun γ a => pushout_lift_fixes_K0 γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : pushout_automorphism_lift (K₀ := K₀) γ φ = φ :=
        hφ (pushout_alg_equiv_to_ring_equiv_monoid_hom (K₀ := K₀) γ) (fun a => pushout_lift_fixes_K0 γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination dual_algebraic_closure_Q B c := (B.linearCombination_repr φ).symm
      have h2 : pushout_automorphism_lift (K₀ := K₀) γ φ =
          Finsupp.linearCombination dual_algebraic_closure_Q B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap dual_algebraic_closure_Q K _)]
        exact pushout_lift_on_product γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have main_hypothesis_chain_two_unconditional : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ main_hypothesis_chain_two_unconditional f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end bounded_height_framework.scheme_height_bounds.Scheme

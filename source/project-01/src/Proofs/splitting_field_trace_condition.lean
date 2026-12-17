module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems

private theorem alg_hom_injective_via_comp {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra dual_algebraic_closure_Q F]
    [Algebra dual_algebraic_closure_Q Ω] {a : K →+* dual_algebraic_closure_Q} {ψ : L →+* F} (h : proper_flat_pullback_cover_structure a ψ) {b c : F →ₐ[dual_algebraic_closure_Q] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] prime_avoids_spec_image proper_integral_group_scheme.morphism_group_map in
theorem computable_pair_computable_function_closure_5_2 (k : verification_structure_A) {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]
    {ψ : A.function_field_adjoin →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ)
    (r : dual_nonzero_finite_weight φ x) (h : splitting_condition_valuation_independence_main_theorems A (algebraMap K dual_algebraic_closure_Q) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra dual_algebraic_closure_Q Φ) (i₁ i₂ μ : F →ₐ[dual_algebraic_closure_Q] Φ)
      (P Q : A.morphism_group ((algebraMap dual_algebraic_closure_Q Φ).comp (algebraMap K dual_algebraic_closure_Q))), dual_algebra_compatibility i₁ i₂ ∧
      prime_avoids_spec_image P ((i₁ : F →+* Φ).comp ψ) ∧ prime_avoids_spec_image Q ((i₂ : F →+* Φ).comp ψ) ∧
      prime_avoids_spec_image (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (wedge_product_def μ i₂ φ x = wedge_product_def i₁ i₂ φ x ∨ wedge_product_def μ i₂ φ x = -wedge_product_def i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, derivation_expansion⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap dual_algebraic_closure_Q Ω).comp (algebraMap K dual_algebraic_closure_Q) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap dual_algebraic_closure_Q Ω).comp (algebraMap K dual_algebraic_closure_Q)) =
        (algebraMap dual_algebraic_closure_Q Ω').comp (algebraMap K dual_algebraic_closure_Q) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt existence_special_eigenvector uniq using fun (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω) =>
    (k.embedding_structure_valuation_independence_properties K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
      (b : F →ₐ[dual_algebraic_closure_Q] Ω), A.morphism_group_map (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.embedding_structure_valuation_independence_properties K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (existence_special_eigenvector _ b))
  let G : additive_point_functor F := ⟨fun Ω _ _ => .of (A.morphism_group ((algebraMap dual_algebraic_closure_Q Ω).comp (algebraMap K dual_algebraic_closure_Q))),
    fun l => A.morphism_group_map _ (base l), fun b => pt _ b,
    fun b c e => alg_hom_injective_via_comp hψ (((k.embedding_structure_valuation_independence_properties K _ A _).2.1 _ _ (existence_special_eigenvector _ c)).2 _ (by have := existence_special_eigenvector _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c b_c_map => by
      obtain ⟨l, rfl, rfl⟩ := ((k.independence_axiom_property F F).2 Ω b c).2.2 Φ i₁ i₂ p b_c_map
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.dual_number_field_splitting_statement K (algebraMap K dual_algebraic_closure_Q)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.galois_point_extension F G s g φ x Φ i₁ i₂ φ' x' r p derivation_expansion).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization

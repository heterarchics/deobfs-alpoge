module
public import Proofs.transcendence_weight_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure geometrically_integral_proper_over_spec (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] geometrically_integral_proper_over_spec.grp geometrically_integral_proper_over_spec.proper geometrically_integral_proper_over_spec.integral

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F]

abbrev spec_over_point {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : geometrically_integral_proper_over_spec F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def morphism_group (A : geometrically_integral_proper_over_spec F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (spec_over_point i ⟶ A.toOver)

open MonObj in
instance (A : geometrically_integral_proper_over_spec F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.morphism_group i) :=
  inferInstanceAs (AddCommGroup (Additive (spec_over_point i ⟶ A.toOver)))

def morphism_group_map (A : geometrically_integral_proper_over_spec F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.morphism_group i →+ A.morphism_group i' where
  toFun P := Additive.ofMul ((Over.homMk (U := spec_over_point i') (V := spec_over_point i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : geometrically_integral_proper_over_spec F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : geometrically_integral_proper_over_spec F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev function_field_adjoin (A : geometrically_integral_proper_over_spec F) : Type := A.toOver.left.functionField

instance (A : geometrically_integral_proper_over_spec F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : geometrically_integral_proper_over_spec F) : Algebra F A.function_field_adjoin :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def evaluate_section {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure holomorphic_frame_condition {A : geometrically_integral_proper_over_spec F} {σ : F →+* ℂ} {I : Type} [Fintype I]
    {U : A.toOver.left.Opens} (t : I → Γ(A.toOver.left, U)) (u : (I → ℂ) →+ A.morphism_group σ) : Prop where
  surjective : Function.Surjective u
  complex_analytic_subalgebra_discriminant_fiber_algebra : ∀ (V : A.toOver.left.Opens) (s : Γ(A.toOver.left, V)),
    IsOpen {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => evaluate_section (Additive.toMul (u z)).left V s)
      {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V}
  zero_mem : ⊤ ≤ (Additive.toMul (u 0)).left ⁻¹ᵁ U
  hasFDerivAt : HasFDerivAt (fun z i => evaluate_section (Additive.toMul (u z)).left U (t i))
    (ContinuousLinearMap.id ℂ (I → ℂ)) 0

def has_periodicity_condition (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) :
    Prop :=
  ∃ (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
    (u : (Fin A.dim → ℂ) →+ A.morphism_group σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ),
    holomorphic_frame_condition t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def is_abelian_variety (A : geometrically_integral_proper_over_spec F) : Prop :=
  ∃ (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω ∧ A.has_periodicity_condition σ Ω

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev morphism_group_algebraic_closure (A : geometrically_integral_proper_over_spec K) : Type := A.morphism_group (algebraMap K (AlgebraicClosure ℚ))

def galois_action_morphism_group (A : geometrically_integral_proper_over_spec K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.morphism_group_algebraic_closure →+ A.morphism_group_algebraic_closure :=
  A.morphism_group_map (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def valuation_fixed_by_galois_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def galois_triviality_on_torsion (A : geometrically_integral_proper_over_spec K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), valuation_fixed_by_galois_valuation_height_bounds_5 w γ →
    ∀ (n : ℕ) (P : A.morphism_group_algebraic_closure), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galois_action_morphism_group γ hγ P = P

def galois_triviality_extends_to_L (A : geometrically_integral_proper_over_spec K) (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (j : L →ₐ[K] AlgebraicClosure ℚ) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    (∀ x : L, γ (j x) = j x) → ∀ P : A.morphism_group_algebraic_closure, n • P = 0 → A.galois_action_morphism_group γ hγ P = P

end NumberField

end geometrically_integral_proper_over_spec

def commuting_square_compatible {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] (a : K →+* L) (b : K →+* E)
    (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end bounded_height_framework.gaussian_theta_transformations

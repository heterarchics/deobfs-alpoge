module
public import Proofs.germ_linear_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F]

@[instance_reducible] def scheme_global_sections_algebra (A : geometrically_integral_proper_over_spec F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end geometrically_integral_proper_over_spec

def tensor_product_is_domain_gaussian_theta_transformations : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.scheme_global_sections_algebra W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def transcendence_degree_bound_gaussian_theta_transformations_3 : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F), Algebra.trdeg F A.functionField_abelian_scheme_morphisms ≤ A.dim

def base_changed_transcendence_degree_bound : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.scheme_global_sections_algebra W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def local_analytic_trivialization : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def domain_and_degree_implication : Prop :=
  tensor_product_is_domain_gaussian_theta_transformations → transcendence_degree_bound_gaussian_theta_transformations_3 → base_changed_transcendence_degree_bound

def degree_trivialization_implication : Prop :=
  tensor_product_is_domain_gaussian_theta_transformations → base_changed_transcendence_degree_bound → local_analytic_trivialization → linear_independence_via_germ_evaluation

end bounded_height_framework.gaussian_theta_transformations

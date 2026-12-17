import Proofs.etale_section_differentiability
import Proofs.computable_function_closure

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}

def compatible_morphism_def {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} (φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B) :
    Prop :=
  ∃ f : pullback A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap F alg_closure_Q) ∧
    ∀ (P : height_one_spectrum_adic A) (s : Spec (.of alg_closure_Q) ⟶ pullback A.X.hom
      (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q))),
      s ≫ pullback.fst _ _ = P.to_left_component → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).to_left_component = s ≫ f

structure scalar_compatible_morphism {A B : proper_integral_group_object_etale_derivations_galois_spectrum K} (φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B) : Prop where
  alg : compatible_morphism_def φ
  smul : ∀ (g : field_fixing_subgroup K) P, φ (g • P) = g • φ P

attribute [instance] height_one_prime_structure.prime

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}

def analytic_continuation_property_etale_derivations_galois_spectrum_3 : Prop :=
  ∀ (K : intermediate_field_Q_galois_automorphisms_alg_closure) (X : proper_integral_group_object_etale_derivations_galois_spectrum K) (U : X.X.left.Opens) (t : Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → ℂ) →+ additive_monoid_hom_to_obj X σ), uniformizable_at_zero t u →
    ∃ v : (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum X) → ℂ) →+ additive_monoid_hom_to_obj X τ, uniformizable_at_zero t v

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem morphism_characterization_via_pullback {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}
    {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} : compatible_morphism_def φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (spec_map_of_ring_hom_etale_derivations_galois_spectrum (algebraMap K alg_closure_Q)) ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum
      (algebraMap F alg_closure_Q))
      ⟶ B.X, ∀ (P : height_one_spectrum_adic A) (s : over_category_object_from_ring_hom (algebraMap F alg_closure_Q) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.to_left_component → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).to_monoid_hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem identity_satisfies_property_etale_derivations_galois_spectrum (A : proper_integral_group_object_etale_derivations_galois_spectrum K) : compatible_morphism_def (AddMonoidHom.id (height_one_spectrum_adic A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem compatible_morphism_def.comp {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {C : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {ψ : height_one_spectrum_adic B →+ height_one_spectrum_adic C}
    {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (hψ : compatible_morphism_def ψ) (hφ : compatible_morphism_def φ) :
      compatible_morphism_def (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem compatible_morphism_def.add {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}
    {φ ψ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (hφ : compatible_morphism_def φ)
    (hψ : compatible_morphism_def ψ) : compatible_morphism_def (φ + ψ) := by
  rw [morphism_characterization_via_pullback] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem compatible_morphism_def.tag_negate {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F}
    {φ : height_one_spectrum_adic A →+ height_one_spectrum_adic B} (hφ : compatible_morphism_def φ) :
    compatible_morphism_def (-φ) := by
  rw [morphism_characterization_via_pullback] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

end

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem tensor_product_ring_hom_property [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, formal_derivative_condition o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    formal_derivative_condition (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := formal_derivative_condition.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (formal_derivative_condition.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

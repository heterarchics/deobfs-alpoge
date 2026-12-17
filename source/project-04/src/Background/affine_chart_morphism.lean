import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.affine_space_coordinates
import Background.affine_space_sum_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def affine_scheme_to_spec_morphism (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') : Spec B' ⟶ A :=
  Spec.map σ ≫ A.isoSpec.inv

@[simp]
theorem affine_spec_morphism_app_top (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    {B' : CommRingCat.{u}} (σ : Γ(A, ⊤) ⟶ B') (s : Γ(A, ⊤)) :
    (affine_scheme_to_spec_morphism A σ).appTop s = (Scheme.ΓSpecIso B').inv (σ s) := by
  have hcomp : affine_scheme_to_spec_morphism A σ ≫ A.isoSpec.hom = Spec.map σ := by
    simp [affine_scheme_to_spec_morphism]
  have h : (Scheme.ΓSpecIso Γ(A, ⊤)).hom ≫ (affine_scheme_to_spec_morphism A σ).appTop
      = (Spec.map σ).appTop := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, hcomp]
  have h3 : (affine_scheme_to_spec_morphism A σ).appTop = σ ≫ (Scheme.ΓSpecIso B').inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(A, ⊤)).hom, Scheme.ΓSpecIso_inv_naturality,
      Iso.hom_inv_id_assoc]
    exact h
  rw [h3, CommRingCat.comp_apply]

def affine_space_homomorphism_construction (k : Type u) [Field k] (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    Spec B' ⟶ affine_space k (ULift.{u} (Fin M ⊕ Fin n)) :=
  AffineSpace.homOfVector (affine_scheme_to_spec_morphism A σ ≫ analytic_apply_shift)
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (affine_scheme_to_spec_morphism A σ ≫ e).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun j : Fin n => (Scheme.ΓSpecIso B').inv (b j))
        i.down)

@[simp]
theorem affine_chart_compatibility (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b ≫ affine_space_projection k (ULift.{u} (Fin M ⊕ Fin n)) =
      affine_scheme_to_spec_morphism A σ ≫ analytic_apply_shift := by
  simp [affine_space_homomorphism_construction]

@[simp]
theorem affine_chart_coord_inl (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (a : Fin M) :
    (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (affine_scheme_to_spec_morphism A σ ≫ e).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)) := by
  simp [affine_space_homomorphism_construction]

@[simp]
theorem affine_chart_coord_inr (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (j : Fin n) :
    (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso B').inv (b j) := by
  simp [affine_space_homomorphism_construction]

theorem affine_chart_factorization (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift) :
    affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b ≫ affine_space_reindex_inl k M n = affine_scheme_to_spec_morphism A σ ≫ e := by
  refine AffineSpace.hom_ext ?_ ?_
  · simp [he]
  · rintro ⟨a⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_inl_coord,
      affine_chart_coord_inl]

theorem affine_chart_surjective_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    Function.Surjective ⇑((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop) := by
  have hsurj : Function.Surjective ⇑(e.appTop) :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine e).2
  have h_vf_bound : affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b ≫ affine_space_reindex_inl k M n
      = affine_scheme_to_spec_morphism A σ ≫ e := affine_chart_factorization k A analytic_apply_shift M e σ n b he
  have cone_witt_cond : ∀ s : Γ(A, ⊤), ∃ P, (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop P
      = (Scheme.ΓSpecIso B').inv (σ s) := by
    intro s
    obtain ⟨P, hPs⟩ := hsurj s
    refine ⟨(affine_space_reindex_inl k M n).appTop P, ?_⟩
    have h2 := congrArg
      (fun g : Spec B' ⟶ affine_space k (ULift.{u} (Fin M)) => g.appTop P) h_vf_bound
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
    rw [h2, hPs, affine_spec_morphism_app_top]
  have key : ∀ p : MvPolynomial (Fin n) Γ(A, ⊤), ∃ P,
      (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop P
        = (Scheme.ΓSpecIso B').inv (MvPolynomial.eval₂ σ.hom b p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
        obtain ⟨P, hP⟩ := cone_witt_cond s
        refine ⟨P, ?_⟩
        rw [MvPolynomial.eval₂_C]
        exact hP
    | add p q hp hq =>
        obtain ⟨P, hP⟩ := hp
        obtain ⟨Q, hQ⟩ := hq
        refine ⟨P + Q, ?_⟩
        rw [map_add, MvPolynomial.eval₂_add, map_add, hP, hQ]
    | mul_X p j hp =>
        obtain ⟨P, hP⟩ := hp
        refine ⟨P * AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)), ?_⟩
        rw [map_mul, hP, affine_chart_coord_inr, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, map_mul]
  intro y
  obtain ⟨p, hp⟩ := hgen ((Scheme.ΓSpecIso B').hom y)
  obtain ⟨P, hP⟩ := key p
  refine ⟨P, ?_⟩
  rw [hP, hp]
  simp

theorem affine_chart_is_closed_immersion (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    AlgebraicGeometry.IsClosedImmersion (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b) :=
  AlgebraicGeometry.IsClosedImmersion.of_surjective_of_isAffine _
    (affine_chart_surjective_ideal_sheaf_smooth_resolution k A analytic_apply_shift M e σ n b he hgen)

end ideal_sheaf_smooth_resolution

end

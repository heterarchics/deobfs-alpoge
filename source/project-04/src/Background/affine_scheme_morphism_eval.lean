import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.affine_space_coordinates
import Background.affine_chart_morphism
import Background.affine_space_sum_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def affine_coord_eval_hom (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((affine_space_reindex_inl k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem affine_coord_eval_hom_on_constant (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    affine_coord_eval_hom k M n (MvPolynomial.C t) = (affine_space_reindex_inl k M n).appTop t := by
  simp [affine_coord_eval_hom]

@[simp]
theorem affine_coord_eval_hom_on_variable (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    affine_coord_eval_hom k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [affine_coord_eval_hom]

private theorem scheme_appTop_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem appTop_identity (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem affine_chart_eval_compat (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop (affine_coord_eval_hom k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop ((affine_space_reindex_inl k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← scheme_appTop_comp, affine_chart_factorization k A analytic_apply_shift M e σ n b he,
          scheme_appTop_comp, affine_spec_morphism_app_top]
      rw [affine_coord_eval_hom_on_constant, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, affine_coord_eval_hom_on_variable, hp,
        affine_chart_coord_inr, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem closed_immersion_appTop_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem scheme_morphism_appTop_ext {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem spec_map_appTop_gamma_spec {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def affine_n_space_over_affine_m (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))

private def constant_embedding_poly_ring (k : Type u) [Field k] (M n : ℕ) :
    Γ(affine_space k (ULift.{u} (Fin M)), ⊤) ⟶ affine_n_space_over_affine_m k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))

private theorem constant_embedding_eq_C (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    constant_embedding_poly_ring k M n t = MvPolynomial.C t := rfl

private def variable_generators (k : Type u) [Field k] (M n : ℕ) : Fin n → affine_n_space_over_affine_m k M n :=
  fun i => MvPolynomial.X i

private def affine_mn_to_affine_m_plus_n (k : Type u) [Field k] (M n : ℕ) :
    Spec (affine_n_space_over_affine_m k M n) ⟶ affine_space k (ULift.{u} (Fin M ⊕ Fin n)) :=
  affine_space_homomorphism_construction k (affine_space k (ULift.{u} (Fin M)))
    (affine_space_projection k (ULift.{u} (Fin M))) M (𝟙 _) (constant_embedding_poly_ring k M n) n (variable_generators k M n)

private def affine_m_plus_n_to_spec_poly (k : Type u) [Field k] (M n : ℕ) :
    affine_space k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (affine_n_space_over_affine_m k M n) :=
  (affine_space k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (affine_coord_eval_hom k M n))

private theorem mn_composition_factorization (k : Type u) [Field k] (M n : ℕ) :
    affine_mn_to_affine_m_plus_n k M n ≫ affine_space_projection k (ULift.{u} (Fin M ⊕ Fin n)) =
      affine_scheme_to_spec_morphism (affine_space k (ULift.{u} (Fin M))) (constant_embedding_poly_ring k M n) ≫
        affine_space_projection k (ULift.{u} (Fin M)) :=
  affine_chart_compatibility k (affine_space k (ULift.{u} (Fin M)))
    (affine_space_projection k (ULift.{u} (Fin M))) M (𝟙 _) (constant_embedding_poly_ring k M n) n (variable_generators k M n)

private theorem coord_inl_via_gamma_spec (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (affine_mn_to_affine_m_plus_n k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := affine_chart_coord_inl k (affine_space k (ULift.{u} (Fin M)))
    (affine_space_projection k (ULift.{u} (Fin M))) M (𝟙 _) (constant_embedding_poly_ring k M n) n (variable_generators k M n) a
  rw [Category.comp_id, affine_spec_morphism_app_top] at h
  exact h

private theorem coord_inr_via_gamma_spec (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (affine_mn_to_affine_m_plus_n k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv (MvPolynomial.X j) :=
  affine_chart_coord_inr k (affine_space k (ULift.{u} (Fin M)))
    (affine_space_projection k (ULift.{u} (Fin M))) M (𝟙 _) (constant_embedding_poly_ring k M n) n (variable_generators k M n) j

private theorem inverse_morphism_app_top (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (affine_m_plus_n_to_spec_poly k M n).appTop ((Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv r) =
      affine_coord_eval_hom k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (affine_coord_eval_hom k M n))).appTop
        ((Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (affine_coord_eval_hom k M n r) :=
    spec_map_appTop_gamma_spec (CommRingCat.ofHom (affine_coord_eval_hom k M n)) r
  have h2 : (affine_m_plus_n_to_spec_poly k M n).appTop ((Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv r) =
      ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (affine_coord_eval_hom k M n))).appTop
          ((Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem ring_hom_surjective (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(affine_coord_eval_hom k M n) := by
  have hcomp : affine_m_plus_n_to_spec_poly k M n ≫ affine_mn_to_affine_m_plus_n k M n =
      𝟙 (affine_space k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply scheme_morphism_appTop_ext
      intro t
      rw [Category.assoc, Category.id_comp, mn_composition_factorization, scheme_appTop_comp,
        scheme_appTop_comp, affine_spec_morphism_app_top, constant_embedding_eq_C, inverse_morphism_app_top,
        affine_coord_eval_hom_on_constant, ← scheme_appTop_comp, reindex_inl_comp_forget]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [scheme_appTop_comp, coord_inl_via_gamma_spec, inverse_morphism_app_top, affine_coord_eval_hom_on_constant,
          reindex_inl_coord, appTop_identity]
      · rw [scheme_appTop_comp, coord_inr_via_gamma_spec, inverse_morphism_app_top, affine_coord_eval_hom_on_variable,
          appTop_identity]
  intro x
  refine ⟨(Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).hom ((affine_mn_to_affine_m_plus_n k M n).appTop x), ?_⟩
  have hx : (affine_m_plus_n_to_spec_poly k M n).appTop ((affine_mn_to_affine_m_plus_n k M n).appTop x) = x := by
    rw [← scheme_appTop_comp, hcomp, appTop_identity]
  rw [← inverse_morphism_app_top k M n
    ((Scheme.ΓSpecIso (affine_n_space_over_affine_m k M n)).hom ((affine_mn_to_affine_m_plus_n k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem lift_relations_through_closed_immersion (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (closed_immersion_appTop_surjective e) (rel j)
  exact ⟨P, hP⟩

theorem kernel_decomposition_closed_immersion (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom =
      Ideal.map ((affine_space_reindex_inl k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => affine_coord_eval_hom k M n (lift j)) := by
  have h_surj_3 : Function.Surjective ⇑((e.appTop).hom) :=
    closed_immersion_appTop_surjective e
  have height_invariance_under_field_embedding : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ h_surj_3
  have eval_surjective_x : Function.Surjective ⇑(affine_coord_eval_hom k M n) := ring_hom_surjective k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤),
      ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom (affine_coord_eval_hom k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => affine_chart_eval_compat k A analytic_apply_shift M e σ n b he p
  have mixed_sub : RingHom.ker (((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom.comp
        (affine_coord_eval_hom k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have transcendence_degree_bound_disjunction : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ height_invariance_under_field_embedding _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have h_comap_ideal_3 : Ideal.comap (affine_coord_eval_hom k M n)
        (RingHom.ker ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom) =
      RingHom.ker (((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom.comp (affine_coord_eval_hom k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (affine_coord_eval_hom k M n).comp
      (MvPolynomial.C :
        Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
      = ((affine_space_reindex_inl k M n).appTop).hom := by
    ext t
    exact affine_coord_eval_hom_on_constant k M n t
  have main := Ideal.map_comap_of_surjective (affine_coord_eval_hom k M n) eval_surjective_x
    (RingHom.ker ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop).hom)
  rw [h_comap_ideal_3, mixed_sub, transcendence_degree_bound_disjunction, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(affine_coord_eval_hom k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => affine_coord_eval_hom k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem basic_open_maps_to_top (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop f)) :
    (Opens.map (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).base).obj
        ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).base).obj
        ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end ideal_sheaf_smooth_resolution

end

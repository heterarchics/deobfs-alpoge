module
public import Proofs.neron_model_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
open CategoryTheory AlgebraicGeometry

private lemma germ_spec_iso_compat {X : Scheme} (x : X) (V : X.Opens) (hx : x ∈ V) (e)
    (t : Γ(X, V)) :
    (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom ((X.fromSpecStalk x).appLE V ⊤ e t) =
      X.presheaf.germ V x hx t := by
  have H : (X.fromSpecStalk x).appLE V ⊤ e ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ V x hx := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc,
      show (homOfLE le_top).op ≫ (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) from rfl]
    simp
  exact congr($H t)

private lemma germ_spec_iso_naturality {X : Scheme} {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    (h : Spec (.of A) ⟶ X) (U : X.Opens) (e e') (t : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom ι) ≫ h).appLE U ⊤ e t) =
      ι ((Scheme.ΓSpecIso (.of A)).hom (h.appLE U ⊤ e' t)) := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ι)) h U ⊤ ⊤ e' le_rfl]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι)
  exact congr($this (h.appLE U ⊤ e' t))

public theorem local_ring_factorization_through_neron_model_holds : local_ring_factorization_through_neron_model := by
  intro L R _ _ _ A 𝒩 O _ _ ι h hh
  refine ⟨h (IsLocalRing.closedPoint O), ?_⟩
  rintro _ ⟨U, h_mem_u, kernel_nonzero, s, rfl⟩
  have hU : ⊤ ≤ h ⁻¹ᵁ U := (IsLocalRing.closed_point_mem_iff.mp h_mem_u).ge
  refine ⟨(Scheme.ΓSpecIso (.of O)).hom (h.appLE U ⊤ hU s), ?_⟩
  have key : ∀ (f : Spec (.of A.functionField_abelian_scheme_morphisms) ⟶ 𝒩.left) (e : ⊤ ≤ f ⁻¹ᵁ U),
      f = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.build_monic_poly →
      (Scheme.ΓSpecIso (.of A.functionField_abelian_scheme_morphisms)).hom (f.appLE U ⊤ e s) =
        A.toOver.left.germToFunctionField (𝒩.build_monic_poly ⁻¹ᵁ U) (𝒩.build_monic_poly.app U s) := by
    rintro f e rfl
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    exact germ_spec_iso_compat _ _ _ _ _
  rw [← germ_spec_iso_naturality ι h U (fun _ _ => hU trivial) hU s]
  exact key _ _ hh

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization

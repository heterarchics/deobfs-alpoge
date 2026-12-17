import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.mv_poly_reindex_equiv
import Background.affine_space_extension
import Background.spec_smooth_immersion
import Background.jacobian_submersive_presentation
import Background.affine_spec_poly_iso
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def section_to_polynomial (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem section_to_polynomial_roundtrip (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n)) (section_to_polynomial k M n q F j) = F j :=
  (poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def index_map_inl_inr (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem index_map_injective_ideal_sheaf_smooth_resolution (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (index_map_inl_inr.{u} M n q s) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) x
      = Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) y :=
    congrArg ULift.down h
  have hxy : x = y := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := by simpa using h'
        exact congrArg Sum.inl hab
      | inr j => simp at h'
    | inr i =>
      cases y with
      | inl b => simp at h'
      | inr j =>
        simp only [Sum.elim_inr, Sum.inr.injEq] at h'
        exact congrArg Sum.inr (hs h')
  exact congrArg ULift.up hxy

def jacobian_matrix_of_relations (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (section_to_polynomial k M n q F j)

theorem jacobian_matrix_entry_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    jacobian_matrix_of_relations k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (section_to_polynomial k M n q F j) := rfl

def extended_coordinate_map_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => section_to_polynomial k M n q F j) i.down

theorem extended_map_left_is_variable (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem extended_map_right_is_polynomial (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F (ULift.up (Sum.inr j)) = section_to_polynomial k M n q F j := rfl

private theorem jacobian_det_equals_substituted_jacobian (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (pderiv_matrix (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)).det =
      (jacobian_matrix_of_relations k M n q F s).det := by
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have nonzero_on_ball : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (pderiv_matrix (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (section_to_polynomial k M n q F j))
          0 (jacobian_matrix_of_relations k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, pderiv_matrix_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) =
            (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) a b
        by_cases h : a = b
        · subst h
          rw [MvPolynomial.pderiv_X_self, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne h]
          exact nonzero_on_ball _ _ fun hc => h (Sum.inl_injective (homogeneous_poly_norm_bound_variety_ideal_tools _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine nonzero_on_ball _ _ ?_
        intro hc
        have hc' := homogeneous_poly_norm_bound_variety_ideal_tools _ _ hc
        simp at hc'
      | inr j => rfl
  have det_bound_divisibility := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (pderiv_matrix (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at det_bound_divisibility
  exact det_bound_divisibility.symm

theorem det_section_eq_det_algebra_map (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s) =
      mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (jacobian_matrix_of_relations k M n q F s).det := by
  have h := jacobian_det_equals_substituted_jacobian k M n q F s
  show mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)
      (pderiv_matrix (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)).det =
    mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (jacobian_matrix_of_relations k M n q F s).det
  rw [h]

def det_section_element (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n)) (jacobian_matrix_of_relations k M n q F s).det

theorem det_section_element_eq_iso_symm (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    det_section_element k M n q F s =
      poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm
          (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))) := by
  have h := det_section_eq_det_algebra_map k M n q F s
  unfold det_section_element
  rw [h, AlgEquiv.symm_apply_apply]

def spec_map_det_localization (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (localization_away_jacobian_ideal_sheaf_smooth_resolution (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))) ⟶
      Spec (CommRingCat.of (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))
      (localization_away_jacobian_ideal_sheaf_smooth_resolution (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))))

theorem spec_map_det_is_open_immersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (spec_map_det_localization k M n q F s) := by
  unfold spec_map_det_localization
  infer_instance

instance spec_map_det_is_open_immersion_inst (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (spec_map_det_localization k M n q F s) :=
  spec_map_det_is_open_immersion k M n q F s

def basic_open_to_spec_map (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))) :=
  ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (det_section_element k M n q F s)).ι ≫
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom))

private def spec_ring_equiv_iso {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem spec_map_ring_equiv_is_iso {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(spec_ring_equiv_iso e).inv, ?_, ?_⟩
  · exact (spec_ring_equiv_iso e).hom_inv_id
  · exact (spec_ring_equiv_iso e).inv_hom_id

theorem basic_open_to_spec_is_open_immersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (basic_open_to_spec_map k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom))) :=
    spec_map_ring_equiv_is_iso ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv)
  unfold basic_open_to_spec_map
  infer_instance

instance basic_open_to_spec_is_open_immersion_inst (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (basic_open_to_spec_map k M n q F s) :=
  basic_open_to_spec_is_open_immersion k M n q F s

private theorem scheme_comp_base_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem scheme_comp_base_range {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (scheme_comp_base_apply f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, scheme_comp_base_apply f g x⟩

private theorem scheme_comp_base_image {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (scheme_comp_base_apply f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, scheme_comp_base_apply f g x⟩

private theorem scheme_iso_preimage_open_image {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ⇑e.hom.base '' ((e.hom ⁻¹ᵁ U : X.Opens) : Set ↥X) = (U : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⇑e.inv.base y, ?_, Scheme.inv_hom_apply e y⟩
    show ⇑e.hom.base (⇑e.inv.base y) ∈ (U : Set ↥Y)
    rw [Scheme.inv_hom_apply e y]
    exact hy

private theorem scheme_iso_open_image_eq_inv_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem spec_map_basic_open_preimage {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  have h2 : (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))
      = (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)) := by
    have h2' : (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
        = (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)) :=
      basicOpen_eq_of_affine _
    exact h2'.symm
  have h3 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        ((Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)))
      = (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))) :=
    Scheme.preimage_basicOpen (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) _
  have h4 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((e.symm.toRingHom) (e a)) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom))) (e a)).symm
  have h5 : (e.symm.toRingHom) (e a) = a := by simp
  have reduction_coordinate_height_dichotomy : (Spec (CommRingCat.of A)).basicOpen
                                             ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have base_result_concludes_main_package : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact reduction_coordinate_height_dichotomy
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    scheme_iso_open_image_eq_inv_preimage (spec_ring_equiv_iso e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) base_result_concludes_main_package)

theorem base_range_eq_for_two_maps (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(spec_map_det_localization k M n q F s).base =
      Set.range ⇑(basic_open_to_spec_map k M n q F s).base := by
  have hL : Set.range ⇑(spec_map_det_localization k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)) :
        Set (PrimeSpectrum (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))) :=
    range_base_eq_basic_open (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)
  have hR1 : Set.range ⇑(basic_open_to_spec_map k M n q F s).base
      = ⇑((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s)).ι).base :=
    scheme_comp_base_range
      (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s)).ι)
      ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s)).ι).base
      = (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s) :
          (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have basic_open_set_2 : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s)
      = (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (jacobian_matrix_of_relations k M n q F s).det) :=
    basic_open_poly_eq_prime_spectrum k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (jacobian_matrix_of_relations k M n q F s).det
  have h_mapped_sub : ⇑(affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s) :
          (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (jacobian_matrix_of_relations k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [basic_open_set_2]
    exact scheme_iso_preimage_open_image (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (jacobian_matrix_of_relations k M n q F s).det)
  have det_bound_divisibility : (jacobian_matrix_of_relations k M n q F s).det
      = ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv)
          (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)) := by
    rw [det_section_eq_det_algebra_map]
    simp
  have h_spec_map_2 : ⇑(Spec.map (CommRingCat.ofHom
        ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (jacobian_matrix_of_relations k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)) :
          Set (PrimeSpectrum (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))) := by
    rw [det_bound_divisibility]
    exact spec_map_basic_open_preimage ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv)
      (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))
  have base_range_prop : Set.range ⇑(basic_open_to_spec_map k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (jacobian_determinant_element (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)) :
          Set (PrimeSpectrum (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))) := by
    rw [hR1, hD, scheme_comp_base_image, h_mapped_sub]
    exact h_spec_map_2
  exact hL.trans base_range_prop.symm

def spec_iso_of_basic_open (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (localization_away_jacobian_ideal_sheaf_smooth_resolution (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))) ≅
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (spec_map_det_localization k M n q F s) (basic_open_to_spec_map k M n q F s)
    (base_range_eq_for_two_maps k M n q F s)

theorem spec_iso_inv_composes_to_map (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (spec_iso_of_basic_open k M n q F s).inv ≫ spec_map_det_localization k M n q F s =
      basic_open_to_spec_map k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (spec_map_det_localization k M n q F s)
    (basic_open_to_spec_map k M n q F s) (base_range_eq_for_two_maps k M n q F s)

def spec_map_to_polynomial_ring (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (localization_away_jacobian_ideal_sheaf_smooth_resolution (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (localization_away_jacobian_ideal_sheaf_smooth_resolution (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s))))

private theorem ring_hom_sends_X_to_generator (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))) (MvPolynomial.X i)
      = extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F i := by
  simp [mvpoly_reindex_algebra_map_eq]

private theorem ring_hom_sends_C_to_C (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [mvpoly_reindex_algebra_map_eq, MvPolynomial.algebraMap_eq]

private theorem scheme_appTop_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem basic_open_morphism_factorization (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    coordinate_homomorphism k M n q F
        ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (det_section_element k M n q F s)) =
      (spec_iso_of_basic_open k M n q F s).inv ≫ spec_map_to_polynomial_ring k M n q F s ≫
        (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have alg_elem_in_bot_over_alg_closed : basic_open_to_spec_map k M n q F s =
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (det_section_element k M n q F s)).ι ≫
        (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : spec_map_to_polynomial_ring k M n q F s =
      spec_map_det_localization k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))) :=
    spec_map_factorization (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)
  have hasFDeriv_re_of_hasDerivAt : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))) ⟶ Z),
      (spec_iso_of_basic_open k M n q F s).inv ≫ spec_map_det_localization k M n q F s ≫ g
        = basic_open_to_spec_map k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, spec_iso_inv_composes_to_map]
  have key : (spec_iso_of_basic_open k M n q F s).inv ≫ spec_map_to_polynomial_ring k M n q F s ≫
        (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s)).ι ≫
          (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))))) ≫
              (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, hasFDeriv_re_of_hasDerivAt, alg_elem_in_bot_over_alg_closed, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s)).ι ≫
          (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))))) ≫
              (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s)).ι ≫
          affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ring_hom_sends_C_to_C k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (coordinate_homomorphism k M n q F
          ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (det_section_element k M n q F s)).ι ≫
          (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F))))) ≫
              (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (poly_ring_equiv_symm_apply k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (coord_to_poly_X k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F i) := by
      rw [← ring_hom_sends_X_to_generator k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((mvpoly_reindex_alg_equiv (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (mvpoly_reindex_type (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F)))))))
        (MvPolynomial.X i)).symm
    have phi_preserves_sum_condition : (Scheme.Hom.appTop (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F i))
        = poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n)) (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F i) :=
      (poly_ring_equiv_apply k (ULift.{u, 0} (Fin M ⊕ Fin n)) (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F i)).symm
    rw [scheme_appTop_comp, scheme_appTop_comp, scheme_appTop_comp, e1, e2, phi_preserves_sum_condition]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [extended_map_left_is_variable, poly_to_coord_X]
      exact affine_space_extension_preserves_left_coordinates k M n q F _ a
    | inr j =>
      rw [extended_map_right_is_polynomial, section_to_polynomial_roundtrip]
      exact affine_space_extension_new_coordinates k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (affine_space_extension_compatibility k M n q F _).trans hA.symm
  · exact hB

theorem smooth_on_basic_open (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (coordinate_homomorphism k M n q F
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (det_section_element k M n q F s))) := by
  have eval_homogeneous_scaling_integral_nullstellensatz : Smooth (spec_map_to_polynomial_ring k M n q F s) :=
    spec_map_smooth (extended_coordinate_map_ideal_sheaf_smooth_resolution k M n q F) (index_map_inl_inr.{u} M n q s)
      (index_map_injective_ideal_sheaf_smooth_resolution M n q s hs)
  rw [basic_open_morphism_factorization k M n q F s]
  infer_instance

end ideal_sheaf_smooth_resolution

end

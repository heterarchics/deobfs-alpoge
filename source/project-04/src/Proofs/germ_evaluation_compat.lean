import Proofs.ideal_sheaf_comap_2
import Proofs.spec_generic_point

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem spec_map_subalgebra_is_specialization (A : Subalgebra k K) :
    specializes_from_closed_point (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem germ_evaluates_to_algebra_element (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    stalk_to_field_map (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (spec_map_subalgebra_is_specialization A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_subalgebra_is_specialization A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (closed_point_of_field K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (spec_map_subalgebra_is_specialization A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (closed_point_of_field K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := closed_point_of_field K)) (A.val a)
  simp only [stalk_to_field_map, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem germ_evaluation_independent_of_point {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : specializes_from_closed_point η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    stalk_to_field_map η hη x (X.presheaf.germ U x hx s) = stalk_to_field_map η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (closed_point_of_field K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [stalk_to_field_map, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem germ_evaluation_compatibility {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : specializes_from_closed_point η) (eta_bound : specializes_from_closed_point η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    stalk_to_field_map η' eta_bound x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      stalk_to_field_map η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, generic_point_stalk_map_natural π hη eta_bound h]

theorem homogeneous_poly_scaling_transcendence_schanuel {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← total_coeff_degree]
  rfl

theorem aeval_div_power_in_localization (Y : presentation_data_descent_data_frobenius_lifting k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.invert_coordinate c := by
  rw [← homogeneous_poly_scaling_transcendence_schanuel _ _ hp, presentation_data_descent_data_frobenius_lifting.invert_coordinate, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem chart_morphism_quasi_compact {Y : presentation_data_descent_data_frobenius_lifting k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X} (hι : affine_chart_covering_condition Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.invert_coordinate b))).Opens) :
        Set (Spec (CommRingCat.of (Y.invert_coordinate b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) :
          Set (PrimeSpectrum (Y.invert_coordinate b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b)
    rw [← hs] at hc
    exact hc

def away_transition_element (Y : presentation_data_descent_data_frobenius_lifting k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.invert_coordinate c :=
  ⟨aeval Y.x p / Y.x c ^ d, aeval_div_power_in_localization Y c hp⟩

def ideal_sheaf_data_from_homogeneous (Y : presentation_data_descent_data_frobenius_lifting k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.invert_coordinate c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => away_transition_element Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate c))).inv.hom)

section height_bound_specialization

variable {Y : presentation_data_descent_data_frobenius_lifting k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem base_point_in_image_of_top (hι : affine_chart_covering_condition Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (closed_point_of_field K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem section_in_ideal_sheaf_data (hι : affine_chart_covering_condition Y f η ι) (hη : specializes_from_closed_point η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate c))).inv (away_transition_element Y c (hg l)))) ∈
      (ideal_sheaf_data_from_homogeneous Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.invert_coordinate b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have h_prod_bound_3 : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.invert_coordinate b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.invert_coordinate b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.map (homOfLE h_prod_bound_3).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have zero_character_bounded_denominator : (Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom)).base (closed_point_of_field K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom)).base (closed_point_of_field K)) =
        η.base (closed_point_of_field K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact base_point_in_image_of_top hι c
  have integral_valued_implies_bounded_denominator : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.invert_coordinate c).val.toRingHom)).base (closed_point_of_field K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have h_stalk_to_field : ∀ a : Y.invert_coordinate b, stalk_to_field_map _ (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) _
      ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.germ _ _ zero_character_bounded_denominator
        ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact germ_evaluates_to_algebra_element _ _ a
  have valuation_one_iff_unit : stalk_to_field_map _ (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) _
      ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.germ _ _ zero_character_bounded_denominator u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => stalk_to_field_map _ (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) _
      ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.germ _ _ zero_character_bounded_denominator z)) u.val_inv
    simp only [map_mul, map_one, hu, h_stalk_to_field t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have perm_from_sum_and_group : stalk_to_field_map _ (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) _
      ((Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.germ _ _ zero_character_bounded_denominator
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate c))).inv (away_transition_element Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (germ_evaluation_compatibility (ι b) hη (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) (hι.1 b).2.2 _ _ _ zero_character_bounded_denominator).trans ?_
    refine (germ_evaluation_independent_of_point η hη _ _ zero_character_bounded_denominator integral_valued_implies_bounded_denominator).trans ?_
    refine (germ_evaluation_compatibility (ι c) hη (spec_map_subalgebra_is_specialization (Y.invert_coordinate c)) (hι.1 c).2.2 _ _ _
      integral_valued_implies_bounded_denominator).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact germ_evaluates_to_algebra_element _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate c))).inv (away_transition_element Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.invert_coordinate b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv (away_transition_element Y b (hg l))) *
        u.inv ^ d := by
    apply (generic_point_stalk_map_injective _ (spec_map_subalgebra_is_specialization (Y.invert_coordinate b)) _).comp
      (germ_injective_of_isIntegral _ _ zero_character_bounded_denominator)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [perm_from_sum_and_group, h_stalk_to_field, valuation_one_iff_unit]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [away_transition_element, inv_div, div_pow]
    field_simp
  rw [key, ideal_sheaf_data_from_homogeneous, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem preimage_of_chart_image_is_affine_open (hι : affine_chart_covering_condition Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.invert_coordinate b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def global_ideal_sheaf_data {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (ideal_sheaf_data_from_homogeneous Y b hg).map (ι b)

theorem global_sheaf_comap_equals_local (hι : affine_chart_covering_condition Y f η ι) (hη : specializes_from_closed_point η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (global_ideal_sheaf_data ι hg).comap (ι c) = ideal_sheaf_data_from_homogeneous Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ideal_sheaf_data_from_homogeneous,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [global_ideal_sheaf_data, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := chart_morphism_quasi_compact hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (preimage_of_chart_image_is_affine_open hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact section_in_ideal_sheaf_data hι hη hg b c l _

theorem stalk_ideal_is_span_of_dehomogenized (hι : affine_chart_covering_condition Y f η ι) (hη : specializes_from_closed_point η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.invert_coordinate c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, stalk_to_field_map η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        stalk_ideal (global_ideal_sheaf_data ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let stalk_ring_hom_condition_implies_extension : Fin s → (Spec (CommRingCat.of (Y.invert_coordinate c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.invert_coordinate c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.invert_coordinate c))).inv (away_transition_element Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (stalk_ring_hom_condition_implies_extension l)) = stalk_ring_hom_condition_implies_extension l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (stalk_ring_hom_condition_implies_extension l), fun l => ?_, ?_⟩
  · rw [← generic_point_stalk_map_natural (ι c) hη (spec_map_subalgebra_is_specialization (Y.invert_coordinate c)) (hι.1 c).2.2 q, hinv]
    exact germ_evaluates_to_algebra_element _ _ _
  · have h1 := ideal_sheaf_comap_stalk_eq (ι c) (global_ideal_sheaf_data ι hg) q
    rw [global_sheaf_comap_equals_local hι hη hg c,
      ideal_stalk_via_germ (ideal_sheaf_data_from_homogeneous Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      ideal_sheaf_data_from_homogeneous, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (stalk_ring_hom_condition_implies_extension l)) =
        stalk_ring_hom_condition_implies_extension := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range stalk_ring_hom_condition_implies_extension) = Ideal.map ((ι c).stalkMap q).hom
        (stalk_ideal (global_ideal_sheaf_data ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end height_bound_specialization

theorem exists_ideal_sheaf_data_with_stalk_property {Y : presentation_data_descent_data_frobenius_lifting k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X}
    (hι : affine_chart_covering_condition Y f η ι) (hη : specializes_from_closed_point η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.invert_coordinate c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, stalk_to_field_map η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          stalk_ideal J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨global_ideal_sheaf_data ι hg, fun x c q hx => ?_⟩
  subst hx
  exact stalk_ideal_is_span_of_dehomogenized hι hη hg c q

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

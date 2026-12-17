import Proofs.weierstrass_elliptic_curve
import Proofs.nonsingular_weierstrass_curve

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.scheme_gluing_and_spec_maps
open Dual AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry MvPolynomial CategoryTheory Limits

private theorem scheme_gluing_uniqueness {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem isPullback_of_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section affine_cover_data_matrix_quadratic_forms
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : matrix_quadratic_forms.affine_cover_data_matrix_quadratic_forms Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def dual_preimage_ring_hom (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem dual_preimage_spec_composition (k : ι) : galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (dual_preimage_ring_hom c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def dual_eval_hom (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((dual_preimage_ring_hom c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (a.comp b) = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec a ≫ galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec b := by
  rw [galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem spec_injective_dual_space_heights {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec a = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem dual_map_uniqueness {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec a ≫ (c.affine k).fromSpec) ≫ Y.hom = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec e) : a.comp (dual_preimage_ring_hom c k) = e :=
  spec_injective_dual_space_heights (by rw [spec_preserves_composition, dual_preimage_spec_composition, ← h, Category.assoc])

private theorem dual_gluing_condition {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec a ≫ (c.affine k).fromSpec = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (dual_preimage_ring_hom c k) = b.comp (dual_preimage_ring_hom c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, idempotent_commutes_with_a⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine k) a
  obtain ⟨hl, matrix_dim⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine l) b
  refine ⟨?_, dual_map_uniqueness c ?_, fun i => ?_⟩
  · rw [← idempotent_commutes_with_a, ← vanishing_ideal_cone_geometry.affine_scheme_evaluation.basic_open_preimage_iff_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_preserves_composition, dual_preimage_spec_composition, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← idempotent_commutes_with_a, ← idempotent_commutes_with_a, ← matrix_dim]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem dual_eval_evaluation_formula {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (dual_eval_hom c O k p) =
      eval₂ ((a.comp (dual_preimage_ring_hom c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem dual_section_clearing_denominators [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * dual_preimage_ring_hom c k (algebraMap O K o) = dual_eval_hom c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (dual_preimage_ring_hom c k) (c.ratio k) := by
    have := hp _ (dual_preimage_ring_hom c k) (Over.homMk (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec, ← dual_preimage_spec_composition])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, dual_eval_hom, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (dual_eval_hom c O k) p', map_mul (dual_eval_hom c O k) q', ← hp, ← hq, eval₂_add]
    simp only [dual_eval_hom, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, dual_eval_hom, eval₂Hom_X']
    ring

private theorem affine_chart_surjective_dual_space_heights (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : matrix_quadratic_forms.graded_cover_structure_matrix_quadratic_forms_2 I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.specialized_aeval k) = dual_eval_hom c O k)
include hα

private theorem alpha_map_compatibility (k : ι) (p : MvPolynomial ι O) : α k (M.specialized_aeval k p) = dual_eval_hom c O k p :=
  RingHom.congr_fun (hα k) p

private theorem alpha_maps_X_to_ratio (k i : ι) : α k (M.specialized_aeval k (X i)) = c.ratio k i :=
  (alpha_map_compatibility M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem alpha_commutes_with_algebra_map (k : ι) (o : O) : α k (M.specialized_aeval k (C o)) = dual_preimage_ring_hom c k (algebraMap O K o) :=
  (alpha_map_compatibility M hα k _).trans (eval₂Hom_C _ _ _)

private theorem is_pullback_for_each_affine_chart [Nontrivial O] [IsFractionRing O K]
    (existence_of_differentiable_determinant_function : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.specialized_aeval k (C o) * s = 0) (k : ι) :
    IsPullback (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.adjoin_subalgebra k ≫ M.space.hom)
      (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap O K)) := by
  rw [M.spec_map_eq, ← dual_preimage_spec_composition]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.specialized_aeval k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (alpha_commutes_with_algebra_map M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (dual_preimage_ring_hom c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := dual_section_clearing_denominators c O k s
        exact ⟨(M.specialized_aeval k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (alpha_commutes_with_algebra_map M hα k o)).trans (h.trans (alpha_map_compatibility M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := existence_of_differentiable_determinant_function k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.specialized_aeval k).comp C)
    (dual_preimage_ring_hom c k) (RingHom.ext fun o => (alpha_commutes_with_algebra_map M hα k o).symm) (nonZeroDivisors O))

private theorem exists_global_morphism_from_charts : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (α k) ≫ M.adjoin_subalgebra k := by
  refine scheme_gluing_uniqueness _ (affine_chart_surjective_dual_space_heights c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := dual_gluing_condition c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [alpha_commutes_with_algebra_map M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [alpha_maps_X_to_ratio M hα] using h2 i
  rwa [spec_preserves_composition, spec_preserves_composition, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (α k) ≫ M.adjoin_subalgebra k)
include hj

private theorem preimage_of_range_equals_domain (k : ι) : j ⁻¹ᵁ (M.adjoin_subalgebra k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := affine_chart_surjective_dual_space_heights c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.adjoin_subalgebra k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← alpha_maps_X_to_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem is_pullback_global [Nontrivial O] [IsFractionRing O K]
    (existence_of_differentiable_determinant_function : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.specialized_aeval k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap O K)) :=
  isPullback_of_open_cover M.adjoin_subalgebra M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_of_range_equals_domain M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (is_pullback_for_each_affine_chart M hα existence_of_differentiable_determinant_function)

end affine_cover_data_matrix_quadratic_forms

section Cubic
variable {O : Type} [CommRing O]

private theorem weierstrass_polynomial_is_homogeneous_3 (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneous_component_in_span_of_homogeneous {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def mk_coordinate_ring_data {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry Y ι) : matrix_quadratic_forms.affine_cover_data_matrix_quadratic_forms Y ι :=
  ⟨c.U, c.t, c.normalized_variable_ratio, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} [Algebra O K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem evaluation_of_weierstrass_polynomial_vanishes (hA : coordinate_function_represents_curve A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    dual_eval_hom (mk_coordinate_ring_data c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.normalized_variable_ratio k) (RingHom.id _)
  let P : tree_truncation_data A (dual_preimage_ring_hom (mk_coordinate_ring_data c) k) := Additive.ofMul (Over.homMk
    (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id _) ≫ (c.normalized_variable_ratio k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id _) ≫ ·) (dual_preimage_spec_composition (mk_coordinate_ring_data c) k).symm).trans
        ((spec_preserves_composition (RingHom.id _) (dual_preimage_ring_hom (mk_coordinate_ring_data c) k)).symm.trans
          (congrArg galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id_comp _))))))
  have h1 : c.solution_point_data P.additive_spec_hom_left_component fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (dual_preimage_ring_hom (mk_coordinate_ring_data c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem ideal_membership_from_vanishing_dual_space_heights (hA : coordinate_function_represents_curve A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : dual_eval_hom (mk_coordinate_ring_data c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.adjoin_subalgebra c hP k
  have hk' := hk.2 u
  have r := vanishing_ideal_cone_geometry.affine_scheme_evaluation.rep (c.normalized_variable_ratio k) hk'
  have hc : (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk').comp (dual_preimage_ring_hom (mk_coordinate_ring_data c) k) = π.comp C :=
    dual_map_uniqueness (mk_coordinate_ring_data c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have eval_mv_poly_map : (fun i => vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk' ((mk_coordinate_ring_data c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.additive_spec_hom_left_component (c.U k) (c.t k i) := hy u i
    exact (vanishing_ideal_cone_geometry.affine_scheme_evaluation.ev_eq_section_hom hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc eval_mv_poly_map).symm.trans
      ((dual_eval_evaluation_formula (mk_coordinate_ring_data c) O (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk') p).symm.trans ((congrArg (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem clear_denominator_in_ideal {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, one_le_I1, h_eq_image, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, three_le_two_pow_I1, surj_witness_2, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have idempotent_commutes_with_a : map (algebraMap O F) a' = a * C (algebraMap O F one_le_I1) := by rw [← map_C]; exact ha.symm
  have matrix_dim : map (algebraMap O F) b' = b * C (algebraMap O F three_le_two_pow_I1) := by rw [← map_C]; exact hb.symm
  refine ⟨one_le_I1 * three_le_two_pow_I1, mul_mem h_eq_image surj_witness_2, ?_⟩
  have e : C (one_le_I1 * three_le_two_pow_I1) * p = C three_le_two_pow_I1 * a' * f + C one_le_I1 * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, idempotent_commutes_with_a, matrix_dim, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem instance_setup_fin3 (hS : dual_nonsingular_weierstrass) (hΔ : IsUnit W.Δ)
    (M : matrix_quadratic_forms.graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.specialized_aeval k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.specialized_aeval k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.specialized_aeval k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.surjective_cover k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.pull_zero k _ (Ideal.subset_span rfl)
      · show M.specialized_aeval k (X k - 1) = 0
        rw [map_sub, M.specialized_aeval_eq_one, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem x_is_smooth (hS : dual_nonsingular_weierstrass) (hΔ : IsUnit W.Δ) (M : matrix_quadratic_forms.graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.adjoin_subalgebra k ≫ M.space.hom) := by
  rw [M.spec_map_eq, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact instance_setup_fin3 hS hΔ M k

end Cubic

attribute [local instance] matrix_quadratic_forms.graded_cover_structure_matrix_quadratic_forms_2.commRing

theorem main_classification : scheme_gluing_and_spec_maps := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := matrix_quadratic_forms.graded_cover_structure_matrix_quadratic_forms_2.nonempty_when_card_le_j _ (homogeneous_component_in_span_of_homogeneous (weierstrass_polynomial_is_homogeneous_3 W))
  have boolean_component_weight : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, dual_eval_hom (mk_coordinate_ring_data c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (dual_eval_hom (mk_coordinate_ring_data c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (evaluation_of_weierstrass_polynomial_vanishes hA k)) hp
  choose α hα using fun k => M.lift k _ (dual_eval_hom (mk_coordinate_ring_data c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (boolean_component_weight k)
  obtain ⟨j, hj⟩ := exists_global_morphism_from_charts M hα
  have existence_of_differentiable_determinant_function : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.specialized_aeval k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.surjective_cover k s
    obtain ⟨o, ho, hm⟩ := clear_denominator_in_ideal k W.polynomial p
      (ideal_membership_from_vanishing_dual_space_heights hA k p ((alpha_map_compatibility M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.specialized_aeval k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.pull_zero k _ (Ideal.subset_span rfl)
    · show M.specialized_aeval k (X k - 1) = 0
      rw [map_sub, M.specialized_aeval_eq_one, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.adjoin_subalgebra M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (x_is_smooth Dual.smoothness_from_kernel_condition_holds hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.specialized_aeval k).comp C).toAlgebra
    haveI := instance_setup_fin3 Dual.smoothness_from_kernel_condition_holds hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, maximal_ideal_to_height_one_spectrum⟩ := existence_of_differentiable_determinant_function k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact maximal_ideal_to_height_one_spectrum)
  have h_main_bound_3 : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, h_main_bound_3, is_pullback_global M hα hj existence_of_differentiable_determinant_function, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) ≫ ((mk_coordinate_ring_data c).affine k).fromSpec = P.additive_spec_hom_left_component :=
    vanishing_ideal_cone_geometry.affine_scheme_evaluation.rep ((mk_coordinate_ring_data c).affine k) hk
  have hc : (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk).comp (dual_preimage_ring_hom (mk_coordinate_ring_data c) k) = e :=
    dual_map_uniqueness (mk_coordinate_ring_data c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.additive_spec_hom_left_component ≫ j = (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) ≫ ((mk_coordinate_ring_data c).affine k).fromSpec) ≫ j := by rw [r]
      _ = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) ≫ (((mk_coordinate_ring_data c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) ≫ (galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (α k) ≫ M.adjoin_subalgebra k) :=
        congrArg (fun g => galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) ≫ g) (hj k)
      _ = galois_stabilizer_spec.spec_map_of_ring_hom_galois_stabilizer_spec ((vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk).comp (α k)) ≫ M.adjoin_subalgebra k := by
        exact ((congrArg (· ≫ M.adjoin_subalgebra k) (spec_preserves_composition (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk) (alpha_commutes_with_algebra_map M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, vanishing_ideal_cone_geometry.affine_scheme_evaluation.ev_eq_section_hom hk]
    exact congrArg (y k * vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk ·) (alpha_maps_X_to_ratio M hα k i).symm

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.scheme_gluing_and_spec_maps

namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems

theorem smooth_model_weierstrass_condition_instance : scheme_gluing_and_spec_maps := scheme_gluing_and_spec_maps.main_classification

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems

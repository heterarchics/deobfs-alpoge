import Proofs.proper_flat_pullback_cover
import Proofs.graded_away_localization
import Proofs.empty_module_placeholder

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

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
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : affine_cover_data_matrix_quadratic_forms Y ι)
  (O : ValuationSubring K)

private noncomputable def affine_cover_data_matrix_quadratic_forms.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem affine_cover_data_matrix_quadratic_forms.const_ring_hom_spec (k : ι) : spec_map_of_ring_hom_abelian_variety_classification (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def affine_cover_data_matrix_quadratic_forms.pullback_section_to_ring (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem spectrum_map_comp {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    spec_map_of_ring_hom_abelian_variety_classification (a.comp b) = spec_map_of_ring_hom_abelian_variety_classification a ≫ spec_map_of_ring_hom_abelian_variety_classification b := by
  rw [spec_map_of_ring_hom_abelian_variety_classification, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem spec_injective_dual_space_heights {S : Type} [CommRing S] {a b : R →+* S} (h : spec_map_of_ring_hom_abelian_variety_classification a = spec_map_of_ring_hom_abelian_variety_classification b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem affine_cover_data_matrix_quadratic_forms.unit_coer {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (spec_map_of_ring_hom_abelian_variety_classification a ≫ (c.affine k).fromSpec) ≫ Y.hom = spec_map_of_ring_hom_abelian_variety_classification e) : a.comp (c.const k) = e :=
  spec_injective_dual_space_heights (by rw [spectrum_map_comp, c.const_ring_hom_spec, ← h, Category.assoc])

private theorem affine_cover_data_matrix_quadratic_forms.computable_binary_composition_computable_function_closure_5 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : spec_map_of_ring_hom_abelian_variety_classification a ≫ (c.affine k).fromSpec = spec_map_of_ring_hom_abelian_variety_classification b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, a_prime_decomposition⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine k) a
  obtain ⟨hl, b_prime_decomposition⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine l) b
  refine ⟨?_, c.unit_coer ?_, fun i => ?_⟩
  · rw [← a_prime_decomposition, ← vanishing_ideal_cone_geometry.affine_scheme_evaluation.isUnit_iff_nonvanishing hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spectrum_map_comp, c.const_ring_hom_spec, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← a_prime_decomposition, ← a_prime_decomposition, ← b_prime_decomposition]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem affine_cover_data_matrix_quadratic_forms.eval_chart_poly_apply {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.pullback_section_to_ring O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem affine_cover_data_matrix_quadratic_forms.homogeneous_vanishing_clears_denominator {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.pullback_section_to_ring O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.pullback_section_to_ring O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, b_prime_decomposition⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine l) b
  have hk : ⊤ ≤ (spec_map_of_ring_hom_abelian_variety_classification b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (vanishing_ideal_cone_geometry.affine_scheme_evaluation.isUnit_iff_nonvanishing hl (c.ratio l k)).2 ((b_prime_decomposition _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.computable_binary_composition_computable_function_closure_5 (vanishing_ideal_cone_geometry.affine_scheme_evaluation.rep (c.affine k) hk).symm
  have : b (c.pullback_section_to_ring O l p) = 0 := by
    rw [c.eval_chart_poly_apply, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      vanishing_ideal_cone_geometry.eval_homogeneous_scaling_vanishing_ideal_cone_geometry_3 hp, ← c.eval_chart_poly_apply, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def affine_cover_data_matrix_quadratic_forms.invariant_subspace_under_lie_action : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.pullback_section_to_ring O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem affine_cover_data_matrix_quadratic_forms.homogeneous_vanishing_ideal_graded : ∀ p ∈ c.invariant_subspace_under_lie_action O, ∀ n, homogeneousComponent n p ∈ c.invariant_subspace_under_lie_action O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem affine_cover_data_matrix_quadratic_forms.vanishing_ideal_kills_chart_eval (k : ι) : ∀ p ∈ c.invariant_subspace_under_lie_action O, c.pullback_section_to_ring O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.pullback_section_to_ring O k))).2 (fun _ hx => hx.2 k) hp

private theorem affine_cover_data_matrix_quadratic_forms.section_represented_by_poly (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.pullback_section_to_ring O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (spec_map_of_ring_hom_abelian_variety_classification (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [spec_map_of_ring_hom_abelian_variety_classification, ← c.const_ring_hom_spec])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, affine_cover_data_matrix_quadratic_forms.pullback_section_to_ring, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [affine_cover_data_matrix_quadratic_forms.pullback_section_to_ring, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, affine_cover_data_matrix_quadratic_forms.pullback_section_to_ring, eval₂Hom_X']
    ring

variable {c O} (M : graded_cover_structure_matrix_quadratic_forms_2 (c.invariant_subspace_under_lie_action O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.specialized_aeval k) = c.pullback_section_to_ring O k)
include hα

private theorem alpha_map_compatibility (k : ι) (p : MvPolynomial ι O) : α k (M.specialized_aeval k p) = c.pullback_section_to_ring O k p :=
  RingHom.congr_fun (hα k) p

private theorem alpha_maps_X_to_ratio (k i : ι) : α k (M.specialized_aeval k (X i)) = c.ratio k i :=
  (alpha_map_compatibility M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem alpha_eval_eq_const (k : ι) (o : O) : α k (M.specialized_aeval k (C o)) = c.const k o :=
  (alpha_map_compatibility M hα k _).trans (eval₂Hom_C _ _ _)

private theorem alpha_injective [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.mvpoly_eq_sum_monomials_from_support k s
  choose N hN using c.homogeneous_vanishing_clears_denominator O hp ((alpha_map_compatibility M hα k p).symm.trans hs)
  have := M.cone_finite_set_vanishing k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.pullback_section_to_ring O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.specialized_aeval_eq_one, one_pow, one_mul] at this

private theorem m_flat_composed_with_space_hom [Fintype ι] (k : ι) : Flat (M.fin2_decompose k ≫ M.space.hom) := by
  rw [M.spec_map_eq, Flat.SpecMap_iff]
  let := ((M.specialized_aeval k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← alpha_eval_eq_const M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact alpha_injective M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem is_pullback_alpha_k [Fintype ι] (k : ι) : IsPullback (spec_map_of_ring_hom_abelian_variety_classification (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.fin2_decompose k ≫ M.space.hom) (spec_map_of_ring_hom_abelian_variety_classification O.subtype) := by
  rw [M.spec_map_eq, ← c.const_ring_hom_spec]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.specialized_aeval k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (alpha_eval_eq_const M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.section_represented_by_poly O k s
        exact ⟨(M.specialized_aeval k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (alpha_eval_eq_const M hα k o)).trans (h.trans (alpha_map_compatibility M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (alpha_injective M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.specialized_aeval k).comp C)
    (c.const k) (RingHom.ext fun o => (alpha_eval_eq_const M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem affine_cover_data_matrix_quadratic_forms.left_covered_by_affine_from_spec (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem exists_compatible_morphism_j : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = spec_map_of_ring_hom_abelian_variety_classification (α k) ≫ M.fin2_decompose k := by
  refine scheme_gluing_uniqueness _ c.left_covered_by_affine_from_spec _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.computable_binary_composition_computable_function_closure_5 (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [alpha_eval_eq_const M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [alpha_maps_X_to_ratio M hα] using h2 i
  rwa [spectrum_map_comp, spectrum_map_comp, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = spec_map_of_ring_hom_abelian_variety_classification (α k) ≫ M.fin2_decompose k)
include hj

private theorem preimage_of_range_equals_domain (k : ι) : j ⁻¹ᵁ (M.fin2_decompose k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.left_covered_by_affine_from_spec x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.fin2_decompose k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← alpha_maps_X_to_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem is_pullback_j [Fintype ι] : IsPullback j Y.hom M.space.hom (spec_map_of_ring_hom_abelian_variety_classification O.subtype) :=
  isPullback_of_open_cover M.fin2_decompose M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_of_range_equals_domain M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (is_pullback_alpha_k M hα)

end affine_cover_data_matrix_quadratic_forms

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι : Type} {c : affine_cover_data_matrix_quadratic_forms A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_over_spec_with [Fintype ι] (c : affine_cover_data_matrix_quadratic_forms A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), proper_flat_pullback_cover_structure c G j := by
  obtain ⟨M⟩ := graded_cover_structure_matrix_quadratic_forms_2.tower_morphism_exists _ (c.homogeneous_vanishing_ideal_graded O)
  choose α hα using fun k => M.lift k _ (c.pullback_section_to_ring O k) ((eval₂Hom_X' _ _ _).trans (c.chosen_section_at_j_is_one k)) (c.vanishing_ideal_kills_chart_eval O k)
  obtain ⟨j, hj⟩ := exists_compatible_morphism_j M hα
  have h_top_le_preimage_4 : ∀ {F : Type} [Field F] {i : K →+* F} (P : valuation_ring_structure A i) {k}, ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.additive_spec_hom_left_component _ s = a s) ∧ spec_map_of_ring_hom_abelian_variety_classification (a.comp (α k)) ≫ M.fin2_decompose k = P.additive_spec_hom_left_component ≫ j ∧
        ∀ p, a (α k (M.specialized_aeval k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := vanishing_ideal_cone_geometry.affine_scheme_evaluation.rep (c.affine k) hk
    refine ⟨vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hk, vanishing_ideal_cone_geometry.affine_scheme_evaluation.ev_eq_z hk, ?_, fun p => ?_⟩
    · rw [spectrum_map_comp, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [alpha_map_compatibility M hα, c.eval_chart_poly_apply, c.unit_coer ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have fin2_decompose : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.lifts_to P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose ⟨c.domain, c.ratio, c.affine, c.cover, c.chosen_section_at_j_is_one, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, is_pullback_j M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.fin2_decompose M.cover) (m_flat_composed_with_space_hom M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.fin2_decompose k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.fin2_decompose k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := vanishing_ideal_cone_geometry.scheme_morphism_factors _ hU
    have hk : ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.domain k := by
      rw [← preimage_of_range_equals_domain M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (spec_map_of_ring_hom_abelian_variety_classification R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_top_le_preimage_4 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← spectrum_map_comp] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.chosen_section_at_j_is_one, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← alpha_maps_X_to_ratio M hα]
    exact (RingHom.congr_fun (spec_injective_dual_space_heights h1) _).symm ▸ (φ (M.specialized_aeval k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := fin2_decompose hx k hk
    obtain ⟨a, ha, h3, h4⟩ := h_top_le_preimage_4 P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.mvpoly_eq_sum_monomials_from_support k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show ev P.additive_spec_hom_left_component _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨spec_map_of_ring_hom_abelian_variety_classification ((a.comp (α k)).codRestrict R mem) ≫ M.fin2_decompose k, by
      rw [← Category.assoc, ← spectrum_map_comp]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.fin2_decompose k ''ᵁ ⊤, k, (vanishing_ideal_cone_geometry.scheme_global_sections_ring_hom _).comp (M.specialized_aeval k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (vanishing_ideal_cone_geometry.scheme_ring_hom_surjective _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.mvpoly_eq_sum_monomials_from_support k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_of_range_equals_domain M hα hj]
    · obtain ⟨hk', hx'⟩ := fin2_decompose hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_top_le_preimage_4 P hk'
      rw [← h3]
      refine ((vanishing_ideal_cone_geometry.evaluation_factors_through_j _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end matrix_quadratic_forms_2

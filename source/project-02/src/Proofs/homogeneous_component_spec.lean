import Proofs.scheme_section_evaluation
import Proofs.proper_flat_group_law
import Proofs.graded_cover_localization

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def degree_shift_sum (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem homogenization_is_homogeneous_height_bound_transcendence (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (degree_shift_sum k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem eval_homogeneous_component_unit_coordinate (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (degree_shift_sum k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [degree_shift_sum, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem eval_homogeneous_component_zero_coordinate (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (degree_shift_sum k n p) = 0 := by
  rw [degree_shift_sum, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem eval2_homogeneous_scaling_kahler_differential_scheme_theory (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem spec_map_sections_agree {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    eval_poly_at_point_lift_preservation_main_theorems P U s = section_ring_map h s :=
  section_map_agrees_with_ring_map h s

noncomputable def section_ring_hom (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem affine_open_fromSpec_compose (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = spec_map_of_ring_hom_galois_scheme_definitions (section_ring_hom g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem spec_section_evaluation {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = spec_map_of_ring_hom_galois_scheme_definitions e) (a : S) :
    eval_poly_at_point_lift_preservation_main_theorems P U (section_ring_hom g U a) = e a :=
  (naturality_in_scheme_morphism hP g (U := ⊤) le_top _).trans (he ▸ on_affine_spec e a)

private theorem germ_isUnit_outside_stalk {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (section_ring_hom g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem pullback_reduced_radical_map (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (spec_map_of_ring_hom_galois_scheme_definitions σ) (spec_map_of_ring_hom_galois_scheme_definitions (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem pullback_reduced_local_radical_matrix_quadratic_forms_3 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (section_ring_hom g U)).IsRadical) :
    IsReduced (pullback g (spec_map_of_ring_hom_galois_scheme_definitions (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [affine_open_fromSpec_compose]
  exact pullback_reduced_radical_map _ I (h y)

end

theorem proper_flat_cover_structure.diagram_commutes_field_point (h : proper_flat_cover_structure c G j) {F : Type} [Field F] {i : K →+* F}
    (P : points_over_algebra A i) :
    (P.to_left_component ≫ j) ≫ G.hom = spec_map_of_ring_hom_galois_scheme_definitions (i.comp O.subtype) := by
  rw [Category.assoc, h.lifted_polynomial.w, ← Category.assoc,
    show P.to_left_component ≫ A.X.hom = spec_map_of_ring_hom_galois_scheme_definitions i from Over.w P.to_monoid_hom,
    ← Spec.map_comp]
  rfl

theorem proper_flat_cover_structure.aeval_reindex_scaling (h : proper_flat_cover_structure c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : points_over_algebra A i) x,
      c.lifts_to_affine P.to_left_component x → x k = 1 → ∀ p,
        eval_poly_at_point_lift_preservation_main_theorems (P.to_left_component ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = section_ring_hom G.hom U π * φ q) (P : admissible_prime_spectrum A) (y : ι →
      dual_algebraic_closure_Q) (hy : c.lifts_to_affine P.to_left_component y) :
    aeval y (map O.subtype (degree_shift_sum k n p ^ m - C π * degree_shift_sum k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_homogeneous_component_zero_coordinate _ hk hp,
      eval_homogeneous_component_zero_coordinate _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.lifts_to_affine P.to_left_component fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.to_left_component ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [eval_poly_at_point_lift_preservation_main_theorems, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (section_ring_map hP) e
  rw [map_pow, map_mul, ← spec_map_sections_agree, ← spec_map_sections_agree, ← spec_map_sections_agree, h₁, h₁,
    spec_section_evaluation _ hP (h.diagram_commutes_field_point P)] at h₂
  have h₃ := eval2_homogeneous_scaling_kahler_differential_scheme_theory ((algebraMap K dual_algebraic_closure_Q).comp O.subtype)
    (((homogenization_is_homogeneous_height_bound_transcendence k hp).pow m).sub ((homogenization_is_homogeneous_height_bound_transcendence k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_homogeneous_component_unit_coordinate _ (by
    exact inv_mul_cancel₀ hk),
    eval_homogeneous_component_unit_coordinate _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem proper_flat_cover_structure.pullback_reduced_dvr_residue [IsDiscreteValuationRing O] (h : proper_flat_cover_structure c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : uniform_local_condition c O.toSubring π) :
    IsReduced (pullback G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O))) := by
  refine pullback_reduced_local_radical_matrix_quadratic_forms_3 G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h.torsor_construction y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (germ_isUnit_outside_stalk G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.lifted_polynomial.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := stalk_local_ring_factorization_matrix_quadratic_forms_3 h.lifted_polynomial hj
  let P : points_over_algebra A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.to_left_component ≫ j = spec_map_of_ring_hom_galois_scheme_definitions (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.to_left_component ≫ j) ⁻¹ᵁ U ∧ ∀ s, eval_poly_at_point_lift_preservation_main_theorems (P.to_left_component ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ scheme_from_sections_spec hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.to_left_component ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.lifts_to_affine P.to_left_component x := by
    have h₄ : eval_poly_at_point_lift_preservation_main_theorems P.to_left_component (c.domain k) (c.ratio k k) = 1 := by
      rw [c.chosen_section_at_j_is_one, spec_map_sections_agree h₃, map_one]
    exact ⟨fun i => eval_poly_at_point_lift_preservation_main_theorems P.to_left_component (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := homogeneous_form_eval_diophantine_approximation_main_2 F _ P _ hx h₄
  have hg : is_denominator R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (homogenization_is_homogeneous_height_bound_transcendence k hp)
    (homogenization_is_homogeneous_height_bound_transcendence k hq)
    (h.aeval_reindex_scaling homogeneous_form_eval_diophantine_approximation_main_2 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (spec_section_evaluation G.hom h₁ (h.diagram_commutes_field_point P) π)
  have h₈ := (eval_homogeneous_component_unit_coordinate _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (section_ring_hom G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem scheme_gluing_unique_morphism {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem pullback_local_to_global {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section chart_data_matrix_quadratic_forms
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : chart_data_matrix_quadratic_forms Y ι)
  (O : ValuationSubring K)

noncomputable def chart_data_matrix_quadratic_forms.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem chart_data_matrix_quadratic_forms.const_spec_eq_compose (k : ι) :
    spec_map_of_ring_hom_galois_scheme_definitions (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def chart_data_matrix_quadratic_forms.gen_element_of_index_schanuel_main_existence (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem spec_comp_ring_hom_matrix_quadratic_forms_3 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    spec_map_of_ring_hom_galois_scheme_definitions (a.comp b) = spec_map_of_ring_hom_galois_scheme_definitions a ≫ spec_map_of_ring_hom_galois_scheme_definitions b := by
  rw [spec_map_of_ring_hom_galois_scheme_definitions, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem ring_hom_injective_of_spec_map {S : Type} [CommRing S] {a b : R →+* S}
    (h : spec_map_of_ring_hom_galois_scheme_definitions a = spec_map_of_ring_hom_galois_scheme_definitions b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem chart_data_matrix_quadratic_forms.unit_coer {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (spec_map_of_ring_hom_galois_scheme_definitions a ≫ (c.affine k).fromSpec) ≫ Y.hom = spec_map_of_ring_hom_galois_scheme_definitions e) :
      a.comp (c.const k) = e :=
  ring_hom_injective_of_spec_map (by rw [spec_comp_ring_hom_matrix_quadratic_forms_3, c.const_spec_eq_compose, ← h, Category.assoc])

private theorem chart_data_matrix_quadratic_forms.pair_satisfies {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : spec_map_of_ring_hom_galois_scheme_definitions a ≫ (c.affine k).fromSpec = spec_map_of_ring_hom_galois_scheme_definitions b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, idempotent_commutes_with_a⟩ := scheme_from_sections_spec (c.affine k) a
  obtain ⟨hl, matrix_dim⟩ := scheme_from_sections_spec (c.affine l) b
  refine ⟨?_, c.unit_coer ?_, fun i => ?_⟩
  · rw [← idempotent_commutes_with_a, ← basic_open_preimage_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_comp_ring_hom_matrix_quadratic_forms_3, c.const_spec_eq_compose, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← idempotent_commutes_with_a, ← idempotent_commutes_with_a, ← matrix_dim]
    exact this.trans (congrArg (fun P => _ * eval_poly_at_point_lift_preservation_main_theorems P _ _) H)

private theorem chart_data_matrix_quadratic_forms.eval_chart_poly_apply {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.gen_element_of_index_schanuel_main_existence O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem chart_data_matrix_quadratic_forms.integral_power_membership {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.gen_element_of_index_schanuel_main_existence O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.gen_element_of_index_schanuel_main_existence O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, matrix_dim⟩ := scheme_from_sections_spec (c.affine l) b
  have hk : ⊤ ≤ (spec_map_of_ring_hom_galois_scheme_definitions b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (basic_open_preimage_unit hl (c.ratio l k)).2
      ((matrix_dim _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.pair_satisfies (from_spec_roundtrip (c.affine k) hk).symm
  have : b (c.gen_element_of_index_schanuel_main_existence O l p) = 0 := by
    rw [c.eval_chart_poly_apply, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      eval2_homogeneous_scaling_galois_evaluation_ideal hp, ← c.eval_chart_poly_apply, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def chart_data_matrix_quadratic_forms.ideal_sheaf_data_infimum : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.gen_element_of_index_schanuel_main_existence O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem chart_data_matrix_quadratic_forms.vanishing_ideal_is_graded :
    ∀ p ∈ c.ideal_sheaf_data_infimum O, ∀ n, homogeneousComponent n p ∈ c.ideal_sheaf_data_infimum O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem chart_data_matrix_quadratic_forms.vanishing_ideal_kills_chart_eval (k : ι) : ∀ p ∈ c.ideal_sheaf_data_infimum O, c.gen_element_of_index_schanuel_main_existence O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.gen_element_of_index_schanuel_main_existence O k))).2 (fun _ hx => hx.2 k) hp

private theorem chart_data_matrix_quadratic_forms.section_clears_denominator (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.gen_element_of_index_schanuel_main_existence O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := scheme_from_sections_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (spec_map_of_ring_hom_galois_scheme_definitions (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [spec_map_of_ring_hom_galois_scheme_definitions, ← c.const_spec_eq_compose])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, chart_data_matrix_quadratic_forms.gen_element_of_index_schanuel_main_existence, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [chart_data_matrix_quadratic_forms.gen_element_of_index_schanuel_main_existence, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, chart_data_matrix_quadratic_forms.gen_element_of_index_schanuel_main_existence, eval₂Hom_X']
    ring

variable {c O} (M : graded_cover_structure_matrix_quadratic_forms_3 (c.ideal_sheaf_data_infimum O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.specialized_aeval k) = c.gen_element_of_index_schanuel_main_existence O k)
include hα

private theorem alpha_maps_to_chart_eval (k : ι) (p : MvPolynomial ι O) : α k (M.specialized_aeval k p) = c.gen_element_of_index_schanuel_main_existence O k p :=
  RingHom.congr_fun (hα k) p

private theorem alpha_maps_X_to_ratio (k i : ι) : α k (M.specialized_aeval k (X i)) = c.ratio k i :=
  (alpha_maps_to_chart_eval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem alpha_eval_eq_const (k : ι) (o : O) : α k (M.specialized_aeval k (C o)) = c.const k o :=
  (alpha_maps_to_chart_eval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem chart_map_injective [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.surjective_cover k s
  choose N hN using c.integral_power_membership O hp ((alpha_maps_to_chart_eval M hα k p).symm.trans hs)
  have := M.chi_norm_sq_vanishes k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.gen_element_of_index_schanuel_main_existence O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.specialized_aeval_eq_one, one_pow, one_mul] at this

private theorem m_flat_composed_with_space_hom [Fintype ι] (k : ι) : Flat (M.local_deriv_bound k ≫ M.space.hom) := by
  rw [M.spec_map_eq, Flat.SpecMap_iff]
  let := ((M.specialized_aeval k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← alpha_eval_eq_const M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact chart_map_injective M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem chart_square_is_pullback [Fintype ι] (k : ι) :
    IsPullback (spec_map_of_ring_hom_galois_scheme_definitions (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.local_deriv_bound k ≫ M.space.hom) (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) := by
  rw [M.spec_map_eq, ← c.const_spec_eq_compose]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.specialized_aeval k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (alpha_eval_eq_const M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.section_clears_denominator O k s
        exact ⟨(M.specialized_aeval k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (alpha_eval_eq_const M hα k o)).trans (h.trans (alpha_maps_to_chart_eval M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (chart_map_injective M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.specialized_aeval k).comp C)
    (c.const k) (RingHom.ext fun o => (alpha_eval_eq_const M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem chart_data_matrix_quadratic_forms.left_covered_by_affine_from_spec (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem existence_of_global_morphism : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = spec_map_of_ring_hom_galois_scheme_definitions (α k) ≫ M.local_deriv_bound k := by
  refine scheme_gluing_unique_morphism _ c.left_covered_by_affine_from_spec _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.pair_satisfies (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [alpha_eval_eq_const M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [alpha_maps_X_to_ratio M hα] using h2 i
  rwa [spec_comp_ring_hom_matrix_quadratic_forms_3, spec_comp_ring_hom_matrix_quadratic_forms_3, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = spec_map_of_ring_hom_galois_scheme_definitions (α k) ≫ M.local_deriv_bound k)
include hj

private theorem preimage_of_chart_range (k : ι) : j ⁻¹ᵁ (M.local_deriv_bound k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.left_covered_by_affine_from_spec x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.local_deriv_bound k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← alpha_maps_X_to_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem global_square_is_pullback [Fintype ι] :
    IsPullback j Y.hom M.space.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) :=
  pullback_local_to_global M.local_deriv_bound M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_of_chart_range M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (chart_square_is_pullback M hα)

end chart_data_matrix_quadratic_forms

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_covering_scheme [Fintype ι] (c : chart_data_matrix_quadratic_forms A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), proper_flat_cover_structure c G j := by
  obtain ⟨M⟩ := graded_cover_structure_matrix_quadratic_forms_3.tower_morphism_exists _ (c.vanishing_ideal_is_graded O)
  choose α hα using fun k => M.lift k _ (c.gen_element_of_index_schanuel_main_existence O k) ((eval₂Hom_X' _ _ _).trans (c.chosen_section_at_j_is_one k))
    (c.vanishing_ideal_kills_chart_eval O k)
  obtain ⟨j, hj⟩ := existence_of_global_morphism M hα
  have h_top_le_preimage_3 : ∀ {F : Type} [Field F] {i : K →+* F} (P : points_over_algebra A i) {k},
    ⊤ ≤ P.to_left_component ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, eval_poly_at_point_lift_preservation_main_theorems P.to_left_component _ s = a s) ∧
        spec_map_of_ring_hom_galois_scheme_definitions (a.comp (α k)) ≫ M.local_deriv_bound k = P.to_left_component ≫ j ∧
        ∀ p, a (α k (M.specialized_aeval k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := from_spec_roundtrip (c.affine k) hk
    refine ⟨section_ring_map hk, section_map_agrees_with_ring_map hk, ?_, fun p => ?_⟩
    · rw [spec_comp_ring_hom_matrix_quadratic_forms_3, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [alpha_maps_to_chart_eval M hα, c.eval_chart_poly_apply,
        c.unit_coer ((congrArg (· ≫ _) r).trans (Over.w P.to_monoid_hom))]
  have local_deriv_bound : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.lifts_to_affine P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * eval_poly_at_point_lift_preservation_main_theorems P _ (c.ratio k l) := fun h k hk =>
    have := affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.local_deriv_bound ⟨c.domain, c.ratio, c.affine, c.cover, c.chosen_section_at_j_is_one,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, global_square_is_pullback M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.local_deriv_bound M.cover)
      (m_flat_composed_with_space_hom M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.local_deriv_bound k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.local_deriv_bound k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := spec_morphism_factors_through_j _ hU
    have hk : ⊤ ≤ P.to_left_component ⁻¹ᵁ c.domain k := by
      rw [← preimage_of_chart_range M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (spec_map_of_ring_hom_galois_scheme_definitions R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_top_le_preimage_3 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← spec_comp_ring_hom_matrix_quadratic_forms_3] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.chosen_section_at_j_is_one, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← alpha_maps_X_to_ratio M hα]
    exact (RingHom.congr_fun (ring_hom_injective_of_spec_map h1) _).symm ▸ (φ (M.specialized_aeval k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := local_deriv_bound hx k hk
    obtain ⟨a, ha, h3, h4⟩ := h_top_le_preimage_3 P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.surjective_cover k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show eval_poly_at_point_lift_preservation_main_theorems P.to_left_component _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨spec_map_of_ring_hom_galois_scheme_definitions ((a.comp (α k)).codRestrict R mem) ≫ M.local_deriv_bound k, by
      rw [← Category.assoc, ← spec_comp_ring_hom_matrix_quadratic_forms_3]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.local_deriv_bound k ''ᵁ ⊤, k, (graded_ring_spec_iso_composite _).comp (M.specialized_aeval k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (graded_ring_spec_iso_surjective _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.surjective_cover k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_of_chart_range M hα hj]
    · obtain ⟨hk', hx'⟩ := local_deriv_bound hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_top_le_preimage_3 P hk'
      rw [← h3]
      refine ((universal_map_factors_through_basic_open _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open NumberField CategoryTheory

theorem irreducible_implies_proper_smooth_model : irreducible_implies_proper_smooth := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (stalk_image_subring w)) := by
    rw [stalk_image_subring, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_covering_scheme c (stalk_image_subring w)
  obtain ⟨d, hd⟩ := h.exists_dvr_compatible_multiplication law
  obtain ⟨_, k⟩ := h.group_structure_from_dvr_multiplication hd
  exact ⟨Grp.mk G, h.proper, h.algebra_is_smooth (h.pullback_reduced_dvr_residue hπ law), k⟩

end matrix_quadratic_forms

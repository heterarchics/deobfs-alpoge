import Proofs.generic_point_open_immersion
import Proofs.empty_module_placeholder

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι : Type} {c : affine_cover_data_matrix_quadratic_forms A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def homogenize_mvpoly (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

theorem homogenize_is_homogeneous_matrix_quadratic_forms (k : ι) {n : ℕ} {p : MvPolynomial ι S} (h : p.totalDegree < n) :
    (homogenize_mvpoly k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

theorem eval_homogenize_at_one (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ) (p : MvPolynomial ι S) :
    eval₂ e x (homogenize_mvpoly k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [homogenize_mvpoly, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

theorem eval_homogenize_at_zero_matrix_quadratic_forms (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (homogenize_mvpoly k n p) = 0 := by
  rw [homogenize_mvpoly, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

theorem homogeneous_eval2_scaling (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

theorem ev_equals_comap_map {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom h s :=
  vanishing_ideal_cone_geometry.affine_scheme_evaluation.ev_eq_z h s

noncomputable def section_ring_hom (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

theorem fromSpec_composed_with_g (hU : IsAffineOpen U) : hU.fromSpec ≫ g = spec_map_of_ring_hom_abelian_variety_classification (section_ring_hom g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem ev_section_ring_hom {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R} (he : P ≫ g = spec_map_of_ring_hom_abelian_variety_classification e) (a : S) :
    ev P U (section_ring_hom g U a) = e a :=
  (vanishing_ideal_cone_geometry.scheme_section_evaluation.pull_eval_commute hP g (U := ⊤) le_top _).trans (he ▸ vanishing_ideal_cone_geometry.scheme_section_evaluation.ev_spec_iso_inv_eq_ring_hom e a)

theorem germ_of_nonzero_is_unit {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (section_ring_hom g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

theorem pullback_reduced_from_radical (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (spec_map_of_ring_hom_abelian_variety_classification σ) (spec_map_of_ring_hom_abelian_variety_classification (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

theorem pullback_reduced_local_radical_matrix_quadratic_forms_2 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (section_ring_hom g U)).IsRadical) :
    IsReduced (pullback g (spec_map_of_ring_hom_abelian_variety_classification (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [fromSpec_composed_with_g]
  exact pullback_reduced_from_radical _ I (h y)

end

theorem proper_flat_pullback_cover_structure.matrix_intertwining_composition (h : proper_flat_pullback_cover_structure c G j) {F : Type} [Field F] {i : K →+* F} (P : valuation_ring_structure A i) :
    (P.additive_spec_hom_left_component ≫ j) ≫ G.hom = spec_map_of_ring_hom_abelian_variety_classification (i.comp O.subtype) := by
  rw [Category.assoc, h.build_monic_poly.w, ← Category.assoc, show P.additive_spec_hom_left_component ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_classification i from Over.w P.hom,
    ← Spec.map_comp]
  rfl

theorem proper_flat_pullback_cover_structure.aeval_reindex_scaling (h : proper_flat_pullback_cover_structure c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F) (P : valuation_ring_structure A i) x,
      c.lifts_to P.additive_spec_hom_left_component x → x k = 1 → ∀ p, ev (P.additive_spec_hom_left_component ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n) (hq : q.totalDegree < n * m)
    (e : φ p ^ m = section_ring_hom G.hom U π * φ q) (P : main_structure_unitary_approximation_setup A) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) (hy : c.lifts_to P.additive_spec_hom_left_component y) :
    aeval y (map O.subtype (homogenize_mvpoly k n p ^ m - C π * homogenize_mvpoly k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_homogenize_at_zero_matrix_quadratic_forms _ hk hp, eval_homogenize_at_zero_matrix_quadratic_forms _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.lifts_to P.additive_spec_hom_left_component fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.additive_spec_hom_left_component ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [ev, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (vanishing_ideal_cone_geometry.affine_scheme_evaluation.scheme_section_ring_hom hP) e
  rw [map_pow, map_mul, ← ev_equals_comap_map, ← ev_equals_comap_map, ← ev_equals_comap_map, h₁, h₁,
    ev_section_ring_hom _ hP (h.matrix_intertwining_composition P)] at h₂
  have h₃ := homogeneous_eval2_scaling ((algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).comp O.subtype)
    (((homogenize_is_homogeneous_matrix_quadratic_forms k hp).pow m).sub ((homogenize_is_homogeneous_matrix_quadratic_forms k hq).C_mul π)) (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_homogenize_at_one _ (by exact inv_mul_cancel₀ hk),
    eval_homogenize_at_one _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem proper_flat_pullback_cover_structure.pullback_residue_reduced [IsDiscreteValuationRing O] (h : proper_flat_pullback_cover_structure c G j) {π : O.toSubring}
    (hπ : Irreducible π) (law : curve_local_ring_property c O.toSubring π) :
    IsReduced (pullback G.hom (spec_map_of_ring_hom_abelian_variety_classification (IsLocalRing.residue O))) := by
  refine pullback_reduced_local_radical_matrix_quadratic_forms_2 G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, aeval_homogeneous_scaling_independence_valuation⟩ := h.lift_coefficient_tuple y₀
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
    refine (germ_of_nonzero_is_unit G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.build_monic_poly.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := stalk_local_ring_factorization_matrix_quadratic_forms_2 h.build_monic_poly hj
  let P : valuation_ring_structure A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.additive_spec_hom_left_component ≫ j = spec_map_of_ring_hom_abelian_variety_classification (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ : ⊤ ≤ (P.additive_spec_hom_left_component ≫ j) ⁻¹ᵁ U ∧ ∀ s, ev (P.additive_spec_hom_left_component ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ vanishing_ideal_cone_geometry.affine_scheme_evaluation.ring_hom_to_spec_construction hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.lifts_to P.additive_spec_hom_left_component x := by
    have h₄ : ev P.additive_spec_hom_left_component (c.domain k) (c.ratio k k) = 1 := by rw [c.chosen_section_at_j_is_one, ev_equals_comap_map h₃, map_one]
    exact ⟨fun i => ev P.additive_spec_hom_left_component (c.domain k) (c.ratio k i), h₄, k, h₃, by simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := aeval_homogeneous_scaling_independence_valuation F _ P _ hx h₄
  have hg : is_denominator R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (homogenize_is_homogeneous_matrix_quadratic_forms k hp) (homogenize_is_homogeneous_matrix_quadratic_forms k hq)
    (h.aeval_reindex_scaling aeval_homogeneous_scaling_independence_valuation hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (ev_section_ring_hom G.hom h₁ (h.matrix_intertwining_composition P) π)
  have h₈ := (eval_homogenize_at_one _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (section_ring_hom G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end matrix_quadratic_forms_2

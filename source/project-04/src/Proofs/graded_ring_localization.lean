module
public import Mathlib
public import Proofs.valuation_subring_cover

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.V.extended_scheme_height_properties

@[reducible] noncomputable def function_field_algebra_instance {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

private theorem proj_is_integral (A : Type) [CommRing A] [IsDomain A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (t : A) (ht : t ∈ 𝒜 1)
    (height_of_finite_family_nonneg : t ≠ 0) : IsIntegral (Proj 𝒜) := by
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜) := by
    intro h
    apply height_of_finite_family_nonneg
    have : t ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 ht one_ne_zero]
    have h2 : t ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h this
    simpa using h2
  have hprime : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    simpa using (Ideal.isPrime_bot : (⊥ : Ideal A).IsPrime)
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, hprime, hrel⟩
  have : IrreducibleSpace (Proj 𝒜) := by
    have hc : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      rw [← ProjectiveSpectrum.le_iff_mem_closure]
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal 𝒜 η y).mp bot_le
    have hi := (isIrreducible_singleton (x := η)).closure
    rw [hc] at hi
    exact (irreducibleSpace_def _).mpr hi
  have : ∀ x : Proj 𝒜, _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := fun x => by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    have : _root_.IsReduced
        (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      isReduced_of_injective
        (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (fun _ _ h => HomogeneousLocalization.val_injective _ h)
    exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced (Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private noncomputable def eval_one_coefficient {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] (φ : A →ₐ[k] Polynomial K) : A →+* K :=
  (Polynomial.evalRingHom 1).comp φ.toRingHom

private theorem graded_element_maps_to_monomial_coefficient {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (total_coeff_degree : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) {d : ℕ} {a : A}
    (ha : a ∈ 𝒜 d) : φ a = Polynomial.monomial d (eval_one_coefficient φ a) := by
  obtain ⟨c, hc⟩ := total_coeff_degree d a ha
  simp [eval_one_coefficient, hc]

private theorem nonzero_graded_element_nonzero_coefficient {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (total_coeff_degree : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (ha0 : a ≠ 0) : eval_one_coefficient φ a ≠ 0 := by
  intro h
  apply ha0
  apply hφ
  rw [graded_element_maps_to_monomial_coefficient 𝒜 φ total_coeff_degree ha, h, map_zero, map_zero]

private noncomputable def homogeneous_localization_lift_to_field {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (eval_one_coefficient φ s)) : HomogeneousLocalization.Away 𝒜 s →+* K :=
  (IsLocalization.Away.lift s hs).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization.Away s))

private theorem localization_lift_on_fraction {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (eval_one_coefficient φ s))
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers s)) :
    homogeneous_localization_lift_to_field 𝒜 φ s hs (HomogeneousLocalization.mk c) =
      eval_one_coefficient φ c.num / eval_one_coefficient φ c.den := by
  simp only [homogeneous_localization_lift_to_field, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk']
  simp [div_eq_mul_inv]
  exact Or.inl rfl

private theorem graded_hom_injective {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (total_coeff_degree : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (s : A) (hs : IsUnit (eval_one_coefficient φ s)) : Function.Injective (homogeneous_localization_lift_to_field 𝒜 φ s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rw [localization_lift_on_fraction, div_eq_zero_iff] at hz
  have hden : eval_one_coefficient φ c.den ≠ 0 := by
    obtain ⟨n, hn⟩ := c.den_mem
    rw [← hn, map_pow]
    exact pow_ne_zero _ hs.ne_zero
  have hnum : (c.num : A) = 0 := by
    apply hφ
    rw [graded_element_maps_to_monomial_coefficient 𝒜 φ total_coeff_degree c.num.2, hz.resolve_right hden, map_zero, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, hnum, Localization.mk_zero, HomogeneousLocalization.val_zero]

private theorem proj_sheaf_section_away_eq (A : Type) [CommRing A] {σ : Type} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (s : A) {m : ℕ} (aeval_homogeneous_scaling_span_integrality_transcendence : s ∈ 𝒜 m)
    (hm : 0 < m) (a : 𝒜 0) :
    (Proj 𝒜).presheaf.map (homOfLE le_top : Proj.basicOpen 𝒜 s ⟶ ⊤).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
      Proj.awayToSection 𝒜 s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) := by
  have h1 : (Proj.awayι 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence hm).appTop
      ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
        (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Proj.awayι_toSpecZero,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have h2 : ∀ w, (Proj.basicOpenToSpec 𝒜 s).appTop ((Proj.awayι 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence hm).appTop w) =
      (Proj.basicOpen 𝒜 s).ι.appTop w := by
    intro w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Proj.basicOpenIsoSpec_inv_ι,
      ← Category.assoc, ← Proj.basicOpenIsoSpec_hom 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence hm, Iso.hom_inv_id,
      Category.id_comp]
  have h3 : ∀ z, (Proj.basicOpenToSpec 𝒜 s).appTop ((Scheme.ΓSpecIso _).inv z) =
      (Proj.basicOpen 𝒜 s).topIso.inv (Proj.awayToSection 𝒜 s z) := by
    intro z
    rw [← CommRingCat.comp_apply, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
    simp
    rfl
  have key := h2 ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a))
  rw [h1, h3] at key
  have graded_eigenvector_fixed := congrArg (Proj.basicOpen 𝒜 s).topIso.hom key
  rw [Iso.inv_hom_id_apply] at graded_eigenvector_fixed
  rw [graded_eigenvector_fixed]
  change _ = ((Proj 𝒜).presheaf.map
    (homOfLE (x := (Proj.basicOpen 𝒜 s).ι ''ᵁ ⊤) le_top).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (Proj.basicOpen 𝒜 s).ι_image_top.symm).op) _
  rw [← Functor.map_comp]
  rfl

private theorem proj_integral_is_affine (k A K : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsIntegral (Proj 𝒜)] (φ : A →ₐ[k] Polynomial K) (hφ : Function.Injective φ)
    (total_coeff_degree : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (hgen : ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
      y = (φ a).coeff d / (φ s).coeff d) :
    let := function_field_algebra_instance
      (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))
    Nonempty ((Proj 𝒜).functionField ≃ₐ[k] K) := by
  intro alg
  obtain ⟨x⟩ : Nonempty (Proj 𝒜) := inferInstance
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  obtain ⟨i, hi⟩ : ∃ i, GradedRing.proj 𝒜 i a ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact hax ((x.asHomogeneousIdeal.isHomogeneous.mem_iff).mpr h)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := by
    rintro rfl
    rw [(HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha] at hi
    exact hi (zero_mem _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  set s := GradedRing.proj 𝒜 (j + 1) a with h_s_def
  have aeval_homogeneous_scaling_span_integrality_transcendence : s ∈ 𝒜 (j + 1) := by
    rw [h_s_def, GradedRing.proj_apply]
    exact SetLike.coe_mem _
  have hs0 : s ≠ 0 := fun h => hi (h ▸ zero_mem _)
  have transcendence_basis_implies_intermediate_field_generation : IsUnit (eval_one_coefficient φ s) := (nonzero_graded_element_nonzero_coefficient 𝒜 φ hφ total_coeff_degree aeval_homogeneous_scaling_span_integrality_transcendence hs0).isUnit
  have hxU : x ∈ Proj.basicOpen 𝒜 s := hi
  have : Nonempty (Proj.basicOpen 𝒜 s) := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen (Proj 𝒜) (Proj.basicOpen 𝒜 s)
    (Proj.isAffineOpen_basicOpen 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence (Nat.succ_pos j))
  let nat_equiv_unit_finsupp := Proj.basicOpenIsoAway 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence (Nat.succ_pos j)
  let ψ := homogeneous_localization_lift_to_field 𝒜 φ s transcendence_basis_implies_intermediate_field_generation
  let g : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) →+* K := ψ.comp nat_equiv_unit_finsupp.inv.hom
  have hg : Function.Injective g :=
    (graded_hom_injective 𝒜 φ hφ total_coeff_degree s transcendence_basis_implies_intermediate_field_generation).comp
      nat_equiv_unit_finsupp.commRingCatIsoToRingEquiv.symm.injective
  have h_measurable_rep : ∀ z, g (nat_equiv_unit_finsupp.hom z) = ψ z := fun z => by
    simp [g]
  let Φ : (Proj 𝒜).functionField →+* K := IsFractionRing.lift hg
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨d, a', ha', s', hs', kernel_nonzero, rfl⟩ := hgen y
    have h_coeff_eq_3 : (φ a').coeff d = eval_one_coefficient φ a' := by
      rw [graded_element_maps_to_monomial_coefficient 𝒜 φ total_coeff_degree ha', Polynomial.coeff_monomial_same]
    have evaluation_at_section_s : (φ s').coeff d = eval_one_coefficient φ s' := by
      rw [graded_element_maps_to_monomial_coefficient 𝒜 φ total_coeff_degree hs', Polynomial.coeff_monomial_same]
    have eval_diophantine_fn : eval_one_coefficient φ s' ≠ 0 := evaluation_at_section_s ▸ kernel_nonzero
    have h_pair_in_s_2 : a' * s' ^ j ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded j hs')
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have pair_in_set : s' ^ (j + 1) ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.pow_mem_graded (j + 1) hs'
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have hden : s ^ d ∈ 𝒜 (d • (j + 1)) := SetLike.pow_mem_graded d aeval_homogeneous_scaling_span_integrality_transcendence
    let derivation_pair_in_closure : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, h_pair_in_s_2⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    let total_scale : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, pair_in_set⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    refine ⟨algebraMap _ _ (nat_equiv_unit_finsupp.hom derivation_pair_in_closure) / algebraMap _ _ (nat_equiv_unit_finsupp.hom total_scale), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, h_measurable_rep, h_measurable_rep]
    simp only [ψ, derivation_pair_in_closure, total_scale, localization_lift_on_fraction, map_mul, map_pow]
    rw [h_coeff_eq_3, evaluation_at_section_s]
    have := transcendence_basis_implies_intermediate_field_generation.ne_zero
    field_simp
    ring
  have hcomm : ∀ r : k, Φ (algebraMap k (Proj 𝒜).functionField r) = algebraMap k K r := by
    intro r
    have h1 : algebraMap k (Proj 𝒜).functionField r =
        algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) _
          (nat_equiv_unit_finsupp.hom (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) r))) := by
      rw [Proj.basicOpenIsoAway_hom, ← proj_sheaf_section_away_eq A 𝒜 s aeval_homogeneous_scaling_span_integrality_transcendence (Nat.succ_pos j)]
      have : Nonempty (⊤ : (Proj 𝒜).Opens) := ⟨⟨x, trivial⟩⟩
      change (Proj 𝒜).germToFunctionField ⊤
          ((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) = _
      have logHeight_nat_bound : (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) =
            (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (algebraMap k (𝒜 0) r) := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
        rfl
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, logHeight_nat_bound]
      exact ((Proj 𝒜).presheaf.germ_res_apply _ _ _ _).symm
    rw [h1, IsFractionRing.lift_algebraMap, h_measurable_rep]
    have hz : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
        (algebraMap k (𝒜 0) r) =
          HomogeneousLocalization.mk ⟨0, algebraMap k (𝒜 0) r, 1, one_mem _⟩ := rfl
    rw [hz, localization_lift_on_fraction]
    simp [eval_one_coefficient]
  exact ⟨AlgEquiv.ofBijective { Φ with commutes' := hcomm } ⟨Φ.injective, hsurj⟩⟩


private noncomputable def monomial_adjoin_subalgebra {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : presentation_data_descent_data_frobenius_lifting k K) : Subalgebra k (Polynomial K) :=
  Algebra.adjoin k (Set.range fun i => Polynomial.monomial 1 (Y.x i))

private noncomputable def degree_d_component {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : presentation_data_descent_data_frobenius_lifting k K) (d : ℕ) : Submodule k (monomial_adjoin_subalgebra Y) :=
  Submodule.comap (monomial_adjoin_subalgebra Y).val.toLinearMap
    (LinearMap.range ((Polynomial.monomial d : K →ₗ[K] Polynomial K).restrictScalars k))

section h_section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)

private theorem mem_degree_d_iff_monomial (d : ℕ) (p : monomial_adjoin_subalgebra Y) :
    p ∈ degree_d_component Y d ↔ ∃ c : K, Polynomial.monomial d c = (p : Polynomial K) := Iff.rfl

private theorem polynomial_X_in_subalgebra : (Polynomial.X : Polynomial K) ∈ monomial_adjoin_subalgebra Y := by
  have h : Polynomial.monomial 1 (Y.x 0) ∈ monomial_adjoin_subalgebra Y := Algebra.subset_adjoin ⟨0, rfl⟩
  rwa [Y.x_zero, Polynomial.monomial_one_one_eq_X] at h

private theorem monomial_coeff_in_subalgebra {p : Polynomial K} (hp : p ∈ monomial_adjoin_subalgebra Y)
    (d : ℕ) : Polynomial.monomial d (p.coeff d) ∈ monomial_adjoin_subalgebra Y := by
  induction hp using Algebra.adjoin_induction generalizing d with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      simpa [Polynomial.algebraMap_apply] using (monomial_adjoin_subalgebra Y).algebraMap_mem c
    · simp
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add, map_add]
    exact add_mem (hp d) (hq d)
  | mul p q _ _ hp hq =>
    rw [Polynomial.coeff_mul, map_sum]
    refine sum_mem fun x hx => ?_
    obtain ⟨i, j⟩ := x
    have hx' : i + j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    subst hx'
    rw [← Polynomial.monomial_mul_monomial]
    exact mul_mem (hp i) (hq j)

private theorem constant_coeff_in_base_range {p : Polynomial K} (hp : p ∈ monomial_adjoin_subalgebra Y) :
    p.coeff 0 ∈ (algebraMap k K).range := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
    exact ⟨c, rfl⟩
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add]
    exact add_mem hp hq
  | mul p q _ _ hp hq =>
    rw [Polynomial.mul_coeff_zero]
    exact mul_mem hp hq

private theorem adjoin_element_has_monomial_lift {r : K}
    (hr : r ∈ Algebra.adjoin k (Set.range Y.x)) :
    ∃ D, Polynomial.monomial D r ∈ monomial_adjoin_subalgebra Y := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    have := (monomial_adjoin_subalgebra Y).algebraMap_mem c
    rwa [Polynomial.algebraMap_apply, ← Polynomial.monomial_zero_left] at this
  | add p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨D₁ + D₂, ?_⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (polynomial_X_in_subalgebra Y) _)
    · rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (polynomial_X_in_subalgebra Y) _)
  | mul p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    exact ⟨D₁ + D₂, by rw [← Polynomial.monomial_mul_monomial]; exact mul_mem h₁ h₂⟩

private instance degree_components_graded_monoid : SetLike.GradedMonoid (degree_d_component Y) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    rintro m n p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change _ = (p : Polynomial K) * (q : Polynomial K)
    have ha' : Polynomial.monomial m a = (p : Polynomial K) := ha
    have hb' : Polynomial.monomial n b = (q : Polynomial K) := hb
    simp only [LinearMap.restrictScalars_apply]
    rw [← ha', ← hb', Polynomial.monomial_mul_monomial]

private theorem graded_component_coeff_vanishing {n : ℕ} {p : monomial_adjoin_subalgebra Y}
    (hp : p ∈ degree_d_component Y n) {i : ℕ} (hi : i ≠ n) : (p : Polynomial K).coeff i = 0 := by
  obtain ⟨c, hc⟩ := hp
  have hc' : Polynomial.monomial n c = (p : Polynomial K) := hc
  rw [← hc', Polynomial.coeff_monomial]
  simp [Ne.symm hi]

private theorem graded_family_iSup_indep : iSupIndep (degree_d_component Y) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have existence_of_differentiable_determinant_function : (⨆ (j : ℕ) (_ : j ≠ n), degree_d_component Y j) ≤
      LinearMap.ker ((Polynomial.lcoeff K n).restrictScalars k ∘ₗ (monomial_adjoin_subalgebra Y).val.toLinearMap) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    simpa [LinearMap.mem_ker] using graded_component_coeff_vanishing Y hx (Ne.symm hj)
  have hpn : (p : Polynomial K).coeff n = 0 := by
    simpa [LinearMap.mem_ker] using existence_of_differentiable_determinant_function hp'
  have hp0 : (p : Polynomial K) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using graded_component_coeff_vanishing Y hp hi
  exact Subtype.ext (by simpa using hp0)

private theorem graded_family_sup_is_top : (⨆ n : ℕ, degree_d_component Y n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hsum : p = ∑ i ∈ (p : Polynomial K).support,
      (⟨Polynomial.monomial i ((p : Polynomial K).coeff i),
        monomial_coeff_in_subalgebra Y p.2 i⟩ : monomial_adjoin_subalgebra Y) :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

private theorem graded_family_is_internal : DirectSum.IsInternal (degree_d_component Y) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (degree_d_component Y)).2
    ⟨graded_family_iSup_indep Y, graded_family_sup_is_top Y⟩

private noncomputable instance graded_algebra_instance : GradedAlgebra (degree_d_component Y) where
  __ := degree_components_graded_monoid Y
  decompose' := (Equiv.ofBijective _ (graded_family_is_internal Y)).symm
  left_inv := (Equiv.ofBijective _ (graded_family_is_internal Y)).apply_symm_apply
  right_inv := (Equiv.ofBijective _ (graded_family_is_internal Y)).symm_apply_apply

end h_section

private theorem existence_of_graded_finite_type_embedding (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : presentation_data_descent_data_frobenius_lifting k K) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
      (_ : GradedAlgebra 𝒜), Algebra.FiniteType (𝒜 0) A ∧
      Function.Bijective (algebraMap k (𝒜 0)) ∧ (∃ t ∈ 𝒜 1, t ≠ 0) ∧
      ∃ φ : A →ₐ[k] Polynomial K, Function.Injective φ ∧
        (∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) ∧
        ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
          y = (φ a).coeff d / (φ s).coeff d := by
  classical
  have hcoe : ∀ c : k, ((algebraMap k (degree_d_component Y 0) c : monomial_adjoin_subalgebra Y) : Polynomial K) =
      Polynomial.C (algebraMap k K c) := fun c => rfl
  have hfg : (monomial_adjoin_subalgebra Y).FG := ⟨Finset.univ.image fun i => Polynomial.monomial 1 (Y.x i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have hft : Algebra.FiniteType k (monomial_adjoin_subalgebra Y) := (Subalgebra.fg_iff_finiteType _).mp hfg
  have h_aux_3 : IsScalarTower k (degree_d_component Y 0) (monomial_adjoin_subalgebra Y) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  have hX1 : (⟨Polynomial.X, polynomial_X_in_subalgebra Y⟩ : monomial_adjoin_subalgebra Y) ∈ degree_d_component Y 1 :=
    ⟨1, by simp [Polynomial.monomial_one_one_eq_X]⟩
  refine ⟨monomial_adjoin_subalgebra Y, inferInstance, inferInstance, inferInstance, degree_d_component Y,
    graded_algebra_instance Y, ?_, ⟨fun a b h => (algebraMap k K).injective (Polynomial.C_injective (by
      rw [← hcoe, ← hcoe, h])), ?_⟩,
    ⟨⟨Polynomial.X, polynomial_X_in_subalgebra Y⟩, hX1, fun h => Polynomial.X_ne_zero (congrArg Subtype.val h)⟩,
    (monomial_adjoin_subalgebra Y).val, Subtype.val_injective, ?_, ?_⟩
  · exact Algebra.FiniteType.of_restrictScalars_finiteType k (degree_d_component Y 0) (monomial_adjoin_subalgebra Y)
  · rintro ⟨p, c, hc⟩
    have hc' : Polynomial.monomial 0 c = (p : Polynomial K) := hc
    have h0 : (p : Polynomial K).coeff 0 ∈ (algebraMap k K).range :=
      constant_coeff_in_base_range Y p.2
    obtain ⟨c₀, hc₀⟩ := h0
    refine ⟨c₀, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hc'] at hc₀ ⊢
    simp only [Polynomial.coeff_monomial] at hc₀
    simp only [ite_true] at hc₀
    rw [hcoe, hc₀, Polynomial.monomial_zero_left]
  · rintro d a ⟨c, hc⟩
    exact ⟨c, (hc : Polynomial.monomial d c = (a : Polynomial K)).symm⟩
  · intro y
    have hy : y ∈ IntermediateField.adjoin k (Set.range Y.x) := by
      rw [Y.adjoin_eq_top_3]
      trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    by_cases hs0 : s = 0
    · refine ⟨0, 0, zero_mem _, 1, SetLike.one_mem_graded (degree_d_component Y), ?_, ?_⟩
      · simp
      · simp [hs0]
    obtain ⟨D₁, h₁⟩ := adjoin_element_has_monomial_lift Y hr
    obtain ⟨D₂, h₂⟩ := adjoin_element_has_monomial_lift Y hs
    have h₁' : Polynomial.monomial (D₁ + D₂) r ∈ monomial_adjoin_subalgebra Y := by
      rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (polynomial_X_in_subalgebra Y) _)
    have h₂' : Polynomial.monomial (D₁ + D₂) s ∈ monomial_adjoin_subalgebra Y := by
      rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (polynomial_X_in_subalgebra Y) _)
    refine ⟨D₁ + D₂, ⟨_, h₁'⟩, ⟨r, rfl⟩, ⟨_, h₂'⟩, ⟨s, rfl⟩, ?_, ?_⟩
    · simpa using hs0
    · simp


theorem existence_of_proper_integral_scheme (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : presentation_data_descent_data_frobenius_lifting k K) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (_ : IsIntegral X), IsProper f ∧
      letI := function_field_algebra_instance f; Nonempty (X.functionField ≃ₐ[k] K) := by
  obtain ⟨A, _, _, _, 𝒜, _, hft, h0, ⟨t, ht, height_of_finite_family_nonneg⟩, φ, hφ, total_coeff_degree, hgen⟩ :=
    existence_of_graded_finite_type_embedding k K Y
  have := proj_is_integral A 𝒜 t ht height_of_finite_family_nonneg
  let e : k ≃+* 𝒜 0 := RingEquiv.ofBijective (algebraMap k (𝒜 0)) h0
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    have : CommRingCat.ofHom (algebraMap k (𝒜 0)) = e.toCommRingCatIso.hom := rfl
    rw [this]
    infer_instance
  exact ⟨Proj 𝒜, Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))),
    inferInstance, inferInstance, proj_integral_is_affine k A K 𝒜 φ hφ total_coeff_degree hgen⟩

end bounded_height_framework.V.extended_scheme_height_properties

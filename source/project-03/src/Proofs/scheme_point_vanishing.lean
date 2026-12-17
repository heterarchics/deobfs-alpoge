module
public import Proofs.scheme_transcendence_degree
public import Proofs.poly_zero_set_measure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Filter Topology MeasureTheory MvPolynomial CategoryTheory AlgebraicGeometry Module
open TensorProduct

private lemma mv_polynomial_vanishes_on_open_implies_zero {g : ℕ} {P : MvPolynomial (Fin g) ℂ}
    {w : Fin g → ℂ} (h : ∀ᶠ v in 𝓝 w, eval v P = 0) : P = 0 := by
  by_contra hP
  have hpos : 0 < volume {v : Fin g → ℂ | eval v P = 0} := Measure.measure_pos_of_mem_nhds _ h
  exact hpos.ne' (zero_set_of_nonzero_polynomial_has_measure_zero g P hP)

private lemma algebraic_eval_vanishes_on_open_implies_zero {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (ev : (Fin g → ℂ) → R →ₐ[ℂ] ℂ) (y : Fin g → R) (z₀ : Fin g → ℂ)
    (L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
    (hy : HasStrictFDerivAt (fun z i => ev z (y i)) (L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) z₀)
    (P : MvPolynomial (Fin g) ℂ) (hP : ∀ᶠ z in 𝓝 z₀, ev z (aeval y P) = 0) : P = 0 := by
  apply mv_polynomial_vanishes_on_open_implies_zero (w := fun i => ev z₀ (y i))
  rw [← hy.map_nhds_eq_of_equiv, Filter.eventually_map]
  filter_upwards [hP] with z hz
  rwa [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval] at hz

private theorem vanishing_on_nhds_implies_zero {g : ℕ} {R : Type} [CommRing R] [IsDomain R]
    [Algebra ℂ R] (pred_trace : Algebra.trdeg ℂ R ≤ g) (ev : (Fin g → ℂ) → R →ₐ[ℂ] ℂ) (y : Fin g → R)
    (z₀ : Fin g → ℂ) (L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
    (hy : HasStrictFDerivAt (fun z i => ev z (y i)) (L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) z₀)
    (r : R) (hr : ∀ᶠ z in 𝓝 z₀, ev z r = 0) : r = 0 := by
  have hind : AlgebraicIndependent ℂ y := by
    rw [algebraicIndependent_iff]
    intro P hP
    exact algebraic_eval_vanishes_on_open_implies_zero ev y z₀ L hy P
      (Filter.Eventually.of_forall fun z => by rw [hP, map_zero])
  have hbasis : IsTranscendenceBasis ℂ y :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using pred_trace)
  have := hbasis.isAlgebraic
  by_contra hr0
  have kernel_nonzero := Ideal.under_ne_bot_of_algebraic_mem (R := Algebra.adjoin ℂ (Set.range y))
    (I := Ideal.span {r}) hr0 (Ideal.subset_span rfl) (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hs)
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin g) ℂ, aeval y P = (s : R) := by
    have hmem : (s : R) ∈ (aeval (R := ℂ) y).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact s.2
    exact hmem
  have hP0 : P = 0 := by
    refine algebraic_eval_vanishes_on_open_implies_zero ev y z₀ L hy P ?_
    filter_upwards [hr] with z hz
    rw [hP, show (s : R) = algebraMap _ R s from rfl, ← ht, map_mul, hz, mul_zero]
  apply hs0
  apply Subtype.ext
  rw [← hP, hP0, map_zero]
  rfl

private def scheme_point_ring_homomorphism {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (W : Y.Opens)
    (h : ⊤ ≤ P ⁻¹ᵁ W) : Γ(Y, W) →+* R :=
  (P.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma scheme_point_ring_hom_agrees_with_germ {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (W : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, W)) :
    scheme_point_ring_homomorphism P W h s = geometrically_integral_proper_over_spec.evaluate_section P W s := by
  simp [scheme_point_ring_homomorphism, geometrically_integral_proper_over_spec.evaluate_section, h]

private lemma algebra_map_sends_to_sigma {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ}
    (P : A.morphism_group σ) (W : A.toOver.left.Opens) (h : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (a : F) :
    scheme_point_ring_homomorphism (Additive.toMul P).left W h (@algebraMap F _ _ _ (A.scheme_global_sections_algebra W) a) =
      σ a := by
  have hw : (Additive.toMul P).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul P)
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
      A.toOver.left.presheaf.map (homOfLE le_top).op ≫ (Additive.toMul P).left.appLE W ⊤ h ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    have e : A.toOver.hom.appTop ≫ A.toOver.left.presheaf.map (homOfLE le_top).op ≫
        (Additive.toMul P).left.appLE W ⊤ h = (Spec.map (CommRingCat.ofHom σ)).appTop := by
      rw [← hw, Scheme.Hom.map_appLE, Scheme.Hom.comp_appTop, Scheme.Hom.appTop,
        Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE (U := ⊤)]
      rfl
    rw [reassoc_of% e, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f.hom a) key

private def function_field_linear_map {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) (W : A.toOver.left.Opens)
    [Nonempty W] :
    letI := A.scheme_global_sections_algebra W
    Γ(A.toOver.left, W) →ₗ[F] A.functionField_abelian_scheme_morphisms :=
  letI := A.scheme_global_sections_algebra W
  { toFun := (A.toOver.left.germToFunctionField W).hom
    map_add' := map_add _
    map_smul' := fun a s => by
      rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
      congr 1
      change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
        A.toOver.left.presheaf.map (homOfLE le_top).op ≫
          A.toOver.left.germToFunctionField W).hom a = _
      rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rfl }

private lemma linear_independence_preserved_under_base_change_gaussian_theta_transformations {F K B : Type} [Field F] [Field K] [Algebra F K]
    [CommRing B] [Algebra F B] {n : ℕ} {s : Fin n → B} (hs : LinearIndependent F s) :
    LinearIndependent K (fun k => (1 : K) ⊗ₜ[F] s k) := by
  have hs' : LinearIndepOn F id (Set.range s) := (linearIndepOn_id_range_iff hs.injective).mpr hs
  let b := Basis.extend hs'
  have hb := (Algebra.TensorProduct.basis K b).linearIndependent
  let e : Fin n → hs'.extend (Set.subset_univ _) :=
    fun k => ⟨s k, Basis.subset_extend hs' ⟨k, rfl⟩⟩
  have he : Function.Injective e := fun i j hij => hs.injective (congrArg Subtype.val hij)
  convert hb.comp e he using 1
  ext k
  simp [e, b, Algebra.TensorProduct.basis_apply, Basis.coe_extend]

private def alg_hom_from_section_extension {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} (P : A.morphism_group σ)
    (W : A.toOver.left.Opens) (h : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) :
    letI := σ.toAlgebra
    letI := A.scheme_global_sections_algebra W
    ℂ ⊗[F] Γ(A.toOver.left, W) →ₐ[ℂ] ℂ :=
  letI := σ.toAlgebra
  letI := A.scheme_global_sections_algebra W
  Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ)
    { scheme_point_ring_homomorphism (Additive.toMul P).left W h with
      commutes' := algebra_map_sends_to_sigma A P W h }
    (fun _ _ => Commute.all _ _)

theorem degree_trivialization_implies_linear_independence : degree_trivialization_implication := by
  intro h_abs_bound_2 h2b c_lt_two_pow
  classical
  intro F _ A σ U t u N M hM hu hN W hW applied V hVo hVn hVW n c s hs hc
  let := σ.toAlgebra
  let := A.scheme_global_sections_algebra W
  have := hW
  have := h_abs_bound_2 F A σ W hW applied
  obtain ⟨z₀, hz₀⟩ := hVn
  have hV : V ∈ 𝓝 z₀ := hVo.mem_nhds hz₀
  obtain ⟨y, L, hy⟩ := c_lt_two_pow F A σ U t u N M hM hu hN W hW applied z₀
    (Filter.mem_of_superset hV hVW)
  let ev : (Fin A.dim → ℂ) → (ℂ ⊗[F] Γ(A.toOver.left, W)) →ₐ[ℂ] ℂ := fun z =>
    if hz : ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W then
      alg_hom_from_section_extension A (A.scaled_period_map u N M z) W hz
    else alg_hom_from_section_extension A (A.scaled_period_map u N M z₀) W (hVW z₀ hz₀)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z ∈ V, ∀ (x : ℂ) (b : Γ(A.toOver.left, W)), ev z (x ⊗ₜ b) =
      x * geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W b := by
    intro z hz x b
    simp only [ev, hVW z hz, ↓reduceDIte, alg_hom_from_section_extension, Algebra.TensorProduct.lift_tmul]
    rw [← scheme_point_ring_hom_agrees_with_germ _ _ (hVW z hz)]
    rfl
  have hr : ∑ k, c k ⊗ₜ[F] s k = 0 := by
    refine vanishing_on_nhds_implies_zero (h2b F A σ W hW applied) ev (fun i => 1 ⊗ₜ y i) z₀ L
      ?_ _ ?_
    · refine hy.congr_of_eventuallyEq ?_
      filter_upwards [hV] with z hz
      funext i
      rw [homogeneous_form_eval_diophantine_approximation_main_2 z hz, one_mul]
    · filter_upwards [hV] with z hz
      rw [map_sum]
      simp only [homogeneous_form_eval_diophantine_approximation_main_2 z hz]
      exact hc z hz
  have hind : LinearIndependent ℂ (fun k => (1 : ℂ) ⊗ₜ[F] s k) :=
    linear_independence_preserved_under_base_change_gaussian_theta_transformations (LinearIndependent.of_comp (function_field_linear_map A W) hs)
  refine Fintype.linearIndependent_iff.mp hind c ?_
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hr

end bounded_height_framework.gaussian_theta_transformations

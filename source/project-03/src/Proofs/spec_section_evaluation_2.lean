module
public import Proofs.density_approximation_uniqueness

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Opposite

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F]

private def spec_ring_hom {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    evaluate_section P U s = spec_ring_hom P U hP s := by
  simp only [evaluate_section, hP, ↓reduceDIte]
  rfl

private lemma restriction_compat {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    evaluate_section P W (Y.presheaf.map (homOfLE hWU).op s) = evaluate_section P U s := by
  rw [evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms P W hW, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [spec_ring_hom, ← hc]
  rfl

private def constant_section_from_field_element (A : geometrically_integral_proper_over_spec F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma germ_of_constant_section_is_algebra_map (A : geometrically_integral_proper_over_spec F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (constant_section_from_field_element A W a) =
      algebraMap F A.functionField_abelian_scheme_morphisms a := by
  rw [constant_section_from_field_element, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma eval_constant_section_gives_sigma (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ}
    (P : spec_over_point σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : evaluate_section P.left W (constant_section_from_field_element A W a) = σ a := by
  rw [constant_section_from_field_element, restriction_compat _ _ hW, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ ⊤ le_top]
  have hw := Over.w P
  simp only [spec_ring_hom, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma finite_inf_preimage_top {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma germ_restriction_independent_of_open (A : geometrically_integral_proper_over_spec F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma eval_linear_combination_of_sections (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {m : ℕ}
    (Q : spec_over_point σ ⟶ A.toOver) {f : A.functionField_abelian_scheme_morphisms} {e : Fin m → A.functionField_abelian_scheme_morphisms}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField_abelian_scheme_morphisms (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {ad_invariant_set : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (ad_invariant_set k)] {d_tau_bound_inequality : ∀ k, Γ(A.toOver.left, ad_invariant_set k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (ad_invariant_set k) (d_tau_bound_inequality k) = e k)
    (h_top_le_preimage : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ ad_invariant_set k) :
    evaluate_section Q.left U s = ∑ k, σ (a k) * evaluate_section Q.left (ad_invariant_set k) (d_tau_bound_inequality k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf ad_invariant_set
  have hWU : W ≤ U := inf_le_left
  have monic_mapped : ∀ k, W ≤ ad_invariant_set k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (finite_inf_preimage_top _ _ _ fun k _ => h_top_le_preimage k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, constant_section_from_field_element A W (a k) * A.toOver.left.presheaf.map (homOfLE (monic_mapped k)).op (d_tau_bound_inequality k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, germ_restriction_independent_of_open, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, germ_of_constant_section_is_algebra_map, germ_restriction_independent_of_open, hss]
  have boolean_component_weight := congrArg (spec_ring_hom Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at boolean_component_weight
  rw [← restriction_compat Q.left hWU hQW, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms Q.left W hQW, boolean_component_weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ _ hQW, ← evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ _ hQW,
    restriction_compat _ _ hQW, eval_constant_section_gives_sigma _ _ _ hQW]

private lemma analytic_linear_combination_identity (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.morphism_group σ) {V : Set (Fin n → ℂ)} {f : A.functionField_abelian_scheme_morphisms}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.functionField_abelian_scheme_morphisms} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.functionField_abelian_scheme_morphisms (a k) * e k)
    (partial_sum_of_derivative_norms : A.function_field_local_representability ψ f h V) (matrix_degree_bounds_and_growth : ∀ k, A.function_field_local_representability ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, integrality_under_hasse_derivative_property⟩ := partial_sum_of_derivative_norms
  choose ad_invariant_set hUs d_tau_bound_inequality hss ad_invariant_extra using matrix_degree_bounds_and_growth
  rw [(integrality_under_hasse_derivative_property z hz).2]
  simp only [fun k => (ad_invariant_extra k z hz).2]
  exact eval_linear_combination_of_sections A (Additive.toMul (ψ z)) a hf hs (integrality_under_hasse_derivative_property z hz).1 hss
    fun k => (ad_invariant_extra k z hz).1

end geometrically_integral_proper_over_spec

open geometrically_integral_proper_over_spec

private lemma independence_of_complex_embeddings (hI : function_independence_vanishing) (F : Type)
    [Field F] (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.morphism_group σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : holomorphic_frame_condition t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField_abelian_scheme_morphisms) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV kernel_nonzero hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV kernel_nonzero hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.functionField_abelian_scheme_morphisms (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := analytic_linear_combination_identity A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV kernel_nonzero hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem function_independence_implies_coefficient_independence_gaussian_theta_transformations_3 : function_independence_implies_coefficient_independence_gaussian_theta_transformations_2 :=
  fun hI F _ A σ U t u N M hM hu hN => independence_of_complex_embeddings hI F A σ U t u N M hM hu hN

end bounded_height_framework.gaussian_theta_transformations

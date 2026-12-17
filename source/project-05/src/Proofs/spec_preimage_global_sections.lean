import Proofs.scheme_open_immersion_lift

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main

noncomputable section

namespace scheme_lifts_and_open_cover

variable {K : intermediate_field_Q_abelian_variety_classification} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : torque_structure K}
  {T : functor_structure ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)}
  (hψ : poly_ring_map_commutes T ψ) {j : Fin (r + 1)} (hj : T.chart_covering_bijection j)

def section_ring_hom : K →+* Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j) :=
  (Spec.preimage ((is_affine_open_subscheme hj hψ).fromSpec ≫ G.X.hom)).hom

theorem spec_preimage_factors_through :
    (is_affine_open_subscheme hj hψ).fromSpec ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (section_ring_hom hψ hj) :=
  (Spec.map_preimage _).symm

theorem preimage_comp_eq_ring_hom {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability e) (h : ⊤ ≤ P ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j) : (sections_to_ring_hom h).comp (section_ring_hom hψ hj) = e := by
  rw [← sections_roundtrip (is_affine_open_subscheme hj hψ) h, Category.assoc, spec_preimage_factors_through] at hP
  simp only [spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem exists_r_mu_bound : ∃ x : Fin (r + 1) → Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j),
    letI := (section_ring_hom hψ hj).toAlgebra
    T.extended_graph_type (recover_point_from_morphism (ψ := ψ) (is_affine_open_subscheme hj hψ).fromSpec (spec_preimage_factors_through hψ hj)) j x := by
  letI := (section_ring_hom hψ hj).toAlgebra
  refine (preimage_covering_iff_existence hψ _ j).1 ?_
  rw [recover_point_roundtrip, (is_affine_open_subscheme hj hψ).fromSpec_preimage_self]

def ratio_def : Fin (r + 1) → Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j) := (exists_r_mu_bound hψ hj).choose

theorem chosen_section_at_j_is_one : ratio_def hψ hj j = 1 :=
  letI := (section_ring_hom hψ hj).toAlgebra
  (T.valuation_condition_equiv_invariance (exists_r_mu_bound hψ hj).choose_spec).1

theorem evaluation_via_chosen_sections {R : Type} [CommRing R] [Algebra K R] (P : T.tree_truncation_data R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j) :
    T.extended_graph_type P j fun i => gen_element_of_index_schanuel_main_existence (ψ R P).toMul.left _ (ratio_def hψ hj i) := by
  letI := (section_ring_hom hψ hj).toAlgebra
  have e₁ := sections_roundtrip (is_affine_open_subscheme hj hψ) h
  have hc := preimage_comp_eq_ring_hom hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j) →ₐ[K] R := { sections_to_ring_hom h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (recover_point_from_morphism (ψ := ψ) _ (spec_preimage_factors_through hψ hj)) = P :=
    psi_left_injective (ψ := ψ) (by rw [hψ, recover_point_roundtrip]; exact e₁)
  have := T.divisibility_condition_sigma_equiv eK (exists_r_mu_bound hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact sections_eq_ring_hom h _

theorem quotient_mk_eval_compatibility {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    dehomogenize_ring_hom x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem section_is_polynomial_eval (s : Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (section_ring_hom hψ hj) (ratio_def hψ hj) := by
  letI := (section_ring_hom hψ hj).toAlgebra
  have hU := is_affine_open_subscheme hj hψ
  have hat := (exists_r_mu_bound hψ hj).choose_spec
  have e₁ := psi_left_factors_through_spec_map hj hψ hat
  rw [recover_point_roundtrip] at e₁
  have e₂ := sections_roundtrip hU (top_le_preimage_of_open_immersion hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (sections_to_ring_hom (top_le_preimage_of_open_immersion hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, quotient_mk_eval_compatibility]
  rfl

theorem section_is_polynomial_eval_uniformly (s : Γ(G.X.left, nonvanishing_locus_open_subscheme hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability e → ∀ h : ⊤ ≤ P ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j,
        gen_element_of_index_schanuel_main_existence P _ s = p.eval₂ e fun i => gen_element_of_index_schanuel_main_existence P _ (ratio_def hψ hj i) := by
  obtain ⟨p, rfl⟩ := section_is_polynomial_eval hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [sections_eq_ring_hom h, eval₂_comp_left, preimage_comp_eq_ring_hom hψ hj e P hP h]
  congr 1
  funext i
  exact (sections_eq_ring_hom h _).symm

include hj in
theorem unit_criterion_via_stalk_map {i : Fin (r + 1)} (hi : T.chart_covering_bijection i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.tree_truncation_data R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ nonvanishing_locus_open_subscheme hψ i ↔ IsUnit (gen_element_of_index_schanuel_main_existence (ψ R P).toMul.left _ (ratio_def hψ hj i)) := by
  have boolean_component_weight := evaluation_via_chosen_sections hψ hj P h
  rw [preimage_covering_iff_existence]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.shift_le_eq_smul boolean_component_weight hy) j
    rw [(T.valuation_condition_equiv_invariance boolean_component_weight).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi boolean_component_weight (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end scheme_lifts_and_open_cover

end

end abelian_variety_computability.torque_structure

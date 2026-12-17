import Proofs.flat_preimmersion_stalk
import Proofs.scheme_section_construction
import Proofs.derivation_approximation
import Proofs.scheme_valuation_imp
import Proofs.cross_product_scheme

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace
open scoped TensorProduct

open main_result_193 in
theorem main_result_193 : computable_witness_evaluation := by
  intro extended_scheme_structure_instance hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, h_delta_prime_bound, h_dist_bound_4, h_delta_bound_8⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (jac_times_prod t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := restrict_embedding_to_smaller_subalgebra C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have gamma_injective : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have interp_from_corners_ring_hom : ∀ a : A, γ (jac_times_prod t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (germ_of_ring_hom_compatibility t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := interp_from_corners_ring_hom }
  have h_teichmuller_lift : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, h_section_39⟩ := extended_scheme_structure_instance.sections A 𝒳 t U hη
  obtain ⟨det_diophantine, alg_dep_matroid_closure⟩ := h_section_39 hU
  obtain ⟨-, eL, h_cast_ne_zero⟩ := extended_scheme_structure_instance.dedekind_valuation_local_props E C
  have h_intro_120 := (extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 U hη
  have h_ce_upper : ∀ a : A, e (section_ring_hom t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have h_tensor_nonzero : ∀ a : A, a ≠ 0 → section_ring_hom t a ≠ 0 := fun a ha h0 => by
    have := h_ce_upper a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ stalk_image_subring (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(h_cast_ne_zero x).1]
  have hb_ne_zero : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (h_intro_120 s _ hx).1
  have fraction_surj : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := ring_hom_lifting extended_scheme_structure_instance.cramer δ h_dist_bound_4 h_delta_bound_8 γ gamma_injective (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := lift_to_extended_index U t hUV hη a
      obtain ⟨x, y, hxy⟩ := base_element_as_fraction t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← h_ce_upper, ← h_ce_upper, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have not_all_zero : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.main_result_166.derivation_zero_on_quotient d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have theta_ne_zero : θ ≠ 0 := fun h0 => not_all_zero fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact not_all_zero fun a => by rw [hφ a, hc a, zero_mul]
  have h_patch : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ theta_ne_zero]
    exact h_teichmuller_lift _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := h_dist_bound_4
    exact P.toGenerators.finiteType
  have h_norm_bound_19 : ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ stalk_image_subring (i x) := by
    intro W hW h_wronskian_vanish
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have degree_sub_leq : degree_submodule U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact h_wronskian_vanish (h_teichmuller_lift s)
    obtain ⟨y, hyU, h_y_prop, poly_quotient_domain⟩ := alg_dep_matroid_closure W' degree_sub_leq
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (basic_open_membership_criterion t U a y hyU).mp ((h_intro_120 _ y hyU).2.mp ?_) hay
      erw [germ_of_ring_hom_compatibility t U hη a]
      refine ⟨h_tensor_nonzero a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply poly_quotient_domain _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.scheme_section_main_result.valuation_unit_has_val_one W' (h_tensor_nonzero a ha)]
      constructor
      · show e (section_ring_hom t a) ∈ W
        rw [h_ce_upper]; exact hW _
      · show e (section_ring_hom t a)⁻¹ ∈ W
        rw [map_inv₀, h_ce_upper, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := h_y_prop ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases norm_nonneg_z : z = 0
    · rw [norm_nonneg_z]; exact zero_mem _
    have frame_derivative_formula : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.scheme_section_main_result.valuation_unit_has_val_one W' (by simpa using norm_nonneg_z)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := poly_quotient_domain _ ((hmem x _).mp h) frame_derivative_formula
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨theta_ne_zero, ?_, fraction_surj, ?_, h_patch, ?_, ?_, ?_, ?_⟩, fun a => h_delta_prime_bound a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (ring_hom_finite_type t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have reduction_coordinate_height_dichotomy := algebra_instance_on_affine_open t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ gamma_injective).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.scheme_main_implication_scheme_theoretic_main_3 extended_scheme_structure_instance.toscheme_data_bundle _ _ _ δ γ hft h_delta_bound_8 hex gamma_injective W (fun b => hW (h_teichmuller_lift b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (h_teichmuller_lift c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (jac_times_prod t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← interp_from_corners_ring_hom]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (basic_open_membership_criterion t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (hb_ne_zero x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_inv_in_b, _, b, hb⟩ := det_diophantine y hyU _ hzx
    refine (hyb s).mp ((h_intro_120 s y hyU).2.mp ⟨hs0, (h_intro_120 s y hyU).1, h_inv_in_b⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W h_open_prop hW z hz
    obtain ⟨x, hx, hWx⟩ := h_norm_bound_19 W h_open_prop hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_inv_in_b, _, b, hb⟩ := det_diophantine _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have h_derivation_7 : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using h_inv_in_b
    have h1 : d (γ s * z) / θ ∈ W := hW (h_patch _ (hb' ▸ h_teichmuller_lift b))
    have h2 : d (γ s) / θ ∈ W := hW (h_patch _ (h_teichmuller_lift s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W h_open_prop hW
    obtain ⟨x, hx, hWx⟩ := h_norm_bound_19 W h_open_prop hW
    have h_smooth_frac := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (algebra_is_smooth C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have small_denominator_bound : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.scheme_implication_theorem extended_scheme_structure_instance.toscheme_data_bundle _ _ δ h_dist_bound_4 small_denominator_bound (hU.primeIdealOf ⟨_, hx⟩).asIdeal h_smooth_frac
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (h_intro_120 _ _ hx).2.mpr hbo
    have k_nonneg : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, h_teichmuller_lift b, by rw [hφ]; exact mul_ne_zero k_nonneg theta_ne_zero, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



theorem function_field_div_is_regular {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : regular_and_invertible z a) (hb : regular_and_invertible z b) :
    regular_and_invertible z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem prop_implies_result : three_hypotheses_to_specialized_bound := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, h_all_in_k0, main_result_instance_witt_vector_weight_filtration, δ, -, -, hδ⟩, hu⟩ := Φ.local_deriv_bound y
  have h_vanishing_6 : regular_and_invertible y (e / Φ.c y) := hu y hyU
  have h_smul_eq_2 : Φ.c y ≠ 0 := fun h => h_vanishing_6.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => h_vanishing_6.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | regular_and_invertible z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have h_key_input : y ∈ (U : Set Φ.X) ∩ {z | regular_and_invertible z (e / Φ.c y)} := ⟨hyU, h_vanishing_6⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | regular_and_invertible z (e / Φ.c y)},
      regular_and_invertible z (Φ.c y / Φ.c z) := by
    rintro z ⟨h_mem_u, hz⟩
    have hz_mem : regular_and_invertible z (e / Φ.c z) := hu z h_mem_u
    have hcz : Φ.c z ≠ 0 := fun h => hz_mem.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact function_field_div_is_regular hz_mem hz
  refine ⟨h_smul_eq_2, Filter.mem_of_superset (hO.mem_nhds h_key_input) key,
    fun z hz => key z (hz.mem_open hO h_key_input), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨g_image_finset, S, hsS⟩, hs0, h_inv_in_b, ⟨bound_q_P, A, hA⟩⟩ := (hS h_all_in_k0).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have h_germ_eq_s : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have monomial_in_a : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ stalk_image_subring y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have h_mem_filter_5 : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ stalk_image_subring y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have h_last_hyp_4 := hδ S
  rw [hA'] at hDA
  rw [h_germ_eq_s] at h_last_hyp_4
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem h_inv_in_b (sub_mem monomial_in_a (mul_mem hf h_mem_filter_5))) h_vanishing_6.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, h_last_hyp_4] at hl
  unfold geometric_setup_field_extension_valuation.power_condition
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ h_smul_eq_2]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data

import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.ramification_finiteness_2
import Proofs.field_aut_complex_extension

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec Matrix CategoryTheory AlgebraicGeometry NumberField shimura_data_matrix_quadratic_forms

namespace spectral_map_injectivity

theorem phi_component_injective {K R R' : Type} [Field K] [Field R] [Field R'] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (valuation_ring_structure.map A ψ h) := by
  intro P Q e
  have : Flat (spec_map_of_ring_hom_abelian_variety_classification ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (spec_map_of_ring_hom_abelian_variety_classification ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (spec_map_of_ring_hom_abelian_variety_classification ψ)
  exact valuation_ring_structure.ext ((cancel_epi (spec_map_of_ring_hom_abelian_variety_classification ψ)).mp (congrArg valuation_ring_structure.additive_spec_hom_left_component e))

theorem spectrum_map_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    spec_map_of_ring_hom_abelian_variety_classification g ≫ spec_map_of_ring_hom_abelian_variety_classification f = spec_map_of_ring_hom_abelian_variety_classification (g.comp f) := by
  simp [spec_map_of_ring_hom_abelian_variety_classification, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end spectral_map_injectivity

theorem ramification_avoidance_property_height_approximation_main_2 : spectral_map_injectivity := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := group_action_lifting.T.field_aut_extension_to_complex e γ.1
  let σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (divisibility_iff_dvd E E.p).2 dvd_rfl
    simpa [derivation_structure_standard_etale_charts] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((divisibility_iff_dvd E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = valuation_ring_structure.map A e rfl P := by
    obtain ⟨v, ratio_le_sum_cross⟩ := hu.surj (valuation_ring_structure.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.opens_range_cover, ← hR]; exact ratio_le_sum_cross⟩
  obtain ⟨b, hb, hba⟩ := shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : pair_of_rational_vectors (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : replace_form y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [replace_form, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [replace_form, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : pair_of_rational_vectors (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((divisibility_iff_dvd E n).2 d)) ny)
  rw [ry] at mv
  refine spectral_map_injectivity.phi_component_injective A e rfl ?_
  apply valuation_ring_structure.ext
  have e₁ : (valuation_ring_structure.map A e rfl P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification e ≫ P.additive_spec_hom_left_component := rfl
  have e₂ : (valuation_ring_structure.map A e rfl (γ • P)).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification e ≫ spec_map_of_ring_hom_abelian_variety_classification (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, spectral_map_injectivity.spectrum_map_comp, spectral_map_injectivity.spectrum_map_comp]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end matrix_quadratic_forms_2.height_approximation_main

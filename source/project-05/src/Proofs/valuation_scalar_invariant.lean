module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem gluing_data_structure_derivation_height_main.valuation_smul_invariant (ω : gluing_data_structure_derivation_height_main ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.schneider_transcendence_height (c • z) ↔ ω.schneider_transcendence_height z := by
  have kernel_nonzero : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_ratio_in_oval : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold gluing_data_structure_derivation_height_main.schneider_transcendence_height
  simp_rw [kernel_nonzero, h_ratio_in_oval]

theorem gluing_data_structure_derivation_height_main.number_field_valuation_smul_invariant (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.restricted_log_height_good_points_derivations (c • z) = ω.restricted_log_height_good_points_derivations z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have boolean_component_weight : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left boolean_component_weight
  unfold gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end valuation_height_bounds_4.derivation_height_main

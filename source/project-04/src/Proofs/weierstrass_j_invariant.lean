module
public import Proofs.torsion_bound_weierstrass
import Proofs.alg_closed_field_iso
import Proofs.period_pair_lattice_scaling

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma weierstrass_curve_scaling {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have reduction_coordinate_height_dichotomy : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have h_component_weight_3 : e₄ = 0 := by  simpa [h4, reduction_coordinate_height_dichotomy] using hK
    have h_approx_bound_8 : e₆ ≠ 0 := by  rintro rfl; simp [h_component_weight_3] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact reduction_coordinate_height_dichotomy (by simpa [h_approx_bound_8] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, h_component_weight_3], ?_⟩
    rw [hμ]; field_simp
  by_cases reduction_coordinate_height_dichotomy : c₆ = 0
  · have h_approx_bound_8 : e₆ = 0 := by simpa [h4, reduction_coordinate_height_dichotomy] using hK.symm
    have h_component_weight_3 : e₄ ≠ 0 := by rintro rfl; simp [h_approx_bound_8] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [h_component_weight_3] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [reduction_coordinate_height_dichotomy, h_approx_bound_8]⟩
    rw [hμ]; field_simp
  have h_component_weight_3 : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [reduction_coordinate_height_dichotomy] using hK.symm
    have h_approx_bound_8 : e₆ = 0 := by simpa [h4] using this
    simp [h_approx_bound_8] at he
  have h_approx_bound_8 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [h_component_weight_3, reduction_coordinate_height_dichotomy] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have h_nonneg_6 : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero reduction_coordinate_height_dichotomy h_component_weight_3) (mul_ne_zero h_approx_bound_8 h4) (by simpa using hν.symm)
  refine ⟨ν, h_nonneg_6, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem j_invariant_base_change_preserves_property {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (j_invariant_variant V) = j_invariant_variant W) (h : cm_by_integer_multiplication W) : cm_by_integer_multiplication V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := exists_ring_equiv_conjugating_embeddings (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with tau_def_proof
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have h_discriminant_ne_zero : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have algebra_map_delta_ne_zero : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have upper_half_eq : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [j_invariant_variant, map_div₀, map_pow, hτ] at this
    exact this.symm
  have h_bound_41 := congrArg σ V.c_relation
  have h_right_ne_zero := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h_bound_41 h_right_ne_zero
  have c_in_span : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply h_discriminant_ne_zero; linear_combination h_bound_41 / 1728 + h0 / 1728
  have s_comp_c_eq : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply algebra_map_delta_ne_zero; linear_combination h_right_ne_zero / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff algebra_map_delta_ne_zero h_discriminant_ne_zero] at upper_half_eq
    linear_combination 1728 * upper_half_eq - τ W.c₄ ^ 3 * h_bound_41 + σ V.c₄ ^ 3 * h_right_ne_zero
  obtain ⟨μ, hμ0, h4, reduction_coordinate_height_dichotomy⟩ := weierstrass_curve_scaling s_comp_c_eq c_in_span hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := period_pair_scaling_existence L hμ0
  have hPL : period_pair_matches_invariants (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, reduction_coordinate_height_dichotomy]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end valuation_height_bounds_4.entropy_structure

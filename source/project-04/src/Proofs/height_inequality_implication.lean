module
public import Proofs.torsion_bound_weierstrass
public import Proofs.j_invariant_torsion_existence
public import Proofs.cyclotomic_height_bound
public import Proofs.lies_over_multiplicity
public import Proofs.local_height_bound
public import Proofs.height_extension_invariance

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module
open scoped Classical

theorem main_statement_implication_proof : main_statement_implication := by
  intro h_reg_cond L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo morphism_evaluation_at_points
  obtain ⟨N, A, r, b, β, n, m, R, hR, effective_transfer_hyp⟩ := h_reg_cond p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, h_card_le_2, hΔ, pow_j_le_w, h_tau0_nonneg, hκ',
    h_apply, hρ, h_delta_bound_4, hH, h_poly_identity, hle, h_result_13⟩ := main_existence_theorem_j_invariant_torsion ι hp τ j ξ hτ hR effective_transfer_hyp ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨cl_plus_aj_bound, hsize⟩ := main_height_bound_theorem_j_invariant_torsion ι hp τ j ξ hτ hζ h_card_le_2 hΔ P pow_j_le_w γ₀ h_tau0_nonneg κ' hκ' h_apply hR
    ψ rfl e hle H hH h_poly_identity h_result_13 ρ hρ h_delta_bound_4 Z g morphism_evaluation_at_points
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if lies_over_height_one w' w then g w * ramification_index_of_height_one (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (morphism_evaluation_at_points w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have h_intro_var_45 := height_bound_from_local_conditions_result M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) h_delta_bound_4 hS0 cl_plus_aj_bound hsize
  rw [height_invariant_under_extension, height_invariant_under_extension] at h_intro_var_45
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← sum_lies_over_degree_ratio (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact h_intro_var_45
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end valuation_height_bounds_4.entropy_structure

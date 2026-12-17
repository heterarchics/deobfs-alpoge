import Proofs.matrix_weighted_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g M : ℕ} {w w' : upper_triangle_function g → ℝ} {f f' : upper_triangle_function g → ℂ} {n n' a b c : ℤ} {F F' : upper_triangle_function g → triplet_structure g} {v : upper_triangle_function g}

namespace grid_pair

variable (tm : TM)
include tm

theorem fin_curry_equiv {D H Ψ : upper_triangle_function g → triplet_structure g} (hD : algebraic_structure_data_centralizer_adjoin_approximation (-15) 0 (-1) D) (hH : algebraic_structure_data_centralizer_adjoin_approximation (-14) (-1) (-1) H) (hΨ : algebraic_structure_data_centralizer_adjoin_approximation (-15) 0 0 Ψ) :
    (∀ v ∈ divisibility_structure g, (1 + D v).det ≠ 0) ∧ ∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => 4) fun v : upper_triangle_function g =>
      ((fromBlocks 1 (sym v) 0 1 : matrix_over g ℂ) * (fromBlocks 1 0 (H v) 1 : matrix_over g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : matrix_over g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : matrix_over g ℂ)) i j := by
  have N := (o_real_lower_bounds g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : algebraic_structure_data_centralizer_adjoin_approximation (-1) 0 0 D) i j
  have A' : algebraic_structure_data_centralizer_adjoin_approximation 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ q_nonneg g by linarith
  have τ : algebraic_structure_data_centralizer_adjoin_approximation 3 0 1 (sym (g := g)) := .approximate_function tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : algebraic_structure_data_centralizer_adjoin_approximation 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, sym_transpose_eq_self _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : algebraic_structure_data_centralizer_adjoin_approximation (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : algebraic_structure_data_centralizer_adjoin_approximation (-10) 0 0 _)
  have U : algebraic_structure_data_centralizer_adjoin_approximation (-10) 0 (-1) _ := τ.mul tm hH
  have H' : algebraic_structure_data_centralizer_adjoin_approximation (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : algebraic_structure_data_centralizer_adjoin_approximation 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : algebraic_structure_data_centralizer_adjoin_approximation 0 0 0 _ := (((τ.mul tm hD.T : algebraic_structure_data_centralizer_adjoin_approximation (-4) 0 0 _).sub_2 tm (hΨ.le tm) : algebraic_structure_data_centralizer_adjoin_approximation (-3) 0 0 _).sub_2 tm (U.mul tm σ) :
    algebraic_structure_data_centralizer_adjoin_approximation (-2) 0 0 _).add tm ((R.le tm : algebraic_structure_data_centralizer_adjoin_approximation (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : algebraic_structure_data_centralizer_adjoin_approximation 0 0 0 _ := H'.mul tm A'
  have c₄ : algebraic_structure_data_centralizer_adjoin_approximation 0 0 0 _ := (((hD.T.up' tm).le tm : algebraic_structure_data_centralizer_adjoin_approximation (-7) 0 0 _).sub_2 tm ((hH.mul tm σ : algebraic_structure_data_centralizer_adjoin_approximation (-9) (-1) 0 _).up' tm) :
    algebraic_structure_data_centralizer_adjoin_approximation (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ divisibility_structure g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v boolean_component_weight S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v boolean_component_weight))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v boolean_component_weight => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v boolean_component_weight (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : triplet_structure g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v boolean_component_weight => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v boolean_component_weight (_ + _), transpose_add, transpose_one]
    noncomm_ring

end grid_pair
end approximation_growth_bounds.P

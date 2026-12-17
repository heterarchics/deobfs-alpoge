module

public import Proofs.submodule_degree_bounds
public import Proofs.basis_functional_bound
public import Proofs.filtration_step_pairings
public import Proofs.step_sequence_approximation
public import Proofs.lattice_eval_orthogonal
public import Proofs.antitone_valuation_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations MeasureTheory

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem cardinal_sum_lower_bound (c : step_function_structure_matrix_step_filtration_foundations A.M) {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) (q : ℕ) {p : algebraic_closure_zmod P × algebraic_closure_zmod P}
    (hp : p ≠ 0) :
    c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - c.digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, integrated P c v q ≤ fin_sum_inclusion (filtration_from_basis P c p) (A.field_map P y) := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - if a < 0 then y.step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R)
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hy, step_integral_minimizer.bottom_valuation_zero])
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hy, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hD : Integrable fun a => (c.step a).digit_weighted_with_piecewise_gamma := step_approximation_integrability.integrable_cocycle c
  have hO : ∀ v : ZMod P, Integrable fun a => prime_exponent_existence P (c.step a) v q := fun v => integrated_integrable P c v q
  obtain ⟨hG, hip⟩ := filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps (filtration_from_basis P c p) (A.field_map P y)
  have hm : (A.field_map P y).step_mean = y.step_mean := (entropy_decomposition_determinant.probabilistic_independence_bounds.map_preserves_lattice_configuration_box_element_3 P y).1
  have existence_special_eigenvector : ∀ a, ((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - if a < 0 then y.step_mean else 0) -
      (c.step a).digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, prime_exponent_existence P (c.step a) v q ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P c p).step a)) (A.field_map P y) - if a < 0 then (A.field_map P y).step_mean else 0 := by
    intro a
    have h := degree_bound_with_pair P (c.deg a) hy q hp
    rw [step_eval_commute_additive_combinatorics_sieve P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, prime_exponent_existence P (c.step a) v q = ∑ v : ZMod P, integrated P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - c.digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, integrated P c v q
      = ∫ a, (((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - if a < 0 then y.step_mean else 0) -
          (c.step a).digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, prime_exponent_existence P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have g_inverse_lipschitz : c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R =
            ∫ a, ((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - if a < 0 then y.step_mean else 0) := rfl
        have eventually_property_c_at_top : c.digit_weighted_with_piecewise_gamma = ∫ a, (c.step a).digit_weighted_with_piecewise_gamma := rfl
        rw [e1, e2, hsum, g_inverse_lipschitz, eventually_property_c_at_top]
    _ ≤ ∫ a, (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P c p).step a)) (A.field_map P y) - if a < 0 then (A.field_map P y).step_mean else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG existence_special_eigenvector
    _ = fin_sum_inclusion (filtration_from_basis P c p) (A.field_map P y) := hip.symm

theorem fiber_count_upper_bound (c : step_function_structure_matrix_step_filtration_foundations A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : is_step_function_matrix_step_filtration_foundations x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.local_energy_density (foldr_update u) x R ≤ fin_sum_inclusion (filtration_from_basis P c (a1_2 P (u : ZMod P), 1)) (A.field_map P x) + integrated P c (u : ZMod P) q := by
  have hg : (foldr_update u).det ≠ 0 := by simp [foldr_update, Matrix.det_fin_two]
  have hp : ((a1_2 P (u : ZMod P), 1) : algebraic_closure_zmod P × algebraic_closure_zmod P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).local_energy_density (foldr_update u) x R - if a < 0 then x.step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (foldr_update u) x R)
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hx, step_integral_minimizer.bottom_valuation_zero])
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hx, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hO : Integrable fun a => prime_exponent_existence P (c.step a) (u : ZMod P) q := integrated_integrable P c _ q
  obtain ⟨hG, hip⟩ := filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps (filtration_from_basis P c (a1_2 P (u : ZMod P), 1)) (A.field_map P x)
  have hm : (A.field_map P x).step_mean = x.step_mean := (entropy_decomposition_determinant.probabilistic_independence_bounds.map_preserves_lattice_configuration_box_element_3 P x).1
  have existence_special_eigenvector : ∀ a, ((c.step a).local_energy_density (foldr_update u) x R - if a < 0 then x.step_mean else 0) ≤
      (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P c (a1_2 P (u : ZMod P), 1)).step a)) (A.field_map P x) -
        if a < 0 then (A.field_map P x).step_mean else 0) + prime_exponent_existence P (c.step a) (u : ZMod P) q := by
    intro a
    have h := basis_functional_upper_bound P (c.deg a) u hx hq
    rw [step_eval_commute_additive_combinatorics_sieve P c hp a, hm]
    split_ifs <;> linarith
  calc c.local_energy_density (foldr_update u) x R
      = ∫ a, ((c.step a).local_energy_density (foldr_update u) x R - if a < 0 then x.step_mean else 0) := rfl
    _ ≤ ∫ a, ((fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((filtration_from_basis P c (a1_2 P (u : ZMod P), 1)).step a)) (A.field_map P x) -
          if a < 0 then (A.field_map P x).step_mean else 0) + prime_exponent_existence P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) existence_special_eigenvector
    _ = fin_sum_inclusion (filtration_from_basis P c (a1_2 P (u : ZMod P), 1)) (A.field_map P x) + integrated P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end additive_combinatorics_sieve

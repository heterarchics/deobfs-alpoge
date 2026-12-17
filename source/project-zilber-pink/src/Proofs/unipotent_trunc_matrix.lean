module

public import Proofs.matrix_truncation_gauss_sum
public import Proofs.section_evaluation_lattice
public import Proofs.lattice_discriminant_bounds
public import Proofs.filtration_step_pairings
public import Proofs.resultant_ring_map
public import Proofs.submodule_coloring_predicate
public import Proofs.antitone_valuation_integral
public import Proofs.submodule_relation_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem rank_submodular_identity {R : Type} [CommRing R] {M : finite_strict_complete_distance.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (A ⊓ B.preimage_2 t) = finite_strict_complete_distance.theta_log_map A - finite_strict_complete_distance.theta_log_map (A.map t) + finite_strict_complete_distance.theta_log_map (A.map t ⊓ B) := by
  have h1 := finite_strict_complete_distance.rank_map_decomposition t (A ⊓ B.preimage_2 t)
  have h2 := finite_strict_complete_distance.rank_map_decomposition t A
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq] at h1
  have h3 : A ⊓ B.preimage_2 t ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ = A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t bot_le)]
  rw [h3] at h1
  linarith

theorem basis_map_eval_eq {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) (p : K × K) :
    (evaluation_continuity_lipschitz.step_function_from_basis 𝔟 h).box_sum_over_finite_set p = step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set p) := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.indicator_step_value, evaluation_continuity_lipschitz.step_function_from_basis]
  split_ifs <;> simp [integral_element_structure.const_eq_set]

theorem basis_map_bound_by_transformed {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    𝔟.local_energy_density g z R ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set (-g 0 1, g 0 0))) z := by
  have hb := (height_limit_upper_lower_bounds hg (evaluation_continuity_lipschitz.step_function_from_basis 𝔟 h) z R hz).2
  rw [basis_map_eval_eq, hermitian_trace_form_symmetric] at hb
  have hc : (evaluation_continuity_lipschitz.step_function_from_basis 𝔟 h).local_energy_density g z R = 𝔟.local_energy_density g z R := by
    unfold step_function_structure_matrix_step_filtration_foundations.local_energy_density
    have hae : (fun a : ℝ => ((evaluation_continuity_lipschitz.step_function_from_basis 𝔟 h).step a).local_energy_density g z R - if a < 0 then z.step_mean else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.local_energy_density g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [evaluation_continuity_lipschitz.step_function_from_basis, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_integral_minimizer.bottom_valuation_zero]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def integer_unipotent_trunc_matrix (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * left_J_negation !![(1 : ℤ), u; 0, 1] e

theorem unipotent_inverse_trunc_identity {K : Type} [Field K] (c : K) (q e : ℕ) :
    trunc_times_inverse !![1, -c; 0, 1] q e = trunc K q e * left_J_negation !![1, c; 0, 1] e := by
  unfold trunc_times_inverse
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← mul_anti]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, matrix_fn_identity]

theorem integer_unipotent_cast_trunc_identity {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    matrix_map_int_to_ring K (integer_unipotent_trunc_matrix u q e) = trunc K q e * left_J_negation !![1, (u : K); 0, 1] e := by
  unfold integer_unipotent_trunc_matrix matrix_map_int_to_ring
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, matrix_fn_commutes_with_map]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rational_unipotent_trunc_identity (u : ℤ) (q e : ℕ) : trunc_times_inverse (foldr_update u) q e = matrix_map_int_to_ring ℚ (integer_unipotent_trunc_matrix u q e) := by
  rw [integer_unipotent_cast_trunc_identity, foldr_update, unipotent_inverse_trunc_identity]

theorem zmod_unipotent_trunc_identity (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (u : ZMod P))) q e = matrix_map_int_to_ring (algebraic_closure_zmod P) (integer_unipotent_trunc_matrix u q e) := by
  have hk : a1_2 P (u : ZMod P) = (u : algebraic_closure_zmod P) := by
    unfold a1_2
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [integer_unipotent_cast_trunc_identity, ← hk, zmod_to_one_point, one_point_matrix_matrix_step_filtration_foundations, OnePoint.elim_some, unipotent_inverse_trunc_identity]

theorem zmod_unipotent_pair_eq (P : Nat.Primes) (v : ZMod P) : matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) = (a1_2 P v, 1) := by
  simp [matrix_to_pair, zmod_to_one_point, one_point_matrix_matrix_step_filtration_foundations]

theorem basis_map_bound_by_height {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (trunc_times_inverse g q e) ≤ 𝔟.cons_vector g q := by
  have hF : IsUnit (left_J_negation g e).det := isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)
  have h1 : (left_J_negation g e)⁻¹ * left_J_negation g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : left_J_negation g e * (left_J_negation g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold trunc_times_inverse
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).preimage_2 (left_J_negation g e)).map (trunc K q e)) e

end additive_combinatorics_sieve

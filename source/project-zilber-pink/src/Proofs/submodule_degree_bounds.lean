module

public import Proofs.matrix_truncation_gauss_sum
public import Proofs.projective_line_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

open Classical in
def sub_module_at_point (𝔟 : integral_element_structure A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (algebraic_closure_zmod P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then reverse_window_sequence (A.field_map P y) R
  else ⨆ e, (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations s) (2 * R) e)

theorem red_commutes_with_construction (y : A.M.F) (R : ℕ) : A.red P (reverse_window_sequence y R) = reverse_window_sequence (A.field_map P y) R := by
  simp only [reverse_window_sequence, matroid_structure_entropy_decomposition_determinant_3.red_commutes_with_supr, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes]

theorem meet_le_sub_module_component {𝔟 : integral_element_structure A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (algebraic_closure_zmod P)) :
    A.red P (𝔟.b m ⊓ (reverse_window_sequence y R).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (sub_module_at_point P 𝔟 y R s).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [point_at_infinity_equals_matrix_evaluation, point_at_infinity_equals_matrix_evaluation]
    unfold sub_module_at_point
    rw [ite_eq_left rfl, ← red_commutes_with_construction]
    exact (matroid_structure_entropy_decomposition_determinant_3.red_commut_with_map (P := P) (truncated_symplectic_matrix_product (2 * R) m) (𝔟.b m) (reverse_window_sequence y R)).trans inf_le_right
  · unfold sub_module_at_point
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
    exact le_iSup (fun e => (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations s) (2 * R) e)) m

theorem degree_inequality_with_submodule {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (y : A.M.F) (R m : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b m ⊓ (reverse_window_sequence y R).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b m ⊓ ⨅ i : Fin (projective_line_finset P).card,
        (sub_module_at_point P 𝔟 y R ((projective_line_finset P).equivFin.symm i).1).preimage_2
          (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations ((projective_line_finset P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.preserves_lattice_configuration_box_element P _).symm.le.trans (finite_strict_complete_distance.rank_monotone_in_naturals ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((restrict_basis_properties P h).2.2.2 m))
    (le_iInf fun i => meet_le_sub_module_component P y R m _)

theorem sum_degree_identity_additive_combinatorics_sieve {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (projective_line_finset P).card, finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).cons_vector
        (one_point_matrix_matrix_step_filtration_foundations ((projective_line_finset P).equivFin.symm i).1) (2 * R) ⊓ sub_module_at_point P 𝔟 y R ((projective_line_finset P).equivFin.symm i).1) =
      (restrict_basis P 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (A.field_map P y) R + R * 𝔟.rank_in_subset +
        ∑ v : ZMod P, (2 * R * 𝔟.rank_in_subset - prime_exponent_existence P 𝔟 v (2 * R)) := by
  rw [fin_indexed_sum_eq_finset_sum (projective_line_finset P) (fun s => finite_strict_complete_distance.theta_log_map (M := (A.res P).M)
    ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations s) (2 * R) ⊓ sub_module_at_point P 𝔟 y R s)), sum_over_projective_line_additive_combinatorics_sieve]
  congr 1
  · unfold sub_module_at_point
    rw [ite_eq_left rfl, integral_element_structure.local_energy_density, (restrict_basis_properties P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold sub_module_at_point
    rw [ite_eq_right (map_ne_infinity P v)]
    change finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (2 * R) ⊓ field_supremum_map P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (z_bound_by_sup P h v (2 * R)), prime_exponent_existence]
    push_cast
    ring

theorem card_fin_sum (R : ℕ) : ∑ _i : Fin (projective_line_finset P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [fin_indexed_sum_eq_finset_sum (projective_line_finset P) (fun _ => 2 * R), sum_over_projective_line_additive_combinatorics_sieve, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem degree_difference_inequality {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (y : A.M.F) (R : ℕ) :
    𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - 𝔟.digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, prime_exponent_existence P 𝔟 v (2 * R) ≤
      (restrict_basis P 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (A.field_map P y) R - (restrict_basis P 𝔟).digit_weighted_with_piecewise_gamma := by
  obtain ⟨hfd, hrk, -, -⟩ := restrict_basis_properties P h
  have h_det_ne_zero_2 : ∀ s : OnePoint ℚ, (one_point_matrix_matrix_step_filtration_foundations s).det ≠ 0 := fun s => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have det_ne_zero_3 : ∀ s : OnePoint (algebraic_closure_zmod P), (one_point_matrix_matrix_step_filtration_foundations s).det ≠ 0 := fun s => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  set solve_linear_system : ℕ → ℝ := fun m => finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (reverse_window_sequence y R).preimage_2 (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with spectrum_map_composition
  set zmod_two : ℕ → ℝ := fun m => finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b m ⊓ ⨅ i : Fin (projective_line_finset P).card,
    (sub_module_at_point P 𝔟 y R ((projective_line_finset P).equivFin.symm i).1).preimage_2
      (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations ((projective_line_finset P).equivFin.symm i).1) (2 * R) m)) with zmod_two_2
  have hQ := 𝔟.tendsto_meet_intersection (k := 1) (fun _ => one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (fun _ => h_det_ne_zero_2 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => reverse_window_sequence y R)
  have hK := (restrict_basis P 𝔟).tendsto_meet_intersection (fun i => one_point_matrix_matrix_step_filtration_foundations ((projective_line_finset P).equivFin.symm i).1) (fun _ => det_ne_zero_3 _)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_cross_ratio_nonzero (projective_line_finset P)) (fun _ => 2 * R)
    (fun i => sub_module_at_point P 𝔟 y R ((projective_line_finset P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => solve_linear_system (e + 2 * R) - finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.cons_vector (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (2 * R) ⊓ reverse_window_sequence y R))) := by
    have h1 : Filter.Tendsto (fun e => solve_linear_system (e + ∑ _v : Fin 1, 2 * R) - finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.cons_vector (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (2 * R) ⊓ reverse_window_sequence y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have h_bound_product : ∑ _i : Fin (projective_line_finset P).card, 2 * R = K' + 2 * R := card_fin_sum P R
  have hK2 : Filter.Tendsto (fun e => zmod_two (e + (K' + 2 * R)) - finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b e))
      Filter.atTop (nhds ((restrict_basis P 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (A.field_map P y) R + R * 𝔟.rank_in_subset +
        ∑ v : ZMod P, (2 * R * 𝔟.rank_in_subset - prime_exponent_existence P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => zmod_two (e + ∑ _i : Fin (projective_line_finset P).card, 2 * R) -
        finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (projective_line_finset P).card, finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).cons_vector
          (one_point_matrix_matrix_step_filtration_foundations ((projective_line_finset P).equivFin.symm i).1) (2 * R) ⊓
            sub_module_at_point P 𝔟 y R ((projective_line_finset P).equivFin.symm i).1))) := hK
    rw [h_bound_product, sum_degree_identity_additive_combinatorics_sieve P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.limit_converges_to_c.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b e))
      Filter.atTop (nhds (restrict_basis P 𝔟).digit_weighted_with_piecewise_gamma) := by
    have := hfd.limit_converges_to_c
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => solve_linear_system (e + 2 * R) - finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.rank_in_subset ≤
      (zmod_two (e + (K' + 2 * R)) - finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((restrict_basis P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : solve_linear_system (e + (K' + 2 * R)) ≤ zmod_two (e + (K' + 2 * R)) := by
      simp only [spectrum_map_composition, zmod_two_2, iInf_const]
      exact degree_inequality_with_submodule P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.rank_in_subset)) (hK2.sub hD) hle
  have hc : finite_strict_complete_distance.theta_log_map (M := A.M) (𝔟.cons_vector (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (2 * R) ⊓ reverse_window_sequence y R) =
      𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R + R * 𝔟.rank_in_subset := by
    rw [integral_element_structure.local_energy_density]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.rank_in_subset - prime_exponent_existence P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.rank_in_subset - ∑ v : ZMod P, prime_exponent_existence P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem degree_bound_with_pair {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) (q : ℕ)
    {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - 𝔟.digit_weighted_with_piecewise_gamma + ∑ v : ZMod P, prime_exponent_existence P 𝔟 v q ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((restrict_basis P 𝔟).box_sum_over_finite_set p)) (A.field_map P y) := by
  obtain ⟨hfd, -, -, -⟩ := restrict_basis_properties P h
  set R' := max R q with hR'
  have hyR : is_step_function_matrix_step_filtration_foundations y R' := hy.mono (le_max_left _ _)
  have y_hyp : is_step_function_matrix_step_filtration_foundations (A.field_map P y) R' := matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P hyR
  have h_det_ne_zero_2 : (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have det_ne_zero_3 : (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).det ≠ 0 := by
    rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hc : 𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R = 𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R' := by
    rw [← integral_element_structure.c_trunc_eq_c_finite h_det_ne_zero_2 𝔟 hy, integral_element_structure.c_trunc_eq_c_finite h_det_ne_zero_2 𝔟 hyR]
  have add_order_eq_n_2 : ∑ v : ZMod P, prime_exponent_existence P 𝔟 v q ≤ ∑ v : ZMod P, prime_exponent_existence P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => monotone_scaled_section_coefficient_bounds P h v (by omega)
  have key := degree_difference_inequality P h y R'
  let D : matrix_step_function_data_structure (A.res P).M 1 :=
    { g := fun _ => one_point_matrix_matrix_step_filtration_foundations OnePoint.infty
      det := fun _ => det_ne_zero_3
      reduced_matrix_construction := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.field_map P y
      R := fun _ => R'
      int := fun _ => y_hyp }
  have hD := D.limit_upper_bound_step_submodule_rank_defects hfd hp
  rw [eval_at_pair_k1 D p hp] at hD
  have total_coeff_degree : D.basis_defect_sum (restrict_basis P 𝔟) =
      (restrict_basis P 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (A.field_map P y) R' - (restrict_basis P 𝔟).digit_weighted_with_piecewise_gamma := by
    simp [matrix_step_function_data_structure.basis_defect_sum, D]
  rw [total_coeff_degree] at hD
  linarith

end additive_combinatorics_sieve

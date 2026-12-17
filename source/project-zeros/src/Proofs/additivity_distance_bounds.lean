module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.additive_energy_zmod
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.group_action_independence
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem additivity_of_good_property {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (Js : w.field_sieve_data sc Q s) (valuation_order_structure : w.field_sieve_data sc Q t)
    (gl_group_elem : w.field_sieve_data sc Q u) (eisenstein_lambert_series : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • u)) (analytic_function_properties : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (majorant_and_smoothness : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {h_theta_bound_9 : structure_with_cell_distance_bound w sc q s} {h_cell_bound : structure_with_cell_distance_bound w sc q t} {h_cell_bound_u : structure_with_cell_distance_bound w sc q u}
    {obtain_laurent : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • u)} {h_periodic_root : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {h_frontier_max : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : approximation_structure_zmod_equidistribution_main h_theta_bound_9) (ht : approximation_structure_zmod_equidistribution_main h_cell_bound) (hu' : approximation_structure_zmod_equidistribution_main h_cell_bound_u)
    (h0 : approximation_structure_zmod_equidistribution_main obtain_laurent) (h1 : approximation_structure_zmod_equidistribution_main h_periodic_root) (h2 : approximation_structure_zmod_equidistribution_main h_frontier_max) :
    corner_distance_structure (add h_theta_bound_9.toapproximation_data_field_sieve_construction h_cell_bound.toapproximation_data_field_sieve_construction) h_cell_bound_u.toapproximation_data_field_sieve_construction (sieve_decay_power sc 2) := by
  subst hu
  exact spectral_character_approximation.zmod_equidistribution_main.additive_energy_bound_zmod_equidistribution_main hQ pair_second_component hT Js valuation_order_structure gl_group_elem eisenstein_lambert_series h0 analytic_function_properties h1 majorant_and_smoothness h2 hs ht hu'

theorem distance_bound_via_truncated_vectors (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (approx_cond_transform : w.field_sieve_data sc Q a) (approx_cond_min : w.field_sieve_data sc Q (fun m μ => min (a m μ) θ)) (shifted_approximation_cond : w.field_sieve_data sc Q (fun m μ => a m μ - θ))
    (h_approx_cond_8 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • a)) (h_approx_cond_19 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_approx_cond_18 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : structure_with_cell_distance_bound w sc q a} {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)} {h_seminorm_choice : structure_with_cell_distance_bound w sc q (fun m μ => a m μ - θ)}
    {h_seminorm_extension : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • a)} {h_choose_3 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_seminorm_4 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : approximation_structure_zmod_equidistribution_main ζ) (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) (h_semi_norm : approximation_structure_zmod_equidistribution_main h_seminorm_choice)
    (chosen_seminorm : approximation_structure_zmod_equidistribution_main h_seminorm_extension) (h_seminorm_witness : approximation_structure_zmod_equidistribution_main h_choose_3) (h_seminorm_bound : approximation_structure_zmod_equidistribution_main h_seminorm_4)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
      (h_cell_distance_bound_2.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ h_seminorm_choice.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * sieve_decay_power sc 2 := by
  classical
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := independent_family_measure.indep_fst h_subset_4
  have hX' : uniform_random_variable X' := independent_family_measure.pair_independent_snd h_subset_4
  have h_indep_z_x : Indep Z X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_subset_4).2.2
  obtain ⟨h_mul_le_17, hDX⟩ := Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds h_indep_z_x (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at h_mul_le_17 hDX
  set D : product_finite_type → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := additivity_of_good_property hsum hQ pair_second_component hT approx_cond_min shifted_approximation_cond approx_cond_transform h_approx_cond_8 h_approx_cond_19 h_approx_cond_18 h_zeta_pow h_semi_norm hζ chosen_seminorm h_seminorm_witness h_seminorm_bound D h_mul_le_17
  change dist (h_cell_distance_bound_2.Y D ⊞₂ h_seminorm_choice.Y D) (ζ.Y D) ≤ sieve_decay_power sc 2 at hN
  have mF : (θ • kernel_quotient_path_construction W X').step_mean = 0 := spectral_character_approximation.approximation_data_field_sieve_construction.mean_zero_smul_tower θ X' hX'
  have residue_field_alg_inst : is_nonpositive_on_special_set (θ • kernel_quotient_path_construction W X') := zero_norm_implies_special_property mF
  have main_upper_bound_expression : stabilizer_of_coloring X' (θ • kernel_quotient_path_construction W X') := weighted_triple_approximation.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hX'.1) θ
  have teichmuller_rep_eval : stabilizer_of_coloring D (h_cell_distance_bound_2.Y D) := h_cell_distance_bound_2.fix D h_mul_le_17
  have fr : stabilizer_of_coloring D (h_seminorm_choice.Y D) := h_seminorm_choice.fix D h_mul_le_17
  have hreg := (dist_add_indep_eq (W := W) hDX.symm residue_field_alg_inst main_upper_bound_expression teichmuller_rep_eval fr).2
  have e1 : h_cell_distance_bound_2.Y D ⊞₂ θ • kernel_quotient_path_construction W X' ⊞₂ h_seminorm_choice.Y D = (h_cell_distance_bound_2.Y D ⊞₂ h_seminorm_choice.Y D) ⊞₂ θ • kernel_quotient_path_construction W X' := by
    rw [op_commutativity (h_cell_distance_bound_2.Y D ⊞₂ h_seminorm_choice.Y D), hreg, op_commutativity (θ • kernel_quotient_path_construction W X') (h_cell_distance_bound_2.Y D)]
  rw [e1]
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral _
  calc _ ≤ dist (ζ.Y D) (h_cell_distance_bound_2.Y D ⊞₂ h_seminorm_choice.Y D) := weighted_triple_approximation.binary_op_lipschitz_left _ _ _
    _ ≤ sieve_decay_power sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * sieve_decay_power sc 2 := by linarith

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

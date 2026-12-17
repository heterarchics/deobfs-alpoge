module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.tower_map_additivity
public import Proofs.shifted_character_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem tower_approximation_distance_bound_crt_filtration_approximation (h_theta_le_bound_2 : θ ≤ 1) (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (approx_cond_min : w.field_sieve_data sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_approx_cond_7 : w.field_sieve_data sc Q₂ (fun m μ => min (a m μ) θ)) {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)} (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (h_cell_distance_bound_2.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X'))
      (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ sieve_decay_power sc 2 := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  have analytic_approx : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_eq_q : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)
    linarith
  have h_mem_3 : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)
    linarith
  have h_q_prime_pos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => uniform_random_variable.fst_2 (uniform_random_variable.add_shift (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => uniform_random_variable.fst_2 (E' := fun o => (V o).2) hV
  let sup_over_finset : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (h_cell_distance_bound_2.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let residual_vector : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction θ Prod.snd (h_cell_distance_bound_2.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have box_extension_bound : corner_distance_structure sup_over_finset residual_vector (sieve_decay_power sc 2) := by
    intro V hV
    have extension_defect : uniform_random_variable fun o => (V o).1 := hf2 V hV
    have threshold_bound_indexing_construction : uniform_random_variable fun o => (V o).2 := uniform_random_variable.snd (E := fun o => (V o).1) hV
    have h_coeff_vanishes_2 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [threshold_bound_indexing_construction.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log h_q_prime_pos (h_eq_q.trans h_mem_3)
        _ ≤ _ := pair_second_component
    have key := distance_bound_shifted_characters (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) h_theta_le_bound_2 hQ pair_second_component hT approx_cond_min
      hQ₂ h_q2_ne_q h_approx_cond_7 h_zeta_pow (β := fun o => (V o).2) threshold_bound_indexing_construction.1 threshold_bound_indexing_construction h_coeff_vanishes_2 extension_defect (uniform_random_variable.indep_2 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have boolean_component_weight : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right boolean_component_weight (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_approx_cond_14 : shift_label (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [shift_label]
    rw [h_approx_cond_14] at key
    exact key
  have h1 := corner_distance_structure.single_step 1 Prod.fst Prod.snd box_extension_bound (shifted_pair Z X') h_subset_4
  have hx : stabilizer_of_coloring Z (h_cell_distance_bound_2.Y Z) := h_cell_distance_bound_2.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have hx' : stabilizer_of_coloring X' (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := approximation_data_field_sieve_construction.fix_smul_tower (w := w) θ X' hX'
  have h2 := transform_Y_invariant_under_indep_decomp (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) residual_vector (shifted_pair Z X') h_subset_4 hI
    hx hx' (h_cell_distance_bound_2.mean Z one_point_weighted_sum_probabilistic_independence_bounds) (approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) θ X' hX') rfl
  have e1 : (single_step 1 Prod.fst Prod.snd sup_over_finset).Y (shifted_pair Z X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (h_cell_distance_bound_2.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := rfl
  have e2 : residual_vector.Y (shifted_pair Z X') = h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

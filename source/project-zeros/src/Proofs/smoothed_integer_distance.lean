module
public import Proofs.decomposition_strategy_data
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.tower_map_additivity
public import Proofs.shifted_character_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem log_exp_interval_bound {T x : ℝ} (hT : 1 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have valuation_subring_integral : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := beta_T_bounds

theorem smoothed_integer_existence {T : ℝ} (hT : 4 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_q_exists_3 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have fourier_parity : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have h_e_le_t : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le fourier_parity t_plus_s1_ne
  have h_q_exists_6 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_q_exists_3
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_log_bound_24, hq_bound⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, q_two_exists, q2_exists⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_e_le_t t_plus_s1_ne zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_log_bound_24 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_adjoin_le_q : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) t_plus_s1_ne).trans hq_bound
  have h_transpose_mul_inv : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) t_plus_s1_ne
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_adjoin_le_q
  have hd_one_one : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have log_q_upper_bound_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hd_one_one hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_log_height_nonneg_2, by exact_mod_cast (lt_of_lt_of_le h_log_height_nonneg_2 (h_transpose_mul_inv.trans q_two_exists)), ?_, q_two_exists,
    log_exp_interval_bound analytic_approx beta_T_bounds h_adjoin_le_q log_q_upper_bound_2, log_exp_interval_bound analytic_approx beta_T_bounds (h_adjoin_le_q.trans (h_transpose_mul_inv.trans q_two_exists)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_q_exists_6 (by positivity)).trans hq_bound

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem distance_bound_combined_map (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {h_height_fn : structure_with_cell_distance_bound w sc q p} (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (h_height_fn.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
        (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X'))
      (h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
  classical
  have ten_le_t_2 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have cumulative_implication : (4 : ℝ) ≤ sc.T := by linarith
  have pos_power_term : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_log_height_nonneg_2, h_q2_pos, h_mem_3, h_bound_q_two, ⟨hq_bound, h_log_bound_24⟩, ⟨q_two_exists, q2_exists⟩⟩ :=
    smoothed_integer_existence cumulative_implication H.beta_T_bounds pos_power_term H.nonzero_label
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  haveI : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  have h_le_top : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.theorem_sieve_with_prime_q0 p H.iterative_join.1 H.tiles.1 h_le_top
  have J : w.field_sieve_data sc Q p := (hsup.1 Q hq_bound h_log_bound_24).some
  have J₂ : w.field_sieve_data sc Q₂ p := (hsup.1 Q₂ q_two_exists q2_exists).some
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)).trans H.qq
  have h_eq_q : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)).trans hq
  have h_q_le_q_4 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)).trans h_mem_3
  have h_q_prime_pos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V →
      uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := uniform_random_variable.fst_2 (uniform_random_variable.add_shift (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => uniform_random_variable.fst_2 (E' := fun o => (V o).2) hV
  let sup_over_finset : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    perturbed_element_construction lam Prod.snd (h_height_fn.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let residual_vector : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction lam Prod.snd (h_height_fn.toapproximation_data_field_sieve_construction.preimage_2 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have box_extension_bound : corner_distance_structure sup_over_finset residual_vector (zmod_equidistribution_main.sieve_decay_power sc 2) := by
    intro V hV
    have extension_defect : uniform_random_variable fun o => (V o).1 := hf2 V hV
    have threshold_bound_indexing_construction : uniform_random_variable fun o => (V o).2 := uniform_random_variable.snd (E := fun o => (V o).1) hV
    have key := zmod_equidistribution_main.distance_bound_shifted_characters (a := p) (θ := lam) H.meet_bound_under_inclusion H.node_weight_log_bound h_mem_3 h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle J h_bound_q_two q2_exists J₂ h_rank_bound_2
      (β := fun o => (V o).2) threshold_bound_indexing_construction.1 threshold_bound_indexing_construction
      (by
        rw [threshold_bound_indexing_construction.H, ZMod.card]
        exact (Real.log_le_log h_q_prime_pos (h_eq_q.trans h_q_le_q_4)).trans h_log_bound_24)
      extension_defect (uniform_random_variable.indep_2 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have boolean_component_weight : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right boolean_component_weight (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_approx_cond_14 : shift_label (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [shift_label, sub_eq_add_neg]
    rw [h_approx_cond_14] at key
    exact key
  have h1 := corner_distance_structure.single_step 2 Prod.fst Prod.snd box_extension_bound (shifted_pair Z X') h_subset_4
  have hx : stabilizer_of_coloring Z (h_height_fn.Y Z) := h_height_fn.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have hx' : stabilizer_of_coloring X' (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := approximation_data_field_sieve_construction.fix_smul_tower (w := w) lam X' hX'
  have h2 := transform_Y_invariant_under_indep_decomp (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) residual_vector (shifted_pair Z X')
    h_subset_4 hI hx hx' (h_height_fn.mean Z one_point_weighted_sum_probabilistic_independence_bounds) (approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) lam X' hX') rfl
  have e1 : (single_step 2 Prod.fst Prod.snd sup_over_finset).Y (shifted_pair Z X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 (h_height_fn.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
        (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := rfl
  have e2 : residual_vector.Y (shifted_pair Z X') = h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

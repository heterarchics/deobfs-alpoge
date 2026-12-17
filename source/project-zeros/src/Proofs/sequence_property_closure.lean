module
public import Proofs.decomposition_strategy_data
public import Proofs.additive_energy_zmod
public import Proofs.cone_tendsto_product_dist
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.group_action_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem sum_preserves_property_distance_entropy_approximation {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨integrality_from_condition, ⟨A, hA⟩, h_integrality, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, h_bound_22, hzb⟩ := hb
  refine ⟨fun j => (integrality_from_condition j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (h_integrality j μ) (h_bound_22 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem scaling_preserves_condition_main_distance_bound_3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem pred_closed_under_addition {a b : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (hb : to_onnf_abbrev.consistent_weighting b) :
    to_onnf_abbrev.consistent_weighting (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem pred_closed_under_scalar_mult {a : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) :
    to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem half_sum_le_bound {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem exists_prime_near_log_threshold {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_cd_positive : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have h_u_exists : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have h_log_nonneg_16 : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem finprod_unit_singleton (u : w.A.M.F) : span_of_finset_pairwise Finset.univ (fun _ : Unit => u) = u := by
  unfold span_of_finset_pairwise
  simp [op_zero_right]

private theorem bilinear_pairing_additivity {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (hX' : uniform_random_variable X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ zero_valued_set w.A X') (hc : c ∈ zero_valued_set w.A X') (ha : stabilizer_of_coloring Z a)
    (hd : stabilizer_of_coloring Z d) : inner_product_form (b ⊞₂ a) (c ⊞₂ d) = inner_product_form b c + inner_product_form a d := by
  have hF : mutually_independent (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => admissible_set_property w.A X') (fun _ y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [finprod_unit_singleton] using h


private theorem pairing_rearrangement {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (hX' : uniform_random_variable X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (tower_height_base : B ∈ zero_valued_set w.A X') (mod_Mprime_lift : C ∈ zero_valued_set w.A X') (spec_inclusion_localization : stabilizer_of_coloring Z A)
    (linear_combination_derivatives_root_height_bounds_3 : stabilizer_of_coloring Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ zero_valued_set w.A X' := (admissible_set_property w.A X').box _ tower_height_base _ mod_Mprime_lift
  have element_of_S_j : stabilizer_of_coloring Z (A ⊞₂ D) := weighted_triple_approximation.indep_add_mem spec_inclusion_localization linear_combination_derivatives_root_height_bounds_3
  rw [op_commutativity A B]
  have h_inner_product_add_2 : inner_product_form (B ⊞₂ A) (C ⊞₂ D) = inner_product_form B C + inner_product_form A D := bilinear_pairing_additivity hX' hI tower_height_base mod_Mprime_lift spec_inclusion_localization linear_combination_derivatives_root_height_bounds_3
  have inner_prod_additivity : inner_product_form (B ⊞₂ A) (B ⊞₂ A) = inner_product_form B B + inner_product_form A A := bilinear_pairing_additivity hX' hI tower_height_base tower_height_base spec_inclusion_localization spec_inclusion_localization
  have inner_product_additivity : inner_product_form (C ⊞₂ D) (C ⊞₂ D) = inner_product_form C C + inner_product_form D D := bilinear_pairing_additivity hX' hI mod_Mprime_lift mod_Mprime_lift linear_combination_derivatives_root_height_bounds_3 linear_combination_derivatives_root_height_bounds_3
  have h_inner_product_eq_4 : inner_product_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      inner_product_form (B ⊞₂ C) (B ⊞₂ C) + inner_product_form (A ⊞₂ D) (A ⊞₂ D) := bilinear_pairing_additivity hX' hI cN cN element_of_S_j element_of_S_j
  have h_inner_product_add : inner_product_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = inner_product_form (B ⊞₂ C) B + inner_product_form (A ⊞₂ D) A :=
    bilinear_pairing_additivity hX' hI cN tower_height_base element_of_S_j spec_inclusion_localization
  have h_ip_form_additivity : inner_product_form ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = inner_product_form (B ⊞₂ C) C + inner_product_form (A ⊞₂ D) D :=
    bilinear_pairing_additivity hX' hI cN mod_Mprime_lift element_of_S_j linear_combination_derivatives_root_height_bounds_3
  have hRT := normed_smul_metric_space.additive_pairing ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := normed_smul_metric_space.norm_sq_expansion B C
  have sc_J_pow_floor := normed_smul_metric_space.norm_sq_expansion A D
  have z_j_not_in_T := normed_smul_metric_space.norm_sq_expansion (B ⊞₂ A) (C ⊞₂ D)
  have i_two_ge_one := normed_smul_metric_space.additive_pairing B B C
  have alpha_plus_three_le_two_pow_i_two := normed_smul_metric_space.additive_pairing C B C
  have index_type_d_lower_bound_one := normed_smul_metric_space.additive_pairing A A D
  have k_times_index_type_d_bounded_by := normed_smul_metric_space.additive_pairing D A D
  have ceiling_quotient_formula := normed_smul_metric_space.inner_symm_normed_cone_structure (B ⊞₂ C) B
  have degree_formula_local_embedding_approximation := normed_smul_metric_space.inner_symm_normed_cone_structure (B ⊞₂ C) C
  have unit_shift_lemma := normed_smul_metric_space.inner_symm_normed_cone_structure (A ⊞₂ D) A
  have pair_four_eq_neg_2 := normed_smul_metric_space.inner_symm_normed_cone_structure (A ⊞₂ D) D
  have pair_five_eq_inv := normed_smul_metric_space.inner_symm_normed_cone_structure C B
  have bounded_isotropic_set_cardinality := normed_smul_metric_space.inner_symm_normed_cone_structure D A
  have ackermann_7_realization := normed_smul_metric_space.inner_symm_normed_cone_structure ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := normed_smul_metric_space.norm_sq_eq_sq_norm (B ⊞₂ A)
  have s2 := normed_smul_metric_space.norm_sq_eq_sq_norm (C ⊞₂ D)
  have main_theorem_chain_2_main_implication_chains := normed_smul_metric_space.norm_sq_eq_sq_norm ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have main_theorem_chain_3_main_implication_chains := normed_smul_metric_space.norm_sq_eq_sq_norm (B ⊞₂ C)
  have hypotheses_implication_chain := normed_smul_metric_space.norm_sq_eq_sq_norm (A ⊞₂ D)
  have e6_weight_finset := normed_smul_metric_space.norm_sq_eq_sq_norm A
  have e7_weight_finset := normed_smul_metric_space.norm_sq_eq_sq_norm B
  have h_combined_bound := normed_smul_metric_space.norm_sq_eq_sq_norm C
  have h_shift_result := normed_smul_metric_space.norm_sq_eq_sq_norm D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem triangle_inequality_distance_bound_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {h_height_fn : structure_with_cell_distance_bound w sc q p} {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)} {ζ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g)}
    (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) {Z : product_finite_type → ZMod q} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    dist (h_height_fn.Y Z ⊞₂ h_special_elements.Y Z) (ζ.Y Z) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.iterative_join
  obtain ⟨constant_x_pow_p_minus_1, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.g_le_b j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have linear_poly_eval := scaling_preserves_condition_main_distance_bound_3 sg (1 - lam)
  have h_pred_closed_2 := pred_closed_under_scalar_mult tg (1 - lam)
  have sum_sum_elim_split := sum_preserves_property_distance_entropy_approximation sp linear_poly_eval
  have tsum := pred_closed_under_addition constant_x_pow_p_minus_1 h_pred_closed_2
  have S0 := H.theorem_sieve_with_prime_q0 p sp constant_x_pow_p_minus_1 hp
  have S1 := H.theorem_sieve_with_prime_q0 ((1 - lam) • g) linear_poly_eval h_pred_closed_2 (fun j μ => by simpa using hcg j μ)
  have kth_power_subalgebra_galois_action := H.theorem_sieve_with_prime_q0 (p + (1 - lam) • g) sum_sum_elim_split tsum (fun j μ => by simpa using key j μ)
  have sup_det_linear_independence := H.theorem_sieve_with_prime_q0 ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (scaling_preserves_condition_main_distance_bound_3 sum_sum_elim_split _)
    (pred_closed_under_scalar_mult tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_bound (hp j μ) (hcg j μ))
  have algebraic_dependence_matroid_closure := H.theorem_sieve_with_prime_q0 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (scaling_preserves_condition_main_distance_bound_3 (sum_preserves_property_distance_entropy_approximation sum_sum_elim_split sp) _) (pred_closed_under_scalar_mult (pred_closed_under_addition tsum constant_x_pow_p_minus_1) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_bound (key j μ) (hp j μ))
  have ring_hom_row_transfer := H.theorem_sieve_with_prime_q0 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (scaling_preserves_condition_main_distance_bound_3 (sum_preserves_property_distance_entropy_approximation sum_sum_elim_split linear_poly_eval) _) (pred_closed_under_scalar_mult (pred_closed_under_addition tsum h_pred_closed_2) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact half_sum_le_bound (key j μ) (hcg j μ))
  have eval_sum_result : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans eval_sum_result H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  obtain ⟨Q, h_log_height_nonneg_2, hQq, hq_bound, h_log_bound_24⟩ := exists_prime_near_log_threshold (q := q) iterated_tower_bounds_2 H.nonzero_label H.beta_T_bounds
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  obtain ⟨h_sl2_triple, h_sl2_matrix⟩ := sup_det_linear_independence.2.1
  obtain ⟨matroid_closure, h_matroid_closure⟩ := algebraic_dependence_matroid_closure.2.1
  obtain ⟨row_transfer_result, h_ring_hom_transfer⟩ := ring_hom_row_transfer.2.1
  have box_extension_bound := spectral_character_approximation.zmod_equidistribution_main.additive_energy_bound_zmod_equidistribution_main hQq h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle (S0.1 Q hq_bound h_log_bound_24).some (S1.1 Q hq_bound h_log_bound_24).some
    (kth_power_subalgebra_galois_action.1 Q hq_bound h_log_bound_24).some (sup_det_linear_independence.1 Q hq_bound h_log_bound_24).some h_sl2_matrix (algebraic_dependence_matroid_closure.1 Q hq_bound h_log_bound_24).some h_matroid_closure
    (ring_hom_row_transfer.1 Q hq_bound h_log_bound_24).some h_ring_hom_transfer h_rank_bound_2 h_last_pair hζ
  exact box_extension_bound Z one_point_weighted_sum_probabilistic_independence_bounds

theorem main_inequality_estimate_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {h_height_fn : structure_with_cell_distance_bound w sc q p} {h_special_elem : structure_with_cell_distance_bound w sc q' ((1 - lam) • g')} {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)}
    {ζ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g)}
    (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn) (last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elem) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, stabilizer_of_coloring Z v → v.step_mean = 0 →
      inner_product_form (h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z)) v ≤ inner_product_form (ζ.Y Z) v + zmod_equidistribution_main.sieve_decay_power sc 2 * norm_from_origin v := by
  classical
  intro v boolean_component_weight h_bool_weight_2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := independent_family_measure.indep_fst h_subset_4
  have hX' : uniform_random_variable X' := independent_family_measure.pair_independent_snd h_subset_4
  have hI : Indep X' Z := (((indep_pair_iff_probabilistic_independence_bounds_3).1 h_subset_4).2.2).symm
  set A := h_height_fn.Y Z with ha_def_2
  set B := lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' with b_def
  set C := h_special_elem.Y X' with h_c_def_3
  set D := h_special_elements.Y Z with hd_def
  have K := admissible_set_property w.A X'
  have tower_height_base : B ∈ zero_valued_set w.A X' := ⟨weighted_triple_approximation.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hX'.1) lam, spectral_character_approximation.approximation_data_field_sieve_construction.mean_zero_smul_tower lam X' hX'⟩
  have mod_Mprime_lift : C ∈ zero_valued_set w.A X' := ⟨h_special_elem.fix X' hX', h_special_elem.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ zero_valued_set w.A X' := K.box _ tower_height_base _ mod_Mprime_lift
  have spec_inclusion_localization : stabilizer_of_coloring Z A := h_height_fn.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have linear_combination_derivatives_root_height_bounds_3 : stabilizer_of_coloring Z D := h_special_elements.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have element_of_S_j : stabilizer_of_coloring Z (A ⊞₂ D) := weighted_triple_approximation.indep_add_mem spec_inclusion_localization linear_combination_derivatives_root_height_bounds_3
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := pairing_rearrangement hX' hI tower_height_base mod_Mprime_lift spec_inclusion_localization linear_combination_derivatives_root_height_bounds_3
  have H_product_rule : inner_product_form (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = inner_product_form (A ⊞₂ D) v := by
    rw [hT]
    have h := bilinear_pairing_additivity hX' hI cN K.zero element_of_S_j boolean_component_weight
    have h0 : inner_product_form (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]
    rw [op_commutativity (0 : w.A.M.F) v, op_zero_right, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := triangle_inequality_distance_bound_distance_entropy_approximation H h_rank_bound_2 h_last_pair hζ one_point_weighted_sum_probabilistic_independence_bounds
  have hlip := normed_smul_metric_space.inner_lipschitz_in_second_arg v (A ⊞₂ D) (ζ.Y Z)
  have hn := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [H_product_rule, normed_smul_metric_space.inner_symm_normed_cone_structure (A ⊞₂ D) v, normed_smul_metric_space.inner_symm_normed_cone_structure (ζ.Y Z) v]
  linarith [mul_comm (norm_from_origin v) (zmod_equidistribution_main.sieve_decay_power sc 2)]

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

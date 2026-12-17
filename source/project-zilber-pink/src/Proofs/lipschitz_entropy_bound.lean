module
public import Proofs.sieve_truncation_construction
public import Proofs.convex_sum_rearrangement
import Proofs.lattice_step_functions
import Proofs.projection_orth_decomp
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace modular_data_structure

theorem b_lipschitz_in_n_modular_lift_approximations {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) (hn' : v.atom_2 n' = 0) : |v.b y n - v.b y n'| ≤ p_adic_norm_formula y.is_rat_of * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.b_scales_linearly 0 0 y m
    simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using this
  have h := (v.g_lipschitz_and_bilinear_bound y 0).2.2.2.2 n n' hn hn'
  simpa [h0, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps, normed_smul_metric_space.p_adic_norm_formula] using h

theorem b_lipschitz_in_y_modular_lift_approximations {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) : |v.b y n - v.b y' n| ≤ dist y.is_rat_of y'.is_rat_of * dist n chain_of_boxes.o := by
  have h := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n chain_of_boxes.o hn v.rank_zero_eq_zero
  simpa [v.b_at_origin_is_zero] using h

theorem entropy_bound_log_card_modular_lift_approximations {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := entropy_bound_by_cardinality one_point_weighted_sum_probabilistic_independence_bounds c₀
  have hp0 : 0 ≤ probability_x (fun ω => Z ω ≠ c₀) := by unfold probability_x; positivity
  have hp1 := independent_family_measure.probability_at_most_one (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := probability_x fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end modular_data_structure

theorem main_shifted_lower_bound (w : main_construction_data_additive_combinatorics_sieve) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : saturation_set → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : equiv_relabeling_as_monodromy_matrix) (pB pi_type_subset J₀ : w.A.M.F) (β : ℝ≥0) {T τ h_eps_bound h_ratio K : ℝ}
    (hτ : probability_x (fun ω => loc_action γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (left_kernel_of_one_minus_eps : (β : ℝ) * fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) J₀ - K ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB))
    (h_det_norm_lower_bound : dist ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ h_eps_bound)
    (hshift : dist ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ h_ratio) :
    (β : ℝ) * fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) J₀ - (K + √T * (h_eps_bound + h_ratio) + 2 * mutual_info_fano_fintype τ T * (β * p_adic_norm_formula pi_type_subset)) ≤
      (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) := by
  have hm : lift_sum_formula (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_sieve_weight_2 : ∀ {Z : saturation_set → Γ}, Loc Z → (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z).step_mean = 0 := fun one_point_weighted_sum_probabilistic_independence_bounds => (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have h_red : ∀ {Z : saturation_set → Γ}, Loc Z → p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z).is_rat_of ≤ √T := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    have h1 : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z).is_rat_of ^ 2 = H Z := by rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, h_sieve_weight_2 one_point_weighted_sum_probabilistic_independence_bounds, norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]; ring
    have h2 := modular_data_structure.entropy_bound_log_card_modular_lift_approximations one_point_weighted_sum_probabilistic_independence_bounds
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ h_eps_bound := le_trans dist_nonneg h_det_norm_lower_bound
  have hS : 0 ≤ h_ratio := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).atom_2 ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • pB) 0).2.1
  have global_presentation_existence_conjecture_trivial : (w.A.pl ℓ).atom_2 ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • pi_type_subset) 0).2.1
  have h_projection : (w.A.pl ℓ).atom_2 ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • (γ • pi_type_subset)) 0).2.1
  have s2 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB) ≤ (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) := by
    have h := ((w.A.pl ℓ).inner_product_and_distance_inequality (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB)).1
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, h_sieve_weight_2 hV, zero_mul, sub_zero] at h
    exact h
  have cancellation_mod_three : (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) ≤ (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + √T * h_eps_bound := by
    have h := modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.A.pl ℓ) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) hv1 global_presentation_existence_conjecture_trivial
    have h' : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V).is_rat_of * dist ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ √T * h_eps_bound :=
      mul_le_mul (h_red hV) h_det_norm_lower_bound dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pB)) - (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  have existence_bound_nat_param : (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) = (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) := by
    have e1 := (w.A.and_b_equivariance ℓ γ (β • pi_type_subset) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset))).2
    have e2 : w.A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear γ (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) = gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V) := by rw [← w.A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact W_equivariance γ hV
    have g_inverse_lipschitz : γ • ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) = (w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset)) := by
      rw [← (w.A.and_b_equivariance ℓ γ (β • pi_type_subset) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset))).1, w.A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← w.A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rw [← e1, e2, g_inverse_lipschitz]
  have iterated_ack_right_bound : (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ≤ (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + √T * h_ratio := by
    have h := modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.A.pl ℓ) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) h_projection global_presentation_existence_conjecture_trivial
    have h' : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)).is_rat_of * dist ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ √T * h_ratio :=
      mul_le_mul (h_red (hV.loc_action γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) - (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  have e6_weight_finset : (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + 2 * mutual_info_fano_fintype τ T * (β * p_adic_norm_formula pi_type_subset) := by
    have h := modular_data_structure.b_lipschitz_in_y_modular_lift_approximations (w.A.pl ℓ) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Y') global_presentation_existence_conjecture_trivial
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)).is_rat_of (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Y').is_rat_of ≤ 2 * mutual_info_fano_fintype τ T :=
      le_trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _) (local_zeta_distance_bound w.A.toadmissible_structure_entropy_decomposition_determinant (hV.loc_action γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) chain_of_boxes.o ≤ β * p_adic_norm_formula pi_type_subset := by
      rw [(w.A.pl ℓ).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal]
      have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm pi_type_subset
      have h2 : p_adic_norm_formula pi_type_subset.is_rat_of ≤ p_adic_norm_formula pi_type_subset :=
        (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (by rw [h1]; nlinarith [sq_nonneg pi_type_subset.step_mean])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * mutual_info_fano_fintype τ T := by unfold mutual_info_fano_fintype; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)) - (w.A.pl ℓ).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  linarith

namespace modular_data_structure

theorem l_construction_witness (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (j : ℕ) :
    measurable_wrt (L.recursive_lift_sequence j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.right_divisibility i ω, L.polynomial_closure i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [recursive_lift_sequence, inv_apply_2, one_point_weighted_sum_probabilistic_independence_bounds]
  | succ j ih => simp only [recursive_lift_sequence, inv_apply_2, hX (L.n - (j + 1)) (by omega), ih]

theorem m_zero_range (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (x : saturation_set) : 0 ≤ L.tower_one_lower_bound 0 x ∧ L.tower_one_lower_bound 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.tower_one_lower_bound 0 x = ((((inv_apply_2 (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.recursive_lift_sequence m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.recursive_lift_sequence (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem m_zero_cast_eq (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (x : saturation_set) :
    ((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) x).val : ℤ) = L.tower_one_lower_bound 0 x := by
  obtain ⟨h0, h1⟩ := L.m_zero_range quadratic_form_real_part_nonnegativity x
  unfold real_span_lie
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end modular_data_structure

namespace modular_data_structure

theorem main_theorem_lower_bound (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {Lp : ℕ} (t : flat_sequence g Lp) (L : modular_data_structure)
    {G₀ e₀ ε₀ : ℝ} (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (to_real_block_matrix : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.M k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (quadratic_form_real_part_nonnegativity : 0 < L.n) (gc : ℕ → equiv_relabeling_as_monodromy_matrix)
    (expression_valuation_geometric_conditions_5 : ℕ → saturation_set → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (h_continuous_ext : ∀ j < L.N, probability_x (fun ω => loc_action (gc j) (fun ω => L.tower_one_lower_bound 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ inv_apply_2 (expression_valuation_geometric_conditions_5 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (valuation_geometric_cond : ∀ j < L.N, Loc (expression_valuation_geometric_conditions_5 j))
    {h_eps_bound h_ratio κ : ℝ} (hκ : 0 ≤ κ)
    (h_det_norm_lower_bound : dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) to_real_block_matrix))
      ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤ h_eps_bound)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (gc j • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)))
        ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤ h_ratio)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((to_real_block_matrix (L.n - k) k).Y (real_span_lie (L.M k) (L.tower_one_lower_bound k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((to_real_block_matrix L.n 0).Y (real_span_lie (L.M 0) (L.tower_one_lower_bound 0))) -
        (g.β * (L.n * κ) + √sc.T * (h_eps_bound + h_ratio) +
          2 * mutual_info_fano_fintype (((L.n : ℝ) + 2) / L.u) sc.T * g.β * p_adic_norm_formula (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤
      (w.A.pl L.q₀).b (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
  have zero_character_bounded_denominator : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.tower_one_lower_bound 0) := Loc.pair_relation_base L.equiv_extension_preserves_injectivity.1 (L.l_construction_witness quadratic_form_real_part_nonnegativity (L.n - 0))
  have hV : Loc (fun ω => (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (valuation_geometric_cond j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : probability_x (fun ω => loc_action (gc j) (fun ω => (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 ?_) (h_continuous_ext j hj)
    intro ω kernel_nonzero heq
    apply kernel_nonzero
    simp only [loc_action, Function.comp, inv_apply_2] at heq ⊢
    have ha := L.m_zero_cast_eq quadratic_form_real_part_nonnegativity ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (expression_valuation_geometric_conditions_5 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have h_log_bound_50 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast zero_character_bounded_denominator)
    have h_log_pos_5 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have left_kernel_of_one_minus_eps : ((g.β.toNNReal : ℝ≥0) : ℝ) * fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((to_real_block_matrix L.n 0).Y (real_span_lie (L.M 0) (L.tower_one_lower_bound 0))) - g.β * (L.n * κ) ≤
      fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) to_real_block_matrix) := by
    rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, hβ]
    have hsum := pairing_finset_sum (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (to_real_block_matrix (L.n - k) k).Y (real_span_lie (L.M k) (L.tower_one_lower_bound k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 quadratic_form_real_part_nonnegativity)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((to_real_block_matrix (L.n - k) k).Y (real_span_lie (L.M k) (L.tower_one_lower_bound k)))) (-κ) (fun k hk => by
        obtain ⟨transition_matrix_existence, main_result_q_submodule_and_formal_series⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero transition_matrix_existence) (Finset.mem_range.1 main_result_q_submodule_and_formal_series))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have h_prod_bound : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have log_bound_2 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((to_real_block_matrix L.n 0).Y (real_span_lie (L.M 0) (L.tower_one_lower_bound 0))) - L.n * κ ≤
        fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((real_span_lie (L.M 0) (L.tower_one_lower_bound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) to_real_block_matrix) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left log_bound_2 g.beta_pos_x.le
    linarith
  have key := main_shifted_lower_bound w L.q₀ hV hY (gc j) (L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) to_real_block_matrix)
    (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) ((to_real_block_matrix L.n 0).Y (real_span_lie (L.M 0) (L.tower_one_lower_bound 0))) g.β.toNNReal hτ hu
    h_log_bound_50 left_kernel_of_one_minus_eps h_det_norm_lower_bound (hshift j hj)
  rw [hβ] at key
  linarith

end modular_data_structure
end additive_combinatorics_sieve

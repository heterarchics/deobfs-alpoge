module
public import Proofs.truncation_modular_lift_params
public import Proofs.convex_sum_pairing_bounds
import Proofs.lattice_step_functions
import Proofs.projection_orth_decomp
import Proofs.event_probability_bounds

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace modular_data_structure

theorem b_lipschitz_in_n_modular_lift_approximations {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y : step_function_structure_entropy_decomposition_determinant 𝔏) {n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.lub_value n = 0) (hn' : v.lub_value n' = 0) : |v.b y n - v.b y n'| ≤ norm_from_origin y.is_rat_of * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.b_scales_linearly 0 0 y m
    simpa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using this
  have h := (v.g_lipschitz_and_bilinear_bound y 0).2.2.2.2 n n' hn hn'
  simpa [h0, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_from_origin] using h

theorem b_lipschitz_in_y_modular_lift_approximations {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.lub_value n = 0) : |v.b y n - v.b y' n| ≤ dist y.is_rat_of y'.is_rat_of * dist n filtration_data_field_galois_approximation.o := by
  have h := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n filtration_data_field_galois_approximation.o hn v.rank_zero_eq_zero
  simpa [v.b_at_origin_is_zero] using h

theorem entropy_bound_log_card_modular_lift_approximations {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := entropy_bound_by_cardinality one_point_weighted_sum_probabilistic_independence_bounds c₀
  have hp0 : 0 ≤ probability_x (fun ω => Z ω ≠ c₀) := by unfold probability_x; positivity
  have hp1 := independent_family_measure.probability_at_most_one (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := probability_x fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end modular_data_structure

theorem main_shifted_lower_bound (w : main_construction_data_additive_combinatorics_sieve) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : product_finite_type → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : equiv_relabeling_as_monodromy_matrix) (pB ideal_comap_inl J₀ : w.A.M.F) (β : ℝ≥0) {T τ h_eps_bound_2 h_ratio K : ℝ}
    (hτ : probability_x (fun ω => loc_action γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (left_kernel_of_one_minus_eps : (β : ℝ) * inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) J₀ - K ≤ inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB))
    (h_det_norm_lower_bound : dist ((w.A.pl ℓ).base_point (β • pB)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) ≤ h_eps_bound_2)
    (hshift : dist ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) ≤ h_ratio) :
    (β : ℝ) * inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) J₀ - (K + √T * (h_eps_bound_2 + h_ratio) + 2 * entropy_growth_bound τ T * (β * norm_from_origin ideal_comap_inl)) ≤
      (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_sieve_weight_2 : ∀ {Z : product_finite_type → Γ}, Loc Z → (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).step_mean = 0 := fun one_point_weighted_sum_probabilistic_independence_bounds => (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have h_red : ∀ {Z : product_finite_type → Γ}, Loc Z → norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).is_rat_of ≤ √T := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    have h1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).is_rat_of ^ 2 = H Z := by rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, h_sieve_weight_2 one_point_weighted_sum_probabilistic_independence_bounds, norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]; ring
    have h2 := modular_data_structure.entropy_bound_log_card_modular_lift_approximations one_point_weighted_sum_probabilistic_independence_bounds
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ h_eps_bound_2 := le_trans dist_nonneg h_det_norm_lower_bound
  have hS : 0 ≤ h_ratio := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).lub_value ((w.A.pl ℓ).base_point (β • pB)) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • pB) 0).2.1
  have global_presentation_existence_conjecture_trivial : (w.A.pl ℓ).lub_value ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • ideal_comap_inl) 0).2.1
  have h_projection_2 : (w.A.pl ℓ).lub_value ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) = 0 := ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (β • (γ • ideal_comap_inl)) 0).2.1
  have s2 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB) ≤ (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • pB)) := by
    have h := ((w.A.pl ℓ).inner_product_and_distance_inequality (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) (β • pB)).1
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, h_sieve_weight_2 hV, zero_mul, sub_zero] at h
    exact h
  have main_theorem_chain_2_main_implication_chains : (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • pB)) ≤ (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) + √T * h_eps_bound_2 := by
    have h := modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.A.pl ℓ) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) hv1 global_presentation_existence_conjecture_trivial
    have h' : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V).is_rat_of * dist ((w.A.pl ℓ).base_point (β • pB)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) ≤ √T * h_eps_bound_2 :=
      mul_le_mul (h_red hV) h_det_norm_lower_bound dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • pB)) - (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)))]
  have main_theorem_chain_3_main_implication_chains : (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) = (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) := by
    have e1 := (w.A.pl_action_and_bilinear_form ℓ γ (β • ideal_comap_inl) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • ideal_comap_inl))).2
    have e2 : w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation γ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V) := by rw [← w.A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact W_equivariance γ hV
    have eval_rename_sum_inr_eq_aeval_map : γ • ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) = (w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl)) := by
      rw [← (w.A.pl_action_and_bilinear_form ℓ γ (β • ideal_comap_inl) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ((w.A.pl ℓ).base_point (β • ideal_comap_inl))).1, w.A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← w.A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rw [← e1, e2, eval_rename_sum_inr_eq_aeval_map]
  have hypotheses_implication_chain : (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) ≤ (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) + √T * h_ratio := by
    have h := modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.A.pl ℓ) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) h_projection_2 global_presentation_existence_conjecture_trivial
    have h' : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)).is_rat_of * dist ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) ≤ √T * h_ratio :=
      mul_le_mul (h_red (hV.loc_action γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • (γ • ideal_comap_inl))) - (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)))]
  have e6_weight_finset : (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) ≤ (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) + 2 * entropy_growth_bound τ T * (β * norm_from_origin ideal_comap_inl) := by
    have h := modular_data_structure.b_lipschitz_in_y_modular_lift_approximations (w.A.pl ℓ) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y') global_presentation_existence_conjecture_trivial
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)).is_rat_of (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y').is_rat_of ≤ 2 * entropy_growth_bound τ T :=
      le_trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _) (local_zeta_distance_bound w.A.toadmissible_structure_entropy_decomposition_determinant (hV.loc_action γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) filtration_data_field_galois_approximation.o ≤ β * norm_from_origin ideal_comap_inl := by
      rw [(w.A.pl ℓ).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal]
      have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm ideal_comap_inl
      have h2 : norm_from_origin ideal_comap_inl.is_rat_of ≤ norm_from_origin ideal_comap_inl :=
        (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (by rw [h1]; nlinarith [sq_nonneg ideal_comap_inl.step_mean])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * entropy_growth_bound τ T := by unfold entropy_growth_bound; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (loc_action γ V)) ((w.A.pl ℓ).base_point (β • ideal_comap_inl)) - (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Y') ((w.A.pl ℓ).base_point (β • ideal_comap_inl)))]
  linarith

namespace modular_data_structure

theorem l_construction_witness (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (j : ℕ) :
    measurable_wrt (L.recursive_lift_sequence j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.sign_order_encard_bounds i ω, L.polynomial_closure i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [recursive_lift_sequence, lift_vec_to_O, one_point_weighted_sum_probabilistic_independence_bounds]
  | succ j ih => simp only [recursive_lift_sequence, lift_vec_to_O, hX (L.n - (j + 1)) (by omega), ih]

theorem m_zero_range (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (x : product_finite_type) : 0 ≤ L.lambda_at_least_100 0 x ∧ L.lambda_at_least_100 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.lambda_at_least_100 0 x = ((((lift_vec_to_O (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.recursive_lift_sequence m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.recursive_lift_sequence (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem m_zero_cast_eq (L : modular_data_structure) (quadratic_form_real_part_nonnegativity : 0 < L.n) (x : product_finite_type) :
    ((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) x).val : ℤ) = L.lambda_at_least_100 0 x := by
  obtain ⟨h0, h1⟩ := L.m_zero_range quadratic_form_real_part_nonnegativity x
  unfold slice_by_fixed_q
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end modular_data_structure

namespace modular_data_structure

theorem main_theorem_lower_bound (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {Lp : ℕ} (t : flat_sequence g Lp) (L : modular_data_structure)
    {G₀ e₀ ε₀ : ℝ} (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (lie_exp_nilpotent_decomposition : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.M k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (quadratic_form_real_part_nonnegativity : 0 < L.n) (gc : ℕ → equiv_relabeling_as_monodromy_matrix)
    (expression_valuation_geometric_conditions_5 : ℕ → product_finite_type → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (h_continuous_ext : ∀ j < L.N, probability_x (fun ω => loc_action (gc j) (fun ω => L.lambda_at_least_100 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift_vec_to_O (expression_valuation_geometric_conditions_5 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (valuation_geometric_cond : ∀ j < L.N, Loc (expression_valuation_geometric_conditions_5 j))
    {h_eps_bound_2 h_ratio κ : ℝ} (hκ : 0 ≤ κ)
    (h_det_norm_lower_bound : dist ((w.A.pl L.q₀).base_point (g.β.toNNReal • L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) lie_exp_nilpotent_decomposition))
      ((w.A.pl L.q₀).base_point (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤ h_eps_bound_2)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).base_point (g.β.toNNReal • (gc j • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)))
        ((w.A.pl L.q₀).base_point (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤ h_ratio)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((lie_exp_nilpotent_decomposition (L.n - k) k).Y (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((lie_exp_nilpotent_decomposition L.n 0).Y (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0))) -
        (g.β * (L.n * κ) + √sc.T * (h_eps_bound_2 + h_ratio) +
          2 * entropy_growth_bound (((L.n : ℝ) + 2) / L.u) sc.T * g.β * norm_from_origin (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤
      (w.A.pl L.q₀).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
          (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).base_point (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
  have zero_character_bounded_denominator : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.lambda_at_least_100 0) := Loc.pair_relation_base L.unit_interval_measure.1 (L.l_construction_witness quadratic_form_real_part_nonnegativity (L.n - 0))
  have hV : Loc (fun ω => (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (valuation_geometric_cond j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : probability_x (fun ω => loc_action (gc j) (fun ω => (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((expression_valuation_geometric_conditions_5 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (modular_update_probability.entropy_monotone_in_event ?_) (h_continuous_ext j hj)
    intro ω kernel_nonzero_2 heq
    apply kernel_nonzero_2
    simp only [loc_action, Function.comp, lift_vec_to_O] at heq ⊢
    have ha := L.m_zero_cast_eq quadratic_form_real_part_nonnegativity ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (expression_valuation_geometric_conditions_5 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have h_log_bound_139 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast zero_character_bounded_denominator)
    have h_log_pos_6 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have left_kernel_of_one_minus_eps : ((g.β.toNNReal : ℝ≥0) : ℝ) * inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((lie_exp_nilpotent_decomposition L.n 0).Y (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0))) - g.β * (L.n * κ) ≤
      inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) lie_exp_nilpotent_decomposition) := by
    rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, hβ]
    have hsum := pairing_finset_sum (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
      (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (lie_exp_nilpotent_decomposition (L.n - k) k).Y (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 quadratic_form_real_part_nonnegativity)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((lie_exp_nilpotent_decomposition (L.n - k) k).Y (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k)))) (-κ) (fun k hk => by
        obtain ⟨transition_matrix_existence, main_result_q_submodule_and_formal_series⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero transition_matrix_existence) (Finset.mem_range.1 main_result_q_submodule_and_formal_series))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have h_prod_bound : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have log_bound_8 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((lie_exp_nilpotent_decomposition L.n 0).Y (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0))) - L.n * κ ≤
        inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω =>
        (((slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) lie_exp_nilpotent_decomposition) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left log_bound_8 g.beta_pos_x.le
    linarith
  have key := main_shifted_lower_bound w L.q₀ hV hY (gc j) (L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) lie_exp_nilpotent_decomposition)
    (L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data) ((lie_exp_nilpotent_decomposition L.n 0).Y (slice_by_fixed_q (L.M 0) (L.lambda_at_least_100 0))) g.β.toNNReal hτ hu
    h_log_bound_139 left_kernel_of_one_minus_eps h_det_norm_lower_bound (hshift j hj)
  rw [hβ] at key
  linarith

end modular_data_structure
end additive_combinatorics_sieve

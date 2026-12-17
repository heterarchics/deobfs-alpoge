module
public import Proofs.recursive_approximation_field
public import Proofs.lipschitz_entropy_bound
import Proofs.field_ext_reduction
import Proofs.lattice_step_functions
import Proofs.projection_orth_decomp
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_shifted_lower_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : saturation_set → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : equiv_relabeling_as_monodromy_matrix) (pB pi_type_subset J₀ : w.W.M.F) (β : ℝ≥0) {T τ h_eps_bound h_ratio K : ℝ}
    (hτ : probability_x (fun o => loc_action γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (left_kernel_of_one_minus_eps : (β : ℝ) * fin_sum_inclusion (gamma_condition w.W V) J₀ - K ≤ fin_sum_inclusion (gamma_condition w.W V) (β • pB))
    (h_det_norm_lower_bound : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ h_eps_bound)
    (hshift : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ h_ratio) :
    (β : ℝ) * fin_sum_inclusion (gamma_condition w.W V) J₀ - (K + √T * (h_eps_bound + h_ratio) + 2 * mutual_info_fano_fintype τ T * (β * p_adic_norm_formula pi_type_subset)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W Y') ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (w.W.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans w.W.mass
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_sieve_weight_2 : ∀ {Z : saturation_set → Γ}, Loc Z → (gamma_condition w.W Z).step_mean = 0 := fun one_point_weighted_sum_probabilistic_independence_bounds => (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have h_red : ∀ {Z : saturation_set → Γ}, Loc Z → p_adic_norm_formula (gamma_condition w.W Z).is_rat_of ≤ √T := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    have h1 : p_adic_norm_formula (gamma_condition w.W Z).is_rat_of ^ 2 = H Z := by rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, h_sieve_weight_2 one_point_weighted_sum_probabilistic_independence_bounds, norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]; ring
    have h2 := additive_combinatorics_sieve.modular_data_structure.entropy_bound_log_card_modular_lift_approximations one_point_weighted_sum_probabilistic_independence_bounds
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) = 0 := ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound (β • pB) 0).2.1
  have global_presentation_existence_conjecture_trivial : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) = 0 := ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound (β • pi_type_subset) 0).2.1
  have h_projection : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) = 0 :=
    ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound (β • (γ • pi_type_subset)) 0).2.1
  have s2 : fin_sum_inclusion (gamma_condition w.W V) (β • pB) ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) := by
    have h := ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).inner_product_and_distance_inequality (gamma_condition w.W V) (β • pB)).1
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, h_sieve_weight_2 hV, zero_mul, sub_zero] at h
    exact h
  have cancellation_mod_three : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + √T * h_eps_bound := by
    have h := additive_combinatorics_sieve.modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) (gamma_condition w.W V) hv1 global_presentation_existence_conjecture_trivial
    have h' : p_adic_norm_formula (gamma_condition w.W V).is_rat_of * dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤ √T * h_eps_bound :=
      mul_le_mul (h_red hV) h_det_norm_lower_bound dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pB)) -
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  have existence_bound_nat_param : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W V) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) =
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) := by
    have e2 : w.W.map_submodule_by_linear γ (gamma_condition w.W V) = gamma_condition w.W (loc_action γ V) := by rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact W_equivariance γ hV
    have g_inverse_lipschitz : (w.universal_parametrization_main p).eval_preserves_domain γ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset)) := by
      rw [← w.tomasking_structure.equivariant_linear_map p γ, w.W.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rw [← w.tomasking_structure.field_ext_b_invariant p γ (gamma_condition w.W V), e2, g_inverse_lipschitz]
  have iterated_ack_right_bound : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + √T * h_ratio := by
    have h := additive_combinatorics_sieve.modular_data_structure.b_lipschitz_in_n_modular_lift_approximations (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) (gamma_condition w.W (loc_action γ V)) h_projection global_presentation_existence_conjecture_trivial
    have h' : p_adic_norm_formula (gamma_condition w.W (loc_action γ V)).is_rat_of * dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤
        √T * h_ratio := mul_le_mul (h_red (hV.loc_action γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • (γ • pi_type_subset))) -
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  have e6_weight_finset : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W Y') ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) + 2 * mutual_info_fano_fintype τ T * (β * p_adic_norm_formula pi_type_subset) := by
    have h := additive_combinatorics_sieve.modular_data_structure.b_lipschitz_in_y_modular_lift_approximations (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) (gamma_condition w.W (loc_action γ V)) (gamma_condition w.W Y') global_presentation_existence_conjecture_trivial
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (gamma_condition w.W (loc_action γ V)).is_rat_of (gamma_condition w.W Y').is_rat_of ≤ 2 * mutual_info_fano_fintype τ T :=
      le_trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _) (local_zeta_distance_bound w.W (hV.loc_action γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) chain_of_boxes.o ≤ β * p_adic_norm_formula pi_type_subset := by
      rw [(w.valuation_subring_from_prime_ideal_valuation_galois_descent p).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal]
      have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm pi_type_subset
      have h2 : p_adic_norm_formula pi_type_subset.is_rat_of ≤ p_adic_norm_formula pi_type_subset :=
        (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (by rw [h1]; nlinarith [sq_nonneg pi_type_subset.step_mean])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * mutual_info_fano_fintype τ T := by unfold mutual_info_fano_fintype; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W (loc_action γ V)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)) -
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition w.W Y') ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (β • pi_type_subset)))]
  have hB : 0 ≤ h_eps_bound := le_trans dist_nonneg h_det_norm_lower_bound
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation

namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem l_construction_witness (G : field_data_structure_field_valuation_galois b c) (quadratic_form_real_part_nonnegativity : 0 < G.n) (j : ℕ) :
    measurable_wrt (G.recursive_lift_sequence j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.right_divisibility i o, G.polynomial_closure i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [recursive_lift_sequence, one_point_weighted_sum_probabilistic_independence_bounds]
  | succ j ih => simp only [recursive_lift_sequence, hX (G.n - (j + 1)) (by omega), ih]

theorem main_theorem_lower_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (p₀ : transcendental_witness L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only) (C : chain_of_boxes g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (to_real_block_matrix : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (quadratic_form_real_part_nonnegativity : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {h_inv_lam_pow_ineq : ℝ} (gc : ℕ → equiv_relabeling_as_monodromy_matrix) (expression_valuation_geometric_conditions_5 : ℕ → saturation_set → uniform_ball w.D N₀)
    (h_continuous_ext : ∀ j < G.N, probability_x (fun o => loc_action (gc j) (fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o)) o ≠ expression_valuation_geometric_conditions_5 j o) ≤ h_inv_lam_pow_ineq)
    (valuation_geometric_cond : ∀ j < G.N, Loc (expression_valuation_geometric_conditions_5 j))
    {h_eps_bound h_ratio κ : ℝ} (hκ : 0 ≤ κ)
    (h_det_norm_lower_bound : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix ⊞₂
        G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix)))
      ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤ h_eps_bound)
    (hshift : ∀ j < G.N,
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (gc j • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)))
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤ h_ratio)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
        ((to_real_block_matrix (G.n - k) k τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M k) (G.tower_one_lower_bound k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : h_inv_lam_pow_ineq ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
          (span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (h_eps_bound + h_ratio) +
          2 * mutual_info_fano_fintype h_inv_lam_pow_ineq sc.T * g.β *
            p_adic_norm_formula (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).b (gamma_condition w.W (expression_valuation_geometric_conditions_5 j))
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
  have hloc : Loc (G.tower_one_lower_bound 0) := Loc.pair_relation_base G.equiv_extension_preserves_injectivity.1 (G.l_construction_witness quadratic_form_real_part_nonnegativity (G.n - 0))
  have hV : Loc (fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o)) := hloc.comp (basis_repr_to_zmod (w.ext_galois_basis 1) N₀)
  have h_log_bound_50 : Real.log 2 + Real.log (Fintype.card (uniform_ball w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (uniform_ball w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [uniform_ball, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have h_extra_46 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [masking_structure.card_equals_finrank w.tomasking_structure, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, h_extra_46]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have left_kernel_of_one_minus_eps : ((g.β.toNNReal : ℝ≥0) : ℝ) * fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
      (span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
        (g.β.toNNReal • (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix ⊞₂
          G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix)) := by
    rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, hβ]
    have h1 := additive_pairing (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
      (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix) (G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix)
    have h2 : ∑ computable_tau ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
          ((to_real_block_matrix (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M computable_tau.1) (G.tower_one_lower_bound computable_tau.1 o)) ≤
        fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o)) (G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix) :=
      pairing_finset_sum _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun computable_tau => fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
        ((to_real_block_matrix (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M computable_tau.1) (G.tower_one_lower_bound computable_tau.1 o))) (-κ)
      (fun computable_tau hk => by
        obtain ⟨from_membership, -⟩ := Finset.mem_product.1 hk
        obtain ⟨main_result_q_submodule_and_formal_series, transition_matrix_existence⟩ := Finset.mem_sdiff.1 from_membership
        exact hpos computable_tau.1 (Nat.pos_of_ne_zero (by simpa using transition_matrix_existence)) (Finset.mem_range.1 main_result_q_submodule_and_formal_series) computable_tau.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix =
        span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o) := rfl
    rw [htop] at h1
    have log_bound_2 : fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
        (span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        fin_sum_inclusion (gamma_condition w.W fun o => basis_repr_to_zmod (w.ext_galois_basis 1) N₀ (G.tower_one_lower_bound 0 o))
          ((span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) ⊞₂
            G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left log_bound_2 g.beta_pos_x.le
    rw [mul_sub] at this
    linarith
  have key := additive_combinatorics_sieve.Field.field_galois_approximation.main_shifted_lower_bound w p₀ hV (valuation_geometric_cond j hj) (gc j)
    (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix ⊞₂ G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix)
    (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)
    (span_of_finset_pairwise Finset.univ fun τ' => (to_real_block_matrix G.n 0 τ').Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o))
    g.β.toNNReal (h_continuous_ext j hj) hu h_log_bound_50 left_kernel_of_one_minus_eps h_det_norm_lower_bound (hshift j hj)
  rw [hβ] at key
  linarith

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois

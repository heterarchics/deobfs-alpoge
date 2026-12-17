import Proofs.sieve_main_bounds
import Proofs.greedy_eval_bounds
import Proofs.weight_sieve_bounds
import Proofs.lattice_norm_graph_bound
import Proofs.slope_difference_quotient

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem rel_eq_zero_of_le_sieve_main_bounds {𝔏 : Type} [Lattice 𝔏] [valued_lattice 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    valued_lattice.rel a b = 0 := by
  simp [valued_lattice.rel, inf_eq_left.mpr hab]

private theorem sieve_data_sieve_main_bounds.rule_contribution_nonpositive (L : sieve_data_sieve_main_bounds T s m dp w ε)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.carrier_to_real r f S S' ≤ 0 := by
  simpa [rel_eq_zero_of_le_sieve_main_bounds h] using L.sieve_condition r hr f hf S S'

private theorem sieve_hypotheses_sieve_main_bounds.lam_ge_1 (h : sieve_hypotheses_sieve_main_bounds T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.h_lower_bound_6
  norm_num [h0] at h1

theorem sieve_data_sieve_main_bounds.atom_rule_potential_bound (L : sieve_data_sieve_main_bounds T s m dp w ε) (h : sieve_hypotheses_sieve_main_bounds T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : bounded_height_framework.rule_2 T.ι T.V) (hr : r ∈ T.rules)
    (f : bounded_height_framework.rule_entry T.ι T.V) (hf : f ∈ r.pl) :
    L.carrier_to_real r f (L.eval_carrier_element T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.eval_carrier_element T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.lam_ge_1
  have h_seven_m_sq_le : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : boolean_formula (indexed_family_sieve_main_bounds T) := G.scale_params.M T.dep s
  set O : boolean_formula (indexed_family_sieve_main_bounds T) := G.scale_params.computable_with_exp_bound T.dep s
  set Y : boolean_formula (indexed_family_sieve_main_bounds T) := .atom (G.scale_params.of_target T.dep s ((r.z, true) : tagged_vertex T) {f.ϖ}
      r.θ)
  set Y' : boolean_formula (indexed_family_sieve_main_bounds T) := .atom (G.scale_params.of_target T.dep s (0 : tagged_vertex T) {f.ϖ} (f.g +
      r.θ))
  have h_free_eval : ((M ⊓ Y) ⊔ O).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T (some r.z) a) :=
    true_branch_atom_membership_sieve_main_bounds_2 T s m h r.z {f.ϖ} r.θ
      ((rules_boundedness_proved T h.problem_valid_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have a_in_o : ((M ⊓ Y') ⊔ O).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T none a) :=
    main_result_sieve_main_bounds T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((rule_K_decomposition_main_result T h.problem_valid_2 r hr).2 f hf).2, h.problem_valid_2.zero⟩
  have evaluation_property : expression_node_count (M ⊓ Y) + expression_node_count O ≤ 7 * m ^ 2 * 1 :=
    eval_size_bound_under_sieve T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have h_remainder_5 : expression_node_count M + expression_node_count Y' + expression_node_count O ≤ 7 * m ^ 2 * 1 :=
    eval_size_bound_under_sieve T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have card_sigma_le_bound := L.difference_quotient_upper_bound hε (some r.z) (M ⊓ Y) O h_free_eval.1 h_free_eval.2 (by omega)
  have card_sigma_product_le_bound := L.difference_quotient_upper_bound hε none M Y' a_in_o.1.1 a_in_o.1.2 (by omega)
  have of_target : L.carrier_to_real r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.rules_forall r hr f hf
  have split := L.rule_formula_bound r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.rule_satisfaction r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have f_j_in_trivial_submodule := L.sieve_rule_bound r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have conjugation_zeros_lower_entry := L.sieve_rule_bound r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.rule_contribution_nonpositive hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.rule_contribution_nonpositive hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.rule_contribution_nonpositive hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.rule_contribution_nonpositive hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [boolean_formula.eval_inf] at card_sigma_le_bound split
  have eps_le_scaled : ε ≤ w * ε := by nlinarith
  change L.carrier_to_real r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem sieve_data_sieve_main_bounds.general_rule_potential_bound (L : sieve_data_sieve_main_bounds T s m dp w ε) (h : sieve_hypotheses_sieve_main_bounds T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : bounded_height_framework.rule_2 T.ι T.V) (hr : r ∈ T.rules)
    (f : bounded_height_framework.rule_entry T.ι T.V) (hf : f ∈ r.pl) :
    L.carrier_to_real r f (L.eval_carrier_element T true r.S) (L.eval_carrier_element T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (valued_lattice.rel (L.eval_carrier_element T true r.S) (L.eval_carrier_element
          T false f.P) +
        valued_lattice.rel (L.eval_carrier_element T true r.S) (L.eval_carrier_element T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.eval_carrier_element T true r.S
  set K := L.eval_carrier_element T false (r.K T.o)
  set P := L.eval_carrier_element T false f.P
  set O := L.eval_carrier_element T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.eval_carrier_element T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.lam_ge_1
  obtain ⟨result_x, h_decomposition_4⟩ := (rule_K_decomposition_main_result T h.problem_valid_2 r hr).2 f hf
  have node_count_bound_2 : expression_node_count f.P ≤ T.k :=
    ((rules_boundedness_proved T h.problem_valid_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := main_result_sieve_main_bounds T s m h f.P result_x
  have hO := main_result_sieve_main_bounds T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨h_decomposition_4, h.problem_valid_2.zero⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (lift_family_sieve_main_bounds T s false f.P) +
      expression_node_count (lift_family_sieve_main_bounds T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
                            by
    have h1 := eval_size_bound_under_sieve T s m h false f.P
    have h2 := eval_size_bound_under_sieve T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * expression_node_count f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (node_count_bound_2.trans h.tail_span_le_full_span)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [expression_node_count] at h2
    nlinarith
  have inf_le_k : P ⊓ O ≤ K := (atom_and_pair_eval_le_K_eval T s L.value r).2 f hf
  have e1 := L.sieve_rule_bound r hr f hf S (P ⊓ O) K
  have e2 := L.sieve_condition r hr f hf (P ⊓ O) K
  rw [rel_eq_zero_of_le_sieve_main_bounds inf_le_k, mul_zero] at e2
  have eval_rename_sum_inr_eq_aeval_map := L.rule_satisfaction r hr f hf (lift_family_sieve_main_bounds T s false f.P)
    (lift_family_sieve_main_bounds T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have bounded_rational_projection_from_linear_map := L.sieve_rule_bound r hr f hf S t O
  have bounded_height_and_index_main_implication := L.sieve_condition r hr f hf S P
  have nonzero_weight_existence_main_implication_chains_2 := L.sieve_condition r hr f hf S t
  have h_weight_3 := L.atom_rule_potential_bound h hε hw r hr f hf
  have opaque_ten_hypothesis_implication_chain := L.difference_quotient_upper_bound hε none _ _ hP hO log_height_upper_bound_height_bounds_and_monotonicity
  change L.carrier_to_real r f S (P ⊓ O) ≤ L.carrier_to_real r f S P + L.carrier_to_real r f S O +
    L.carrier_to_real_2 P O at eval_rename_sum_inr_eq_aeval_map
  change L.carrier_to_real_2 P O ≤ 3 * w * ε at opaque_ten_hypothesis_implication_chain
  rw [mul_add]
  linarith

end multivariate_polynomial_homogeneous.sieve_main_bounds

import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block seminorm_structure)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

namespace evaluation_preservation

theorem div_le_epsilon_upper {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_div_le_epsilon_lower {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem scaled_div_le_epsilon {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_add_le_of_le_add {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_three_term_subadditive {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem sum_div_le_with_eps {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_le_lm_g_r {l lm g r σ J : ℝ} (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ left_kernel_of_one_minus_eps)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem neg_gamma_X_le_neg_psi_eps {Γ X io Ψ₁ h_val_order e σ J ε : ℝ} (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J) (fiber_card_bound : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_val_order + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ left_kernel_of_one_minus_eps
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have modular_e6 : σ * J * (0 - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε) = -Ψ₁ - h_val_order + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, modular_e6]
  linarith

theorem complex_bound_with_eps {h_eps_2 g σ J fast_growing_structure linear_poly_t h_eps len io X Γ Ψ₁ h_val_order e e' ε : ℝ} (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J)
    (h_log_height_nonneg_3 : 0 ≤ X) (hX1 : X ≤ 1) (h_lo : 0 ≤ h_eps_2) (hG : 0 ≤ fast_growing_structure) (h_root_subfield : 0 ≤ linear_poly_t) (hx : g * σ ≤ fast_growing_structure + 1)
    (h_approx_cond_3 : fast_growing_structure * (h_eps_2 - linear_poly_t) ≤ h_eps) (hix : h_eps * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_val_order + e)
    (h_sq_bound_2 : fast_growing_structure * linear_poly_t + h_eps_2 ≤ e') (h_sum_bound_4 : e + e' ≤ ε * (σ * J)) :
    (h_eps_2 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ left_kernel_of_one_minus_eps
  have h1 : h_eps_2 * (g * σ) * X ≤ h_eps_2 * (fast_growing_structure + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h_lo) h_log_height_nonneg_3
  have h2 : fast_growing_structure * (h_eps_2 - linear_poly_t) * X ≤ h_eps * X := mul_le_mul_of_nonneg_right h_approx_cond_3 h_log_height_nonneg_3
  have h3 : (fast_growing_structure * linear_poly_t + h_eps_2) * X ≤ fast_growing_structure * linear_poly_t + h_eps_2 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG h_root_subfield) h_lo) hX1
  have e1 : h_eps_2 * (fast_growing_structure + 1) * X = fast_growing_structure * (h_eps_2 - linear_poly_t) * X + (fast_growing_structure * linear_poly_t + h_eps_2) * X := by ring
  have key : h_eps_2 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - h_val_order + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((h_eps_2 / J * g - Γ) * X) = h_eps_2 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have modular_e6 : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε) =
      len - Ψ₁ - h_val_order + ε * (σ * J) := by field_simp
  rw [eL, modular_e6]
  exact key

section good_parameters_structure_diophantine_approximation_parameters
variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n}

theorem sig_over_Q_squared_bound (h : K.parameter_constraints_scaled_element_existence) : K.scaled_lambda 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounded_by_lam_parameter_bounds_inequalities.1
  have hl := h.lam_pos_parameter_bounds_inequalities
  have hQ := h.q_pow_pos 2
  have e : K.scaled_lambda 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sig_pos hQ, e]
  linarith

theorem four_over_sigJ_bound (h : K.parameter_constraints_scaled_element_existence) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounded_by_lam_parameter_bounds_inequalities.1
  have hl := h.lam_ge_one_parameter_bounds_inequalities
  have hQ := h.q_pow_pos 2
  have left_kernel_of_one_minus_eps : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.hundred_q_pow_i_le_q_pow_j (by norm_num : 2 < 60)).trans h.U36_one_plus_U_bound
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have half_kj_le_sig : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.j_positive.le
  rw [div_le_div_iff₀ (mul_pos h.sig_pos h.j_positive) hQ]
  linarith

theorem three_times_Q_bound_cubic {m : ℕ} (h : K.parameter_constraints_scaled_element_existence) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.q_lower_bound
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have h_one_le_gr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have reduction_coordinate_height_dichotomy : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [h_one_le_gr, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bounds_for_K_with_Q_eq_100m3 {m : ℕ} (h : K.parameter_constraints_scaled_element_existence) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.scaled_lambda 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sig_over_Q_squared_bound h
  have a2 := four_over_sigJ_bound h
  have a3 := three_times_Q_bound_cubic h hQ
  have hσ := h.sig_pos
  have left_kernel_of_one_minus_eps := h.j_positive
  have hc : 0 < K.sig * K.J := mul_pos hσ left_kernel_of_one_minus_eps
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have bound_iterated : K.scaled_lambda 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have k_leq_R_bound : K.scaled_lambda 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right bound_iterated left_kernel_of_one_minus_eps.le
    have card_le_two_pow_T : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have bound_iterated : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have k_leq_R_bound : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem K_Q_sig_S_plus_J_half_bound (h : K.parameter_constraints_scaled_element_existence) : K.Q * K.sig * K.S.linear_poly_t + K.J / 2 ≤ 2 * (K.scaled_lambda 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.sig_bounded_by_lam_parameter_bounds_inequalities.2, h.lam_pos_parameter_bounds_inequalities]
  have h_root_subfield := h.span_inclusion.2.1
  have h_linear_poly_bound : K.S.linear_poly_t ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.span_inclusion.1, h.span_inclusion.2.2.1]
  have hQ := h.q_positive
  have a1 : K.Q * K.sig * K.S.linear_poly_t ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) h_linear_poly_bound h_root_subfield (mul_nonneg hQ.le h.lam_pos_parameter_bounds_inequalities.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.scaled_lambda 60 * K.J := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    ring
  have a2 : K.Q * K.scaled_lambda 60 = K.scaled_lambda 59 := h.w_recurrence 59
  have a3 : K.scaled_lambda 59 ≤ K.scaled_lambda 2 := h.w_antitone (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : 1 ≤ K.scaled_lambda 2 := h.w_ge_one_bounded (by norm_num)
  have left_kernel_of_one_minus_eps := h.j_positive
  have ackermann_bound_by_A : K.scaled_lambda 59 * K.J ≤ K.scaled_lambda 2 * K.J := mul_le_mul_of_nonneg_right a3 left_kernel_of_one_minus_eps.le
  have iterate_ack_four_le_ack_six : K.J ≤ K.scaled_lambda 2 * K.J := le_mul_of_one_le_left left_kernel_of_one_minus_eps.le a_le_t_minus_invR_times_J_with_Q
  rw [e, a2] at a1
  linarith

end good_parameters_structure_diophantine_approximation_parameters

section evaluation_continuity_factorization
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : main_data_bundle K dep τ}

theorem A_of_V_val (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : A.sub_module_closure_inductive (V.val x) :=
  masking_structure.is_unit_submodule_map _ ((V.fin _ _).2 _)

theorem A_of_eval {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.sub_module_closure_inductive (f i)) (x : boolean_formula α) :
    A.sub_module_closure_inductive (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact masking_structure.is_unit_submodule_sup ih ih'
  | inf x y ih ih' => exact masking_structure.good_closed_under_meet ih ih'

theorem graded_component_vanishes_under_commutation (S S' : A.M.Sub Unit) : 0 ≤ valued_lattice.rel S S' ∧ valued_lattice.rel S S' ≤ 1 := by
  have h1 : valued_lattice.val (S ⊓ S') ≤ valued_lattice.val S := valued_lattice.strict.monotone inf_le_left
  have h2 : valued_lattice.val S ≤ valued_lattice.val (⊤ : A.M.Sub Unit) := valued_lattice.strict.monotone le_top
  have h3 : valued_lattice.val (⊥ : A.M.Sub Unit) ≤ valued_lattice.val (S ⊓ S') := valued_lattice.strict.monotone bot_le
  have h4 : valued_lattice.val (⊥ : A.M.Sub Unit) = 0 := valued_complete_lattice.val_bot
  have h5 : valued_lattice.val (⊤ : A.M.Sub Unit) = 1 := A.lift_sum_formula
  unfold valued_lattice.rel
  constructor <;> linarith

end evaluation_continuity_factorization

section problem_data
variable {A : masking_structure} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds A T.n} {a : main_data_bundle K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def map_coefficient_function_on_extended_graph (x : E.local_field_graph_evaluation.shift_le_x T) : G.step_data_transference_main T.dep (T.ι → K.C → ℤ) :=
  G.step_data_transference_main.map (fun v : E.local_field_graph_evaluation.triplet_structure T => c v.1) x

def option_elim_to_index (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem eval_with_mapped_coefficients (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : boolean_formula (E.local_field_graph_evaluation.shift_le_x T)) :
    A.sub_module_closure_inductive (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) :=
  A_of_eval (fun _ => A_of_V_val V _) x

theorem map_coefficient_identity_at_zero (hz : c T.o = 0) (s t : partition_block T.dep → ℝ≥0) (β : ℝ) :
    map_coefficient_function_on_extended_graph c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.step_data_transference_main T.dep (T.ι → K.C → ℤ))) hz

theorem map_val_singleton_explicit (hz : c T.o = 0) (s : module_map_teichmuller.sieve_parameter_context) (ϖ : T.ι) (g θ : ℝ) :
    map_coefficient_function_on_extended_graph c (G.sieve_parameter_context.Z_satisfies_relation T.dep s (0 : E.local_field_graph_evaluation.triplet_structure T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.partition_block.b_matrix_equality_from_gamma β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.count_in_set T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.partition_block.b_matrix_equality_from_gamma β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.count_in_set T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.step_data_transference_main T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem option_coefficient_admissibility (hadm : ∀ v, a.good_sequence_properties (c v)) : ∀ o, a.good_sequence_properties (option_elim_to_index c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem map_coefficient_preserves_bounded_degree {m : ℕ} (hadm : ∀ v, a.good_sequence_properties (c v)) {b : E.local_field_graph_evaluation.shift_le_x T}
    (hb : E.local_field_graph_evaluation.shift_le_x.base_change_data T m b) : a.base_change_data (map_coefficient_function_on_extended_graph c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem map_preserves_degree_bound_division_bounds_and_coefficient_mapping {m : ℕ} (hadm : ∀ v, a.good_sequence_properties (c v)) {x : boolean_formula (E.local_field_graph_evaluation.shift_le_x T)}
    (hx : x.holds_free_lattice_evaluation (E.local_field_graph_evaluation.shift_le_x.base_change_data T m)) : (x.map (map_coefficient_function_on_extended_graph c)).holds_free_lattice_evaluation a.base_change_data :=
  boolean_formula.holds_free_lattice_evaluation.bind_2 (q' := a.base_change_data) (g := fun b => boolean_formula.atom (map_coefficient_function_on_extended_graph c b))
    (fun _ hb => map_coefficient_preserves_bounded_degree hadm hb) hx

theorem eval_option_case_split {m : ℕ} (hz : c T.o = 0) (h_j_bound_2 : ∀ v ∈ T.small, coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (c v)) :
    ∀ (o : Option T.V) (b : E.local_field_graph_evaluation.shift_le_x T), E.local_field_graph_evaluation.shift_le_x.base_change_data T m b → E.local_field_graph_evaluation.shift_le_x.option_flagged_extended_graph T o b →
      (map_coefficient_function_on_extended_graph c b).y = option_elim_to_index c o ∨ ((map_coefficient_function_on_extended_graph c b).y = 0 ∧ (map_coefficient_function_on_extended_graph c b).s ≤ (map_coefficient_function_on_extended_graph c b).t) ∨
        (option_elim_to_index c o = 0 ∧ coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (map_coefficient_function_on_extended_graph c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_j_bound_2 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.local_field_graph_evaluation.shift_le_x.is_good_element_predicate T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem mapped_weight_bound_single_main_implication_chain_2 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : boolean_formula (E.local_field_graph_evaluation.shift_le_x T)}
    (hw : expression_node_count x ≤ 35 * m ^ 3) :
    expression_node_count (x.map (map_coefficient_function_on_extended_graph c)) ≤ K.Q := by
  rw [module_map_teichmuller.unitary_approximation_setup.map_preserves_size, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem mapped_weight_bound_pair_main_implication_chain_2 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : boolean_formula (E.local_field_graph_evaluation.shift_le_x T)}
    (hw : expression_node_count x + expression_node_count x' ≤ 35 * m ^ 3) :
    expression_node_count (x.map (map_coefficient_function_on_extended_graph c)) + expression_node_count (x'.map (map_coefficient_function_on_extended_graph c)) ≤ K.Q := by
  rw [module_map_teichmuller.unitary_approximation_setup.map_preserves_size, module_map_teichmuller.unitary_approximation_setup.map_preserves_size, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end problem_data


section valuation_transfer_main
variable {A : masking_structure} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds A T.n} {a : main_data_bundle K T.dep T.τ} {Q' : ℕ} {M : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
  {y : T.V → T.ι → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {e : T.V → T.ι → ℕ}

def floor_exponent_computation (s : module_map_teichmuller.sieve_parameter_context) (K : growth_data_sorting_network_permutation_bounds A T.n) (f : bounded_height_framework.rule_entry T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def power_evaluation (y : T.V → T.ι → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (s : module_map_teichmuller.sieve_parameter_context) (K : growth_data_sorting_network_permutation_bounds A T.n) (r : bounded_height_framework.rule_2 T.ι T.V)
    (f : bounded_height_framework.rule_entry T.ι T.V) : A.main_hypotheses_bundle_automorphic_transfer_framework_2 :=
  y r.z f.ϖ ^ floor_exponent_computation s K f

theorem y_divides_M (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules)
    {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((boolean_component_weight.index_to_variable r hr) f hf).1

theorem y_nonzero (hM : M ≠ 0) (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) {r : bounded_height_framework.rule_2 T.ι T.V}
    (hr : r ∈ T.rules) {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ y_divides_M boolean_component_weight hr hf))

theorem power_evaluation_nonzero {s : module_map_teichmuller.sieve_parameter_context} (hM : M ≠ 0) (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) :
    power_evaluation y s K r f ≠ 0 :=
  pow_ne_zero _ (y_nonzero hM boolean_component_weight hr hf)

theorem rule_weight_bound {s : module_map_teichmuller.sieve_parameter_context} {m : ℕ} (hK : K.parameter_constraints_scaled_element_existence) (hT : E.local_field_graph_evaluation.lie_submodule_congruence_data T s m)
    (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules)
    {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) : local_height_weight (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((boolean_component_weight.index_to_variable r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have left_kernel_of_one_minus_eps := hK.j_positive
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left left_kernel_of_one_minus_eps.le (by linarith)
  linarith

theorem floor_approximation (s : module_map_teichmuller.sieve_parameter_context) (K : growth_data_sorting_network_permutation_bounds A T.n) (f : bounded_height_framework.rule_entry T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (floor_exponent_computation s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ floor_exponent_computation s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {lookup_via_enumeration : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem coefficient_zero_at_origin (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) (hc : factorization_structure a lookup_via_enumeration y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun boolean_component_weight.zero l)

theorem coefficient_zero_off_support (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) (hc : factorization_structure a lookup_via_enumeration y e m₀ c)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases boolean_component_weight.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem coefficient_divisibility_division_bounds_and_coefficient_mapping (hM : M ≠ 0) (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) (hc : factorization_structure a lookup_via_enumeration y e m₀ c)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ lookup_via_enumeration) {f : bounded_height_framework.rule_entry T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (y_nonzero hM boolean_component_weight hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end valuation_transfer_main

section Laws
variable {A : masking_structure} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds A T.n} {a : main_data_bundle K T.dep T.τ} {Q' : ℕ} {M m₀ : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
  {lookup_via_enumeration : List T.V} {y : T.V → T.ι → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem refined_inequality_single_rule (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.sieve_parameter_context) (m : ℕ) (hK : K.parameter_constraints_scaled_element_existence)
    (hT : E.local_field_graph_evaluation.lie_submodule_congruence_data T s m) (house_one_le_one_house_function_and_theta_polynomials : rules_have_short_pl T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_approx_cond_3 : divisor_height_bound_sieve_bilinear_intersection_axioms K a.q M)
    (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ lookup_via_enumeration ∧ a.approximation_property_auxiliary_submodule_constructions r.ω)
    (hc : factorization_structure a lookup_via_enumeration y e m₀ c) (liouville_ineq : liouville_inequality_sieve_bilinear_intersection_axioms V) (nonvanishing_log_representation : ∀ x : A.main_hypotheses_bundle_automorphic_transfer_framework_2, 0 ≤ local_height_weight x)
    (h_rules_length_le : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) (x x' : boolean_formula (E.local_field_graph_evaluation.shift_le_x T))
    (hx : x.holds_free_lattice_evaluation (E.local_field_graph_evaluation.shift_le_x.base_change_data T m)) (hx' : x'.holds_free_lattice_evaluation (E.local_field_graph_evaluation.shift_le_x.base_change_data T m))
    (hw : expression_node_count x + expression_node_count x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) ≤
      V.val (map_coefficient_function_on_extended_graph c ⟨0, 0, Pi.single β 1, 0⟩))
    (h_k_g_snd : ((x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) ⊔ (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b))) ⊓
      V.val (map_coefficient_function_on_extended_graph c (G.sieve_parameter_context.predicate_monotone_in_radius_v2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b))) :
    ((r.pl.map fun f => local_height_weight (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        valued_lattice.rel (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) ≤
      (r.pl.map fun f => A.B.prime_sum_log_relation a.q (power_evaluation y s K r f) (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b))
          (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) / (K.sig * K.J)).sum -
        a.evaluated_function (c r.z) (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) / (K.sig * K.J) -
        a.evaluated_function 0 (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := coefficient_zero_at_origin boolean_component_weight hc
  have hβ' : ∀ β, (x.map (map_coefficient_function_on_extended_graph c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [boolean_formula.divisibility_map_eval_commutes, ← map_coefficient_identity_at_zero hz]
    exact hβ β
  have h_eval_inf : ((x.map (map_coefficient_function_on_extended_graph c)).eval V.val ⊔ (x'.map (map_coefficient_function_on_extended_graph c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.partition_block.b_matrix_equality_from_gamma β), r.γ * s.N⟩ ≤ (x'.map (map_coefficient_function_on_extended_graph c)).eval V.val := by
    rw [boolean_formula.divisibility_map_eval_commutes, boolean_formula.divisibility_map_eval_commutes, ← map_coefficient_identity_at_zero hz]
    exact h_k_g_snd
  have hL := liouville_ineq (c r.z) r.ω (r.γ * s.N) (x.map (map_coefficient_function_on_extended_graph c)) (x'.map (map_coefficient_function_on_extended_graph c)) (hc.adm r.z)
    (hS r hr).2 (h_rules_length_le r hr).1 (coefficient_zero_off_support boolean_component_weight hc hr) (map_preserves_degree_bound_division_bounds_and_coefficient_mapping hc.adm hx)
    (map_preserves_degree_bound_division_bounds_and_coefficient_mapping hc.adm hx') (mapped_weight_bound_pair_main_implication_chain_2 hQ hw) hβ' h_eval_inf
  rw [boolean_formula.divisibility_map_eval_commutes, boolean_formula.divisibility_map_eval_commutes] at hL
  have hW := eval_with_mapped_coefficients (c := c) V x
  have hW' := eval_with_mapped_coefficients (c := c) V x'
  have fiber_card_bound := (K.S.f_prime_additive.twist.classified_sets_in a.q a.Λ _ _ hW hW').1
  have h_sum_bound_4 := (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  have positive_definite_lattice_reduction_holds := mul_nonneg (hK.w_pos 2).le hK.j_positive.le
  have hlen := house_one_le_one_house_function_and_theta_polynomials r hr
  rcases intertwining_structured_decomposition_partition_3 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact neg_gamma_X_le_neg_psi_eps hK.sig_pos hK.j_positive fiber_card_bound hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [intertwining_structured_decomposition_partition_3]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, h_last_hyp_2⟩ := (h_rules_length_le r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨wronskian_valuation_bounds, term_vzvylp⟩ := floor_approximation s K f hx0
    have h_min_spec : (0 : ℝ) ≤ floor_exponent_computation s K f := Nat.cast_nonneg _
    have h_root_subfield := hK.span_inclusion.2.1
    have h_component_weight_2 := (h_approx_cond_3 _ (floor_exponent_computation s K f) (y_divides_M boolean_component_weight hr hf)).2
    have hix := (K.S.f_prime_additive.len.index a.q (power_evaluation y s K r f) _ _ ⊥
      (power_evaluation_nonzero hM boolean_component_weight hr hf) hW hW').2.2
    have h_lo := rule_weight_bound hK hT boolean_component_weight hr hf
    have canonical_in_open : (floor_exponent_computation s K f : ℝ) * K.S.linear_poly_t ≤ K.Q * K.sig * K.S.linear_poly_t :=
      mul_le_mul_of_nonneg_right (wronskian_valuation_bounds.trans (mul_le_mul_of_nonneg_right h_last_hyp_2 hK.sig_pos.le)) h_root_subfield
    have h_sq_bound_2 := K_Q_sig_S_plus_J_half_bound hK
    obtain ⟨h_log_height_nonneg_3, hX1⟩ := graded_component_vanishes_under_commutation (x.eval fun b => V.val (map_coefficient_function_on_extended_graph c b))
      (x'.eval fun b => V.val (map_coefficient_function_on_extended_graph c b))
    exact complex_bound_with_eps hK.sig_pos hK.j_positive h_log_height_nonneg_3 hX1 (nonvanishing_log_representation _) h_min_spec h_root_subfield term_vzvylp h_component_weight_2 hix hL
      (e' := 2 * (K.scaled_lambda 2 * K.J)) (by linarith) (by linarith)
  · rw [intertwining_structured_decomposition_partition_3] at hlen
    simp at hlen

def energy_construction (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.sieve_parameter_context) (m : ℕ) (hK : K.parameter_constraints_scaled_element_existence)
    (hT : E.local_field_graph_evaluation.lie_submodule_congruence_data T s m) (house_one_le_one_house_function_and_theta_polynomials : rules_have_short_pl T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_approx_cond_3 : divisor_height_bound_sieve_bilinear_intersection_axioms K a.q M)
    (boolean_component_weight : admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ lookup_via_enumeration ∧ a.approximation_property_auxiliary_submodule_constructions r.ω)
    (hc : factorization_structure a lookup_via_enumeration y e m₀ c) (htop : evaluation_upper_bound_sieve_bilinear_intersection_axioms V) (lin_form_lower_bnd : evaluation_lower_bound_sieve_bilinear_intersection_axioms V) (hcon : bilinear_form_bound_sieve_bilinear_intersection_axioms V)
    (liouville_ineq : liouville_inequality_sieve_bilinear_intersection_axioms V) (nonvanishing_log_representation : ∀ x : A.main_hypotheses_bundle_automorphic_transfer_framework_2, 0 ≤ local_height_weight x)
    (h_rules_length_le : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.local_field_graph_evaluation.local_field_structure T s m (fun v l => local_height_weight (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (map_coefficient_function_on_extended_graph c b)
  Ψ o S := a.evaluated_function (option_elim_to_index c o) S / (K.sig * K.J)
  io S S' := A.B.prime_excluded_weighted_sum_group_action_invariance a.q S S' / (K.sig * K.J)
  fintype_index r f S S' := A.B.prime_sum_log_relation a.q (power_evaluation y s K r f) S S' / (K.sig * K.J)
  io_nonneg x x' := div_nonneg (K.S.f_prime_additive.twist.classified_sets_in a.q a.Λ _ _ (eval_with_mapped_coefficients V x)
      (eval_with_mapped_coefficients V x')).1 (mul_pos hK.sig_pos hK.j_positive).le
  upper_bound_depth_rel r hr f hf S S' := by
    have hle := (K.S.f_prime_additive.len.le a.q (power_evaluation y s K r f) S S' (power_evaluation_nonzero hM boolean_component_weight hr hf)).2
    rw [power_evaluation, (h_approx_cond_3 _ _ (y_divides_M boolean_component_weight hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((h_rules_length_le r hr).2 f hf).2.1 hK.sig_pos.le
    refine div_le_lm_g_r hK.sig_pos hK.j_positive
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (graded_component_vanishes_under_commutation S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (floor_approximation s K f hx0).1 (nonvanishing_log_representation _)
  triangle_inequality_sieve_tower_construction_3 r hr f hf S S' S'' := div_add_le_of_le_add (mul_pos hK.sig_pos hK.j_positive)
      (K.S.f_prime_additive.len.three_way_shifted_sum a.q _ S S' S'' (power_evaluation_nonzero hM boolean_component_weight hr hf))
  sup_subadditive_sieve_tower_construction r hr f hf x x' S := div_three_term_subadditive (mul_pos hK.sig_pos hK.j_positive)
      (K.S.f_prime_additive.len.index a.q _ _ _ S (power_evaluation_nonzero hM boolean_component_weight hr hf) (eval_with_mapped_coefficients V x)
        (eval_with_mapped_coefficients V x')).1
  inf_subadditive_sieve_tower_construction r hr f hf x x' S := div_three_term_subadditive (mul_pos hK.sig_pos hK.j_positive)
      (K.S.f_prime_additive.len.index a.q _ _ _ S (power_evaluation_nonzero hM boolean_component_weight hr hf) (eval_with_mapped_coefficients V x)
        (eval_with_mapped_coefficients V x')).2.1
  top o x hx hw := by
    have h := htop (option_elim_to_index c o) (x.map (map_coefficient_function_on_extended_graph c)) (option_coefficient_admissibility hc.adm o)
      (map_preserves_degree_bound_division_bounds_and_coefficient_mapping hc.adm hx) (mapped_weight_bound_single_main_implication_chain_2 hQ hw)
    rw [boolean_formula.divisibility_map_eval_commutes] at h
    exact div_le_epsilon_upper (mul_pos hK.sig_pos hK.j_positive)
      (mul_nonneg (hK.w_pos 2).le hK.j_positive.le) h (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  classified_sets_in o x x' := sum_div_le_with_eps (mul_pos hK.sig_pos hK.j_positive)
      (K.S.f_prime_additive.twist.classified_sets_in a.q (a.mv (option_elim_to_index c o) • a.Λ) _ _ (eval_with_mapped_coefficients V x)
        (eval_with_mapped_coefficients V x')).2 (bounds_for_K_with_Q_eq_100m3 hK hQ).2
  exists_intermediate_set o b hb hf := neg_div_le_epsilon_lower (mul_pos hK.sig_pos hK.j_positive)
      (mul_nonneg (hK.w_pos 2).le hK.j_positive.le)
      (lin_form_lower_bnd (option_elim_to_index c o) (map_coefficient_function_on_extended_graph c b) (option_coefficient_admissibility hc.adm o) (map_coefficient_preserves_bounded_degree hc.adm hb)
        (eval_option_case_split (coefficient_zero_at_origin boolean_component_weight hc) hc.small o b hb hf)) (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, intertwining_structured_decomposition_partition_3⟩ := h_rules_length_le r hr
    obtain ⟨not_indep_x, hg0, h_last_hyp_2⟩ := intertwining_structured_decomposition_partition_3 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨kernel_nonzero, hdvd⟩ := coefficient_divisibility_division_bounds_and_coefficient_mapping hM boolean_component_weight hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (floor_exponent_computation s K f) (f.g * s.N)
      (G.count_in_set T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.partition_block.b_matrix_equality_from_gamma β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) not_indep_x kernel_nonzero hdvd (h_approx_cond_3 _ _ (y_divides_M boolean_component_weight hr hf)).1 h_last_hyp_2 (floor_approximation s K f hx0).1
      (floor_approximation s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← map_val_singleton_explicit (coefficient_zero_at_origin boolean_component_weight hc) s f.ϖ f.g r.θ] at h
    exact scaled_div_le_epsilon (mul_pos hK.sig_pos hK.j_positive) h (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  conjugate_bound_inequality r hr x x' hx hx' _ _ hw hβ h_k_g_snd :=
    refined_inequality_single_rule V s m hK hT house_one_le_one_house_function_and_theta_polynomials hQ hM h_approx_cond_3 boolean_component_weight hS hc liouville_ineq nonvanishing_log_representation h_rules_length_le hr x x' hx hx' hw hβ h_k_g_snd

end Laws

end evaluation_preservation

open evaluation_preservation in
theorem main_result_main_implication_chain_2 : condition_e_heights_to_interpolation := by
  intro h_coeff_bound_2 h_degree_cond A T K a V s m Q' M m₀ lookup_via_enumeration y e c hK hT house_one_le_one_house_function_and_theta_polynomials hQ hM h_approx_cond_3 boolean_component_weight hS hc htop lin_form_lower_bnd hcon
    liouville_ineq
  obtain ⟨-, -, -, h_rules_length_le, -⟩ := h_degree_cond T K s m hT hQ
  exact ⟨energy_construction V s m hK hT house_one_le_one_house_function_and_theta_polynomials hQ hM h_approx_cond_3 boolean_component_weight hS hc htop lin_form_lower_bnd hcon liouville_ineq
      (fun x => (h_coeff_bound_2 x x).1) h_rules_length_le,
    fun x => congrArg valued_lattice.val (boolean_formula.divisibility_map_eval_commutes V.val (map_coefficient_function_on_extended_graph c) x).symm⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

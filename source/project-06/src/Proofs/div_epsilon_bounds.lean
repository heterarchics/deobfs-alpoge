import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem log_nat_abs_eq (x : ℤ) : bounded_height_framework.negation_vector x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [bounded_height_framework.negation_vector]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [bounded_height_framework.negation_vector, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem fin_sum_eq_list_map_sum_main_implication_chain_2 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← fin_sum_eq_list_map_sum_main_implication_chain_2 F l]
    simp

theorem div_le_epsilon_upper {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_div_le_epsilon_lower {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem scaled_div_le_epsilon {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_add_le_of_le_add {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_three_term_subadditive {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem sum_div_le_with_eps {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem luminosity_distance_bound {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ left_kernel_of_one_minus_eps), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff left_kernel_of_one_minus_eps.ne']
  ring

theorem fintype_scaled_sum_inequality {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_val_order E ε : ℝ} (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J)
    (reduction_coordinate_height_dichotomy : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - h_val_order + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ left_kernel_of_one_minus_eps
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff left_kernel_of_one_minus_eps.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := reduction_coordinate_height_dichotomy.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (h_val_order / (σ * J)) = h_val_order := mul_div_cancel₀ _ hc.ne'
  have inverse_complexity_factor : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (h_val_order / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [inverse_complexity_factor, e₁, e₀, eL]
  linarith

theorem list_scaled_sum_inequality {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ h_val_order E ε : ℝ} (hσ : 0 < σ)
    (left_kernel_of_one_minus_eps : 0 < J) (reduction_coordinate_height_dichotomy : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_val_order + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε := by
  rw [← fin_sum_eq_list_map_sum_main_implication_chain_2, ← fin_sum_eq_list_map_sum_main_implication_chain_2]
  exact fintype_scaled_sum_inequality (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ left_kernel_of_one_minus_eps reduction_coordinate_height_dichotomy hL hE

section parameter_constraints_germ_weight_and_complexity_bounds
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n}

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
  · have exponential_size_bound : K.scaled_lambda 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have product_le_exponential : K.scaled_lambda 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right exponential_size_bound left_kernel_of_one_minus_eps.le
    have card_le_two_pow_threshold : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have exponential_size_bound : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have product_le_exponential : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end parameter_constraints_germ_weight_and_complexity_bounds

section evaluation_continuity_factorization
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : main_data_bundle K dep τ}

theorem main_data_bundle.auxiliary_structure_auxiliary_submodule_constructions.A_of_V_val (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → ℤ)) : A.sub_module_closure_inductive (V.val x) :=
  adelic_structure.act_preserves _ ((V.fin _ _).2 _)

theorem A_of_eval {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.sub_module_closure_inductive (f i)) (x : boolean_formula α) : A.sub_module_closure_inductive (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact adelic_structure.vanishing_sup ih ih'
  | inf x y ih ih' => exact adelic_structure.vanishing_inter ih ih'

end evaluation_continuity_factorization

section problem_data
variable {A : adelic_structure} {d : entropy_structure A} (T : problem_data) {K : growth_data_sorting_network_permutation_bounds d T.n} (a : main_data_bundle K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def map_val_to_G (x : local_field_graph_evaluation.tale_point_data T) : G.step_data_transference_main T.dep (T.ι → ℤ) :=
  G.step_data_transference_main.map (fun v : local_field_graph_evaluation.tree_truncation_data T => index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1) x

def option_elim_to_index (o : Option T.V) : T.ι → ℤ := o.elim 0 (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e)

variable {T a y e}

theorem eval_of_mapped_val_admissible (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : boolean_formula (local_field_graph_evaluation.tale_point_data T)) :
    A.sub_module_closure_inductive (x.eval fun b => V.val (map_val_to_G T a y e b)) :=
  A_of_eval (fun _ => V.A_of_V_val _) x

theorem map_val_zero_case (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0) (s t : partition_block T.dep → ℝ≥0) (β : ℝ) :
    map_val_to_G T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.step_data_transference_main T.dep (T.ι → ℤ))) hz

theorem map_val_singleton_explicit (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0) (s : module_map_teichmuller.ultrafilter_data) (ϖ : T.ι) (g θ : ℝ) :
    map_val_to_G T a y e (G.ultrafilter_data.of_target T.dep s (0 : local_field_graph_evaluation.tree_truncation_data T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.partition_block.fst_2 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.count_in_set T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o, fun β => if G.partition_block.fst_2 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.count_in_set T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.step_data_transference_main T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem option_coefficient_admissibility (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) : ∀ o, a.good_sequence_properties (option_elim_to_index T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem map_val_preserves_bounded_degree {m : ℕ} (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) {b : local_field_graph_evaluation.tale_point_data T}
    (hb : local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m b) : a.valid_encoding_structure_conditional_midpoint_protocol (map_val_to_G T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem map_preserves_bounded_degree_poly {m : ℕ} (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) {x : boolean_formula (local_field_graph_evaluation.tale_point_data T)}
    (hx : x.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m)) : (x.map (map_val_to_G T a y e)).holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol :=
  boolean_formula.holds_free_lattice_evaluation.bind_2 (q' := a.valid_encoding_structure_conditional_midpoint_protocol) (g := fun b => boolean_formula.atom (map_val_to_G T a y e b)) (fun _ hb => map_val_preserves_bounded_degree hadm hb) hx

theorem eval_option_case_split {m : ℕ} (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0)
    (h_j_bound_2 : ∀ v ∈ T.small, coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) :
    ∀ (o : Option T.V) (b : local_field_graph_evaluation.tale_point_data T), local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m b → local_field_graph_evaluation.tale_point_data.option_flagged_extended_graph T o b →
      (map_val_to_G T a y e b).y = option_elim_to_index T a y e o ∨
        ((map_val_to_G T a y e b).y = 0 ∧ (map_val_to_G T a y e b).s ≤ (map_val_to_G T a y e b).t) ∨
        (option_elim_to_index T a y e o = 0 ∧ coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (map_val_to_G T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_j_bound_2 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ local_field_graph_evaluation.tale_point_data.trivial_flag_extended_graph T b) with h | ⟨h0, hst⟩
    · left
      show index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e b.y.1 = index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e b.y.1 = 0
      rw [h0]
      exact hz

theorem mapped_weight_bound_single_main_implication_chain_2 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : boolean_formula (local_field_graph_evaluation.tale_point_data T)} (hw : expression_node_count x ≤ 35 * m ^ 3) :
    expression_node_count (x.map (map_val_to_G T a y e)) ≤ K.Q := by
  rw [module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem mapped_weight_bound_pair_main_implication_chain_2 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : boolean_formula (local_field_graph_evaluation.tale_point_data T)}
    (hw : expression_node_count x + expression_node_count x' ≤ 35 * m ^ 3) : expression_node_count (x.map (map_val_to_G T a y e)) + expression_node_count (x'.map (map_val_to_G T a y e)) ≤ K.Q := by
  rw [module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem modified_value_positivity {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem modified_value_divisibility (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end problem_data

section valuation_transfer_main
variable {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds d T.n} {a : main_data_bundle K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem rule_coefficient_nonneg {s : module_map_teichmuller.ultrafilter_data} {m : ℕ} (hT : local_field_graph_evaluation.wellformedness_conditions T s m) (hK : K.parameter_constraints_scaled_element_existence)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.ratio_pos_x.le) hK.sig_pos.le

theorem rule_value_not_divisible_by_q (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules)
    {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((boolean_component_weight.index_to_variable r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem rule_values_pairwise_coprime (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have h_submodule_pow_le := (boolean_component_weight.index_to_variable r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_submodule_pow_le i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_submodule_pow_le j i j.2 i.2 h))

theorem coefficient_zero_off_support (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e r.z l = 0 := by
  intro l hl
  rcases boolean_component_weight.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [index_zero_index_type_constructors_3, h0, zero_mul]

end valuation_transfer_main

section Laws
variable {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds d T.n} {a : main_data_bundle K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem main_inequality_single_rule (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.ultrafilter_data) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.approximation_property_auxiliary_submodule_constructions r.ω) (liouville_ineq : liouville_inequality_sieve_bilinear_intersection_axioms V) (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v))
    (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : boolean_formula (local_field_graph_evaluation.tale_point_data T)) (hx : x.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m)) (hx' : x'.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m))
    (hw : expression_node_count x + expression_node_count x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (map_val_to_G T a y e b)) ≤
      V.val (map_val_to_G T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_k_g_snd : ((x.eval fun b => V.val (map_val_to_G T a y e b)) ⊔ (x'.eval fun b => V.val (map_val_to_G T a y e b))) ⊓
      V.val (map_val_to_G T a y e (G.ultrafilter_data.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (map_val_to_G T a y e b))) :
    prime_excluded_weighted_sum_group_action_invariance A a.q (x.eval fun b => V.val (map_val_to_G T a y e b)) (x'.eval fun b => V.val (map_val_to_G T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * valued_lattice.rel (x.eval fun b => V.val (map_val_to_G T a y e b)) (x'.eval fun b => V.val (map_val_to_G T a y e b)) -
        a.evaluated_function (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e r.z) (x.eval fun b => V.val (map_val_to_G T a y e b)) - a.evaluated_function 0 (x'.eval fun b => V.val (map_val_to_G T a y e b)) + K.scaled_lambda 2 * K.J := by
  have hβ' : ∀ β, (x.map (map_val_to_G T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [boolean_formula.eval_map_determinant, ← map_val_zero_case hz]
    exact hβ β
  have h_eval_inf : ((x.map (map_val_to_G T a y e)).eval V.val ⊔ (x'.map (map_val_to_G T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.partition_block.fst_2 β), r.γ * s.N⟩ ≤ (x'.map (map_val_to_G T a y e)).eval V.val := by
    rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant, ← map_val_zero_case hz]
    exact h_k_g_snd
  have hL := liouville_ineq (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e r.z) r.ω (r.γ * s.N) (x.map (map_val_to_G T a y e))
    (x'.map (map_val_to_G T a y e)) (hadm r.z) (hS r hr) hω (coefficient_zero_off_support boolean_component_weight hr) (map_preserves_bounded_degree_poly hadm hx)
    (map_preserves_bounded_degree_poly hadm hx') (mapped_weight_bound_pair_main_implication_chain_2 hQ hw) hβ' h_eval_inf
  rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant] at hL
  exact hL

theorem sum_over_rule_pairs_bound (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.ultrafilter_data) (m : ℕ) (trivial_opaque_structure_instance : bundled_ten_property_structure) (hK : K.parameter_constraints_scaled_element_existence) (hT : local_field_graph_evaluation.wellformedness_conditions T s m)
    (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) (x x' : boolean_formula (local_field_graph_evaluation.tale_point_data T)) :
    ∑ i : Fin r.pl.length, (bounded_height_framework.negation_vector (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        valued_lattice.rel (x.eval fun b => V.val (map_val_to_G T a y e b)) (x'.eval fun b => V.val (map_val_to_G T a y e b)) -
      step_function_submodule_bounds.truncated_log_weighted_sum A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (map_val_to_G T a y e b))
        (x'.eval fun b => V.val (map_val_to_G T a y e b))) ≤
      prime_excluded_weighted_sum_group_action_invariance A a.q (x.eval fun b => V.val (map_val_to_G T a y e b)) (x'.eval fun b => V.val (map_val_to_G T a y e b)) := by
  have h := (trivial_opaque_structure_instance.exact.relation_implies_algebraicity_lie_lattice_entry_bounds A d a.q _ _ (eval_of_mapped_val_admissible (y := y) (e := e) V x)
    (eval_of_mapped_val_admissible (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => rule_coefficient_nonneg hT hK hr (List.getElem_mem i.2)) (fun i => rule_value_not_divisible_by_q boolean_component_weight hr (List.getElem_mem i.2))
    (rule_values_pairwise_coprime boolean_component_weight hr)
  simp only [← log_nat_abs_eq] at h
  exact h

theorem refined_inequality_single_rule (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.ultrafilter_data) (m : ℕ) (trivial_opaque_structure_instance : bundled_ten_property_structure) (hK : K.parameter_constraints_scaled_element_existence) (hT : local_field_graph_evaluation.wellformedness_conditions T s m)
    (hQ : K.Q = 100 * m ^ 3) (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.approximation_property_auxiliary_submodule_constructions r.ω) (liouville_ineq : liouville_inequality_sieve_bilinear_intersection_axioms V)
    (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0)
    {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : boolean_formula (local_field_graph_evaluation.tale_point_data T))
    (hx : x.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m)) (hx' : x'.holds_free_lattice_evaluation (local_field_graph_evaluation.tale_point_data.valid_encoding_structure_conditional_midpoint_protocol T m)) (hw : expression_node_count x + expression_node_count x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (map_val_to_G T a y e b)) ≤
      V.val (map_val_to_G T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_k_g_snd : ((x.eval fun b => V.val (map_val_to_G T a y e b)) ⊔ (x'.eval fun b => V.val (map_val_to_G T a y e b))) ⊓
      V.val (map_val_to_G T a y e (G.ultrafilter_data.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (map_val_to_G T a y e b))) :
    ((r.pl.map fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        valued_lattice.rel (x.eval fun b => V.val (map_val_to_G T a y e b)) (x'.eval fun b => V.val (map_val_to_G T a y e b)) ≤
      (r.pl.map fun f => step_function_submodule_bounds.truncated_log_weighted_sum A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (map_val_to_G T a y e b))
        (x'.eval fun b => V.val (map_val_to_G T a y e b)) / (K.sig * K.J)).sum -
        a.evaluated_function (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e r.z) (x.eval fun b => V.val (map_val_to_G T a y e b)) / (K.sig * K.J) -
        a.evaluated_function 0 (x'.eval fun b => V.val (map_val_to_G T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := main_inequality_single_rule V s m hQ boolean_component_weight hS liouville_ineq hadm hz hr hω x x' hx hx' hw hβ h_k_g_snd
  have reduction_coordinate_height_dichotomy := sum_over_rule_pairs_bound V s m trivial_opaque_structure_instance hK hT boolean_component_weight hr x x'
  have h_sum_bound_2 : K.scaled_lambda 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (bounds_for_K_with_Q_eq_100m3 hK hQ).1
    have h0 : 0 ≤ K.scaled_lambda 2 * K.J := mul_nonneg (hK.w_pos 2).le hK.j_positive.le
    linarith
  exact list_scaled_sum_inequality r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ))
    (fun f => step_function_submodule_bounds.truncated_log_weighted_sum A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (map_val_to_G T a y e b))
      (x'.eval fun b => V.val (map_val_to_G T a y e b)))
    (fun f => f.g * s.N) hK.sig_pos hK.j_positive reduction_coordinate_height_dichotomy hL h_sum_bound_2

def result_as_height_bound_results_restated_2 (V : a.auxiliary_structure_auxiliary_submodule_constructions) (s : module_map_teichmuller.ultrafilter_data) (m : ℕ) (trivial_opaque_structure_instance : bundled_ten_property_structure) (hK : K.parameter_constraints_scaled_element_existence) (hT : local_field_graph_evaluation.wellformedness_conditions T s m)
    (hQ : K.Q = 100 * m ^ 3) (boolean_component_weight : admissible_data_approximation_framework_2 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.approximation_property_auxiliary_submodule_constructions r.ω) (htop : evaluation_upper_bound_sieve_bilinear_intersection_axioms V)
    (lin_form_lower_bnd : evaluation_lower_bound_sieve_bilinear_intersection_axioms V) (hcon : bilinear_form_bound_sieve_bilinear_intersection_axioms V) (liouville_ineq : liouville_inequality_sieve_bilinear_intersection_axioms V) (hadm : ∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v))
    (hz : index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0) (h_j_bound_2 : ∀ v ∈ T.small, coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v))
    (h_degree_cond : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    local_field_graph_evaluation.local_field_structure T s m (fun v l => bounded_height_framework.negation_vector (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (map_val_to_G T a y e b)
  Ψ o S := a.evaluated_function (option_elim_to_index T a y e o) S / (K.sig * K.J)
  io S S' := prime_excluded_weighted_sum_group_action_invariance A a.q S S' / (K.sig * K.J)
  scaled_chain_ratio_function r f S S' := step_function_submodule_bounds.truncated_log_weighted_sum A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  io_nonneg x x' := div_nonneg (trivial_opaque_structure_instance.exact.symplectic_action_implies_matrix_en A d a.q a.Λ _ _ (eval_of_mapped_val_admissible (y := y) (e := e) V x)
      (eval_of_mapped_val_admissible (y := y) (e := e) V x')).1 (mul_pos hK.sig_pos hK.j_positive).le
  upper_bound_sieve_tower_construction r hr f hf S S' := luminosity_distance_bound hK.sig_pos hK.j_positive
      (trivial_opaque_structure_instance.steps.1 A (y r.z f.ϖ).natAbs _ S S' (rule_coefficient_nonneg hT hK hr hf)).2 (log_nat_abs_eq _)
  triangle_inequality_sieve_tower_construction_2 r hr f hf S S' S'' := div_add_le_of_le_add (mul_pos hK.sig_pos hK.j_positive)
      (trivial_opaque_structure_instance.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (rule_coefficient_nonneg hT hK hr hf))
  sup_subadditivity_sieve_tower_construction r hr f hf x x' S := div_three_term_subadditive (mul_pos hK.sig_pos hK.j_positive)
      ((trivial_opaque_structure_instance.exact.relation_implies_algebraicity_lie_lattice_entry_bounds A d a.q _ _ (eval_of_mapped_val_admissible (y := y) (e := e) V x) (eval_of_mapped_val_admissible (y := y) (e := e) V x')).2.1
        _ _ S (rule_coefficient_nonneg hT hK hr hf) (rule_value_not_divisible_by_q boolean_component_weight hr hf)).1
  inf_subadditivity r hr f hf x x' S := div_three_term_subadditive (mul_pos hK.sig_pos hK.j_positive)
      ((trivial_opaque_structure_instance.exact.relation_implies_algebraicity_lie_lattice_entry_bounds A d a.q _ _ (eval_of_mapped_val_admissible (y := y) (e := e) V x) (eval_of_mapped_val_admissible (y := y) (e := e) V x')).2.1
        _ _ S (rule_coefficient_nonneg hT hK hr hf) (rule_value_not_divisible_by_q boolean_component_weight hr hf)).2
  top o x hx hw := by
    have h := htop (option_elim_to_index T a y e o) (x.map (map_val_to_G T a y e)) (option_coefficient_admissibility hadm o) (map_preserves_bounded_degree_poly hadm hx)
      (mapped_weight_bound_single_main_implication_chain_2 hQ hw)
    rw [boolean_formula.eval_map_determinant] at h
    exact div_le_epsilon_upper (mul_pos hK.sig_pos hK.j_positive) (mul_nonneg (hK.w_pos 2).le hK.j_positive.le) h
      (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  classified_sets_in o x x' := sum_div_le_with_eps (mul_pos hK.sig_pos hK.j_positive)
      (trivial_opaque_structure_instance.exact.symplectic_action_implies_matrix_en A d a.q (a.mv (option_elim_to_index T a y e o) • a.Λ) _ _ (eval_of_mapped_val_admissible (y := y) (e := e) V x)
        (eval_of_mapped_val_admissible (y := y) (e := e) V x')).2 (bounds_for_K_with_Q_eq_100m3 hK hQ).2
  kernel_trivial_on_subspace o b hb hf := neg_div_le_epsilon_lower (mul_pos hK.sig_pos hK.j_positive)
      (mul_nonneg (hK.w_pos 2).le hK.j_positive.le)
      (lin_form_lower_bnd (option_elim_to_index T a y e o) (map_val_to_G T a y e b) (option_coefficient_admissibility hadm o) (map_val_preserves_bounded_degree hadm hb)
        (eval_option_case_split hz h_j_bound_2 o b hb hf)) (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, intertwining_structured_decomposition_partition_3⟩ := h_degree_cond r hr
    obtain ⟨not_indep_x, hg0, h_last_hyp⟩ := intertwining_structured_decomposition_partition_3 f hf
    have h := hcon (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.count_in_set T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.partition_block.fst_2 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) not_indep_x (modified_value_positivity ((boolean_component_weight.index_to_variable r hr).1 f hf).1) (modified_value_divisibility r.z f.ϖ) hg0 h_last_hyp
      (fun β => by simp only [Finset.mem_singleton])
    rw [← map_val_singleton_explicit hz s f.ϖ f.g r.θ] at h
    exact scaled_div_le_epsilon (mul_pos hK.sig_pos hK.j_positive) h (bounds_for_K_with_Q_eq_100m3 hK hQ).1
  conjugate_bound_inequality r hr x x' hx hx' _ _ hw hβ h_k_g_snd :=
    refined_inequality_single_rule V s m trivial_opaque_structure_instance hK hT hQ boolean_component_weight hS liouville_ineq hadm hz hr (h_degree_cond r hr).1 x x' hx hx' hw hβ h_k_g_snd

end Laws

theorem main_result_main_implication_chain_2 : condition_e_heights_to_interpolation := by
  intro trivial_opaque_structure_instance h_degree_cond hnum A d T K a V s m Q' y e hK hT hQ hQ' boolean_component_weight hS htop lin_form_lower_bnd hcon liouville_ineq
  obtain ⟨-, hadm, hz, h_j_bound_2⟩ := hnum T a Q' y e hK hQ' boolean_component_weight
  obtain ⟨-, -, h_rules_length_le⟩ := h_degree_cond T K s m hT hQ
  exact ⟨result_as_height_bound_results_restated_2 V s m trivial_opaque_structure_instance hK hT hQ boolean_component_weight hS htop lin_form_lower_bnd hcon liouville_ineq hadm hz h_j_bound_2 h_rules_length_le,
    fun x => congrArg valued_lattice.val (boolean_formula.eval_map_determinant V.val (map_val_to_G T a y e) x).symm⟩

end bounded_height_framework.E.ultrafilter_data

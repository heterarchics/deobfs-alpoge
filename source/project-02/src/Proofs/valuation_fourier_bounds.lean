import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.modular_lattice_metric
import Proofs.orthogonal_family_decomposition
import Proofs.counting_function_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.scale_params (canonical_choice flow_update separates_points_by_algebra_maps indicator_nonneg_real nontrivial_weight_pair)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace bilinear_bound_holds

private theorem unique_degree_one_index {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : partition_block dep, G.partition_block.fst_2 b₀ = l ∧ G.partition_block.snd_2 b₀ = 0 ∧ ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem cast_to_fin {n o : ℕ} (ho : o < n) (i : ℕ) :
    (indicator_nonneg_real (n := n) o i : Fin n → ℝ≥0) = staircase_indicator ⟨o, ho⟩ i := by
  funext j
  unfold indicator_nonneg_real staircase_indicator
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : masking_structure} {n : ℕ}

private theorem val_add_height_bound_valuation_framework (K : valuation_system_axioms A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [valuation_system_axioms.val, add_mul, Finset.sum_add_distrib]

private theorem valuation_zero_at_zero_valuation_residue_field_approximation (K : valuation_system_axioms A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [valuation_system_axioms.val]

private theorem val_single_term (K : valuation_system_axioms A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.computable_with_exp_bound) := by
  simp [valuation_system_axioms.val, Pi.single_apply, K.h_mon_empty_eq_one]

private theorem unique_index_val_shift {ι : Type} [DecidableEq ι] (K : valuation_system_axioms A n) {dep : ι → ℕ} {l : ι}
    {b₀ : partition_block dep} (hb₀ : G.partition_block.fst_2 b₀ = l) (huniq : ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.computable_with_exp_bound) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (complex_sign_to_zmod2 : K.val (z' l) = K.val (z l) + c) :
    modified_weights (fun _ : Unit => ((b₀, false) : is_norm_on_R2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (evaluate_z_on_dep K dep z) = evaluate_z_on_dep K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [modified_weights, evaluate_z_on_dep, G.step_update]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [modified_weights, evaluate_z_on_dep, G.step_update, hb₀, complex_sign_to_zmod2, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.partition_block.fst_2 β ≠ l := fun h => hβ (huniq β h)
      have kernel_nonzero : ((b₀, false) : is_norm_on_R2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [modified_weights, evaluate_z_on_dep, G.step_update, kernel_nonzero, hoff _ hl]

private theorem sub_relation_bounded_by_one (X Y : A.M.Sub Unit) : valued_lattice.rel X Y ≤ 1 := by
  have mass : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have h₁ := valued_complete_lattice.val_le_top X
  have h₂ := valued_complete_lattice.padic_val_nonneg_from_norm_bound (X ⊓ Y)
  rw [valued_lattice.rel]
  linarith

private theorem fourier_coefficient_bound_valuation_length_and_fourier_bounds (house : height_log_max_one_inequalities) (K : valuation_system_axioms A n) (hN : K.arithmetic_intersection_structure) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.sqrt_2 I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.sqrt_2 I)) :
    log_house (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have hbound_2 : 0 ≤ K.J / K.Q := div_nonneg hN.j_positive.le hN.q_positive.le
  have h_log_height_nonneg_4 : 0 ≤ X := by linarith [hX ∅, (hN.counting_function_nonneg_bounded ∅).1]
  have log_height_bound : ∀ I, log_house ((c I : A.computable_with_exp_bound) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.computable_with_exp_bound) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 (c I) (X - K.sqrt_2 I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.computable_with_exp_bound) * K.mon I)
    (X + K.J / K.Q) (add_nonneg h_log_height_nonneg_4 hbound_2) log_height_bound).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have house_pow_le_pow_house : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 house_pow_le_pow_house
    have hr := hN.field.2.1
    linarith
  simp only [valuation_system_axioms.val]
  linarith

private theorem length_bound_via_parameters {K : valuation_system_axioms A n} (hN : K.arithmetic_intersection_structure) {len G lie_subalgebra_from_embedding r : ℝ}
    (hlen : len ≤ G * lie_subalgebra_from_embedding * r) (h_min_spec : 0 ≤ G) (canonical_in_open : G ≤ K.Q * K.lam) (half_exp_bound : 0 ≤ lie_subalgebra_from_embedding)
    (hlu : lie_subalgebra_from_embedding ≤ K.growth_rate_param) (hr : r ≤ 1) : len ≤ 3 * K.scaled_lambda 2 * K.J := by
  have h_pos_2 := hN.j_positive
  have h_weight_eq_2 : K.growth_rate_param ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.root_in_subfield.2.1, hN.root_in_subfield.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.scaled_lambda 59 * K.J := by
    rw [valuation_system_axioms.arithmetic_intersection_structure.w_def_as_lam_over_Q_pow]
    have := (hN.q_pow_pos 59).ne'
    field_simp
  have h₁ : G * lie_subalgebra_from_embedding * r ≤ G * K.growth_rate_param := by
    have := mul_le_mul_of_nonneg_left hlu h_min_spec
    have h0 : 0 ≤ G * lie_subalgebra_from_embedding := mul_nonneg h_min_spec half_exp_bound
    nlinarith
  have h₂ : G * K.growth_rate_param ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul canonical_in_open h_weight_eq_2 (by linarith [hN.root_in_subfield.1]) (mul_nonneg hN.q_positive.le hN.lam_pos_parameter_bounds_inequalities.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.w_antitone (i := 2) (j := 59) (by norm_num)) h_pos_2.le
  have h₄ := mul_pos (hN.w_pos 2) h_pos_2
  linarith

private theorem midpoint_bound_valuation_length_and_fourier_bounds {K : valuation_system_axioms A n} (hN : K.arithmetic_intersection_structure) {mid Lw formal_derivative_coefficientwise partial_sum_def hg entropy_bound_m : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.scaled_lambda 4 ≤ Lw)
    (supported_by_k : Lw * mid ≤ K.k * formal_derivative_coefficientwise - partial_sum_def + entropy_bound_m) (hHL : K.k * (hg - 3 * K.scaled_lambda 9 * K.lam * K.J) ≤ partial_sum_def)
    (rep_zero_witness : formal_derivative_coefficientwise ≤ hg + K.scaled_lambda 60 * K.lam * K.J) (filter_eval_clear_denominator : entropy_bound_m ≤ K.J) : mid ≤ 5 * K.scaled_lambda 5 * K.J := by
  have h_k_le_d : (0 : ℝ) < K.k := one_pos.trans_le hk
  have h_pos_2 := hN.j_positive
  have H_product_rule : K.scaled_lambda 4 * K.scaled_lambda 5 = K.scaled_lambda 9 * K.lam := valuation_system_axioms.arithmetic_intersection_structure.w_product_formula 4 5
  have k_j_bound : K.J ≤ K.k * K.scaled_lambda 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.scaled_lambda 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.w_ge_one_bounded (by norm_num))) hN.lam_ge_one_parameter_bounds_inequalities
    exact le_mul_of_one_le_left h_pos_2.le h₂
  have h_div_le_self : (K.k : ℝ) * (K.scaled_lambda 60 * K.lam * K.J) ≤ K.k * (K.scaled_lambda 9 * K.lam * K.J) := by
    have h₁ := hN.w_antitone (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lam_pos_parameter_bounds_inequalities.le) h_pos_2.le
    exact mul_le_mul_of_nonneg_left h₂ h_k_le_d.le
  have mul_ineq := mul_le_mul_of_nonneg_left rep_zero_witness h_k_le_d.le
  have h_l_zero_2 : (K.k : ℝ) * K.scaled_lambda 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.scaled_lambda 4 * mid ≤ (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) := by
    have e : (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) = 5 * (K.k * K.scaled_lambda 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) = 5 * (K.k * (K.scaled_lambda 4 * K.scaled_lambda 5) * K.J) by
        ring, H_product_rule]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos h_k_le_d (hN.w_pos 4))

private theorem composite_length_bound {K : valuation_system_axioms A n} (hN : K.arithmetic_intersection_structure)
    {h_equiv_pair t_lower_bound_2 intermediate_real r_mid d_prime_2 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : h_equiv_pair ≤ t_lower_bound_2 + intermediate_real) (t₂ : intermediate_real ≤ r_mid + d_prime_2)
    (l₁ : t_lower_bound_2 ≤ G * r₁) (l₂ : d_prime_2 ≤ G * r₂) (hmid : r_mid ≤ 5 * K.scaled_lambda 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.scaled_lambda 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (d_a_param : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.scaled_lambda 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : h_equiv_pair ≤ 3 * K.scaled_lambda 2 * K.J := by
  have h_pos_2 := hN.j_positive
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_power_inequality_parameter_bounds_inequalities (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_power_inequality_parameter_bounds_inequalities (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.q_pow_pos 4).ne'
  have h_last_bound := hN.lam_pos_parameter_bounds_inequalities.ne'
  have hr₁' : 2 * (2 * K.scaled_lambda 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [valuation_system_axioms.arithmetic_intersection_structure.w_def_as_lam_over_Q_pow]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.scaled_lambda 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [valuation_system_axioms.arithmetic_intersection_structure.w_def_as_lam_over_Q_pow]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at d_a_param
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have qj_le_mu : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.q_positive
    have := hN.lam_pos_parameter_bounds_inequalities
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) qj_le_mu
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.scaled_lambda 3 * K.J := by
    rw [valuation_system_axioms.arithmetic_intersection_structure.w_def_as_lam_over_Q_pow]
    have := (hN.q_pow_pos 3).ne'
    field_simp
    ring
  have hfin : 90 * K.scaled_lambda 3 * K.J + 5 * K.scaled_lambda 5 * K.J ≤ 3 * K.scaled_lambda 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 2) (j := 3) (by norm_num)) h_pos_2.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 2) (j := 5) (by norm_num)) h_pos_2.le
    have h₄ := mul_pos (hN.w_pos 2) h_pos_2
    linarith
  linarith

end bilinear_bound_holds

theorem prop_implication_chain_p_main_result : implication_chain_p_main_implication_chain_2 := by
  intro house key_implies_structure_holds prop_d_main_chain prop_e_bilinear implies_approximation group_action_extension implication_chain_d implication_chain_g_main_implication_chain_2 chain_2 implication_chain_j A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz not_indep_x frame_derivative_formula hu h_weight h_last_hyp hG₁ hG₂ hs
  obtain ⟨b₀, h_b0_unique, h_unique_basis, h_unique_basis_2⟩ := bilinear_bound_holds.unique_degree_one_index not_indep_x
  have quadratic_form_bound_by_rank : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_b0_unique]
    · have h_beta_ne_l : G.partition_block.fst_2 β ≠ l := fun h => hβ (h_unique_basis_2 β h)
      simp [hβ, h_beta_ne_l]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : partition_block dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [quadratic_form_bound_by_rank β]
    constructor
    · split_ifs <;> simp
    · simp
  have nontrivial_weight_pair_instance : nontrivial_weight_pair s (0 : partition_block dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [quadratic_form_bound_by_rank b₀]; simp)⟩
  have mk := key_implies_structure_holds K hN
  obtain ⟨-, hframe⟩ := prop_e_bilinear K
  have f_is_additive := K.S.f_is_additive
  obtain ⟨y_exists, s_component_2, rep_zero_witness, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (a.F α) := a.indexed_family_indep.1
  have q_pos_2 := hN.q_positive
  have h_pos_2 := hN.j_positive
  have transfer_prop_a : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have h_k_pos : 0 < K.k := by omega
  have h_k_le_d : (0 : ℝ) < K.k := by exact_mod_cast h_k_pos
  have h_k_le_exp : (K.k : ℝ) ≤ Real.exp K.growth_rate_param := hN.nodes.2.2.2.2.1
  have h_bound_ratio_2 : K.growth_rate_param ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left h_pos_2.le (hN.q_pow_pos 12)
      (hN.q_pow_monotone (i := 12) (j := 60) (by norm_num))
    linarith [hN.root_in_subfield.2.1, hN.root_in_subfield.2.2.1]
  have h_sig_le_lam : K.sig ≤ K.lam := by linarith [hN.sig_bounded_by_lam_parameter_bounds_inequalities.2, hN.lam_pos_parameter_bounds_inequalities]
  have sig_pos_2 := hN.sig_pos
  have canonical_in_open : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul h_last_hyp h_sig_le_lam sig_pos_2.le q_pos_2.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact frame_derivative_formula (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have h_len_bound := f_is_additive.len.le a.q (u ^ G₀)
  have forall_sub_units : ∀ X Y : A.M.Sub Unit,
      A.B.prime_sum_log_relation a.q (u ^ G₀) X Y ≤ G₀ * cone_height u * valued_lattice.rel X Y := by
    intro X Y
    rw [← h_weight]
    exact (h_len_bound X Y huG).2
  have coefficient_growth_bound : ∀ z' : ι → K.C → ℤ, a.ext_is_good z' → bounded_by_exponential K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have half_exp_bound : 0 ≤ cone_height u := (house u 0).1
  have pos_power_term : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have three_x_le_j : 3 * K.x ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply frame_derivative_formula
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos pos_power_term (a.algebraic_structure_data_centralizer_adjoin_approximation l)), Real.log_pow] at h₁
      exact hN.exponential_bound_implies_zero hlt (by norm_num) h₁
    rw [h0]
    exact bilinear_bound_holds.valuation_zero_at_zero_valuation_residue_field_approximation K
  have h_lemma_eq : K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [valuation_system_axioms.lemma_nat_inequality, if_pos three_x_le_j, valuation_system_axioms.sqrt_2, if_pos rfl, sub_zero]
  let evaluate_over_D : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let denominator_clearing_condition_def : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have valuation_bound_submodule_2 : ∀ v, denominator_clearing_condition_def v ≠ 0 := fun v => by simp only [denominator_clearing_condition_def]; omega
  by_cases extended_node_to_base : ∃ v, -K.val (z l) = ((denominator_clearing_condition_def v : ℤ) : A.computable_with_exp_bound)
  ·
    obtain ⟨v, hv'⟩ := extended_node_to_base
    have h_sign : K.val (z l) = ((-(denominator_clearing_condition_def v) : ℤ) : A.computable_with_exp_bound) := by rw [Int.cast_neg, ← hv', neg_neg]
    have h_j_bound_5 : cone_height u ≤ K.growth_rate_param := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 frame_derivative_formula hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 (-(denominator_clearing_condition_def v)) K.growth_rate_param (by linarith [hN.root_in_subfield.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [denominator_clearing_condition_def]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [h_sign] at h₁ h₂
      linarith
    exact bilinear_bound_holds.length_bound_via_parameters hN (forall_sub_units _ _) (Nat.cast_nonneg G₀) canonical_in_open half_exp_bound h_j_bound_5
      (bilinear_bound_holds.sub_relation_bounded_by_one _ _)
  simp only [not_exists] at extended_node_to_base
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v, bounded_by_exponential K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 (evaluate_over_D v) := by
    intro v l' I
    have h₁ := hz l' I
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.growth_rate_param ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h_bound_ratio_2
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have sieve_exists : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l' * Real.exp (K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [h_lemma_eq]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((evaluate_over_D v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [evaluate_over_D, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l' * Real.exp (K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have val_evaluate_eq : ∀ v, K.val (evaluate_over_D v l) = K.val (z l) + ((denominator_clearing_condition_def v : ℤ) : A.computable_with_exp_bound) := by
    intro v
    simp only [evaluate_over_D, denominator_clearing_condition_def, Pi.add_apply, Pi.single_eq_same]
    rw [bilinear_bound_holds.val_add_height_bound_valuation_framework, bilinear_bound_holds.val_single_term]
  have pullback_pos_def_instance : ∀ v, twisted_all_steps_in_complement (transformed_process (a.mv (evaluate_over_D v)) a.F) (canonical_choice (lift_z_with_pair K dep (evaluate_over_D v)) a.F) K.π ∧
      compatible_weight_transfer (lift_z_with_pair K dep (evaluate_over_D v)) (K.row_at_label (is_norm_on_R2 dep))
        (modified_weights (fun _ : Unit => ((b₀, false) : is_norm_on_R2 dep)) (fun _ => (b₀, true))
          (fun _ => ((denominator_clearing_condition_def v : ℤ) : A.computable_with_exp_bound)) (evaluate_z_on_dep K dep z)) := by
    intro v
    refine ⟨a.twisted_step_bound _ (evaluation_degree_bound_weighted_homogeneity_evaluation_integral v), ?_⟩
    have hp := (hframe dep (evaluate_over_D v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [bilinear_bound_holds.unique_index_val_shift K h_b0_unique h_unique_basis_2 z (evaluate_over_D v) _ (fun l' hl' => by
      simp [evaluate_over_D, Pi.single_eq_of_ne hl']) (val_evaluate_eq v)]
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : interleave_condition (fun j : Fin n => G.wt dep s 0 (((b₀, false) : is_norm_on_R2 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : is_norm_on_R2 dep), j)) := by
    have ho : G.partition_block.snd_2 b₀ < n := by rw [h_unique_basis]; exact hN.n_positive
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : is_norm_on_R2 dep), j)) =
        indicator_nonneg_real (G.partition_block.snd_2 b₀) (0 + 1) := by
      funext j
      simp [G.wt, indicator_nonneg_real, h_unique_basis, quadratic_form_bound_by_rank]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : is_norm_on_R2 dep), j)) =
        indicator_nonneg_real (G.partition_block.snd_2 b₀) 0 := by
      funext j
      simp [G.wt, indicator_nonneg_real, h_unique_basis]
    rw [e₁, e₀, bilinear_bound_holds.cast_to_fin ho, bilinear_bound_holds.cast_to_fin ho]
    exact staircase_interleave_condition _ 0
  obtain ⟨C, hCD, h_scaling_5⟩ := group_action_extension K hN a.F (K.row_at_label (is_norm_on_R2 dep)) (evaluate_z_on_dep K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) denominator_clearing_condition_def (fun v => a.mv (evaluate_over_D v)) (fun v => lift_z_with_pair K dep (evaluate_over_D v))
    hloc (by simp) zero_set_degree_bound_degree_bounds_and_linear_dependence (fun v w h => by simpa [denominator_clearing_condition_def, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [denominator_clearing_condition_def]
      rw [abs_of_nonneg (by positivity)]
      omega)
    y_exists s_component_2 (fun P => (hframe dep z z).2.2.2.2.1 P) pullback_pos_def_instance
  have h_log_bound_4 : log_house (0 : A.computable_with_exp_bound) ≤ 3 * K.J := by
    have := (house (0 : A.computable_with_exp_bound) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have h_zero_ne_denom : ∀ v, (0 : A.computable_with_exp_bound) ≠ ((denominator_clearing_condition_def v : ℤ) : A.computable_with_exp_bound) := fun v h => by
    have h' : ((denominator_clearing_condition_def v : ℤ) : A.computable_with_exp_bound) = 0 := h.symm
    exact valuation_bound_submodule_2 v (by exact_mod_cast h')
  have h_log_inverse_eq : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_log_house_bound_13 : log_house (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I :=
      fun I => by linarith [(hN.counting_function_nonneg_bounded I).2, hN.root_in_subfield.2.2.2.2.2, div_pos h_pos_2 (hN.q_pow_pos 12)]
    have hb := bilinear_bound_holds.fourier_coefficient_bound_valuation_length_and_fourier_bounds house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [valuation_system_axioms.lemma_nat_inequality, if_pos three_x_le_j] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos pos_power_term _)])
    have h₁ := (a.interleave_sequences_transcendental_element_existence l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left h_pos_2.le (by norm_num) hN.q_at_least_100
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left h_pos_2.le q_pos_2
        (by simpa using hN.q_pow_monotone (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.U36_one_plus_U_bound
      have := hN.hundred_q_pow_i_le_q_pow_j (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.q_at_least_100]
    linarith
  have log_u_bound_2 : cone_height u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 frame_derivative_formula hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have h_unique_index := bilinear_bound_holds.unique_index_val_shift K h_b0_unique h_unique_basis_2 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have h_unique_index_val := bilinear_bound_holds.unique_index_val_shift K h_b0_unique h_unique_basis_2 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, bilinear_bound_holds.valuation_zero_at_zero_valuation_residue_field_approximation, add_neg_cancel])
  have hlhs : log_house (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact h_log_house_bound_13
  have h_lie_algebra := h_scaling_5 0 h_log_bound_4 h_zero_ne_denom
  rw [h_unique_index] at h_lie_algebra
  have rank_bound_3 := h_scaling_5 (-K.val (z l)) hlhs extended_node_to_base
  rw [h_unique_index_val] at rank_bound_3
  have h_nilpotent_3 : ∀ β, s β ≤ (0 : partition_block dep → ℝ≥0) β ∨
      Function.update z l 0 (G.partition_block.fst_2 β) = (0 : ι → K.C → ℤ) (G.partition_block.fst_2 β) := by
    intro β
    by_cases hβ : G.partition_block.fst_2 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have lie_algebra_data_inst := implies_approximation K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ h_nilpotent_3 rank_bound_3
  have rk := prop_d_main_chain K hN a.F (evaluate_z_on_dep K dep z)
  have finrank_submodule_x := prop_d_main_chain K hN a.F (K.row_at_label (is_norm_on_R2 dep))
  have span_dimension_of_left_right_multiplication_image := prop_d_main_chain K hN a.F (evaluate_z_on_dep K dep 0)
  have frame_det_component := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at frame_det_component
  have h_rk_apply := rk.back (lift_z_with_pair K dep z) (lift_z_with_pair K dep (-z)) (K.row_at_label (is_norm_on_R2 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.twisted_step_bound z (coefficient_growth_bound z hz)) ((hframe dep z z).2.2.1) frame_det_component h_lie_algebra
  have h_scaled_lambda_le : (K.k : ℝ) * (2 * K.scaled_lambda 60) ≤ K.k * K.scaled_lambda 50 := by
    have h₁ := hN.w_strict_shrink (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.w_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_k_le_d.le
  have lambda_bound_2 : (K.k : ℝ) * (2 * K.scaled_lambda 60) ≤ K.k * K.scaled_lambda 52 := by
    have h₁ := hN.w_strict_shrink (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.w_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_k_le_d.le
  have aeval_ne_zero_8 : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := implication_chain_d a hN shape K.k s 0 ((a.mv z)⁻¹ • C.ef 0) h_k_pos hwk
    (finrank_submodule_x.mono _ _ _ _ _ _ _ _ h_rk_apply h_scaled_lambda_le (by norm_num) aeval_ne_zero_8)
  rw [(mk.mv (a.mv z)⁻¹ (C.ef 0) h_lie_algebra.1.1).1] at hHL
  have hce := hN.ceil_4_bounds_parameter_bounds_inequalities
  obtain ⟨c, hc₁, hc₂, supported_by_k⟩ := f_is_additive.def_X.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.scaled_lambda 4⌉₊)
    ((K.k : ℤ) * V.tag_of s 0 b - ((K.k * ⌈K.scaled_lambda 4⌉₊ : ℕ) : ℤ)) transfer_prop_a (neg_ne_zero.2 frame_derivative_formula)
    (dvd_neg.2 hu) valuation_bound_submodule_2 extended_node_to_base (Nat.mul_pos h_k_pos hce.2.2.1)
  have h_sum_eq_20 : ∑ v, A.D (a.mv (evaluate_over_D v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [h_sum_eq_20] at supported_by_k
  have tag_minus_scaled_lt_c : (K.k : ℤ) * V.tag_of s 0 b - (K.k : ℤ) * (⌈K.scaled_lambda 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_c_bound_4 : c ≤ (K.k : ℤ) * V.tag_of s 0 b := by
    push_cast at hc₂
    linarith
  have k_times_diff_lt_c : (K.k : ℝ) * (V.tag_of s 0 b : ℝ) - (K.k : ℝ) * (⌈K.scaled_lambda 4⌉₊ : ℝ) < c := by
    exact_mod_cast tag_minus_scaled_lt_c
  have c_le_k_times_v : (c : ℝ) ≤ (K.k : ℝ) * (V.tag_of s 0 b : ℝ) := by exact_mod_cast h_c_bound_4
  have h_scaled_bound_9 : -(⌈K.scaled_lambda 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.tag_of s 0 b ∧
      (c : ℝ) / K.k - V.tag_of s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.tag_of s 0 b = ((c : ℝ) - K.k * V.tag_of s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_k_le_d]
      linarith
    · rw [div_le_iff₀ h_k_le_d]
      linarith
  have h_approx_bound_4 : |(c : ℝ) / K.k - V.tag_of s 0 b| ≤ 2 * K.scaled_lambda 4 := by
    rw [abs_le]
    constructor <;> linarith [h_scaled_bound_9.1, h_scaled_bound_9.2, hce.2.1]
  have hw₁ := V.shift_join s 0 b
  have hw₂ := V.shift_join s 0 (b - g)
  have cast_sub_mul_eq : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have h_tag_approx_bound : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.tag_of s 0 (b - g)| ≤
      5 * K.scaled_lambda 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [cast_sub_mul_eq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.w_ge_one_bounded (i := 4) (by norm_num)
    constructor <;> linarith [h_scaled_bound_9.1, h_scaled_bound_9.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := implication_chain_g_main_implication_chain_2 a hN shape K.k 2 z s 0 (C.ef 0) c (V.tag_of s 0 b) (2 * K.scaled_lambda 4) h_k_pos nontrivial_weight_pair_instance
    (rk.mono _ _ _ _ _ _ _ _ h_lie_algebra lambda_bound_2 (by norm_num) le_rfl) h_approx_bound_4
  have ts₂ := implication_chain_g_main_implication_chain_2 a hN shape K.k 2 0 s 0 (C.ef (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.tag_of s 0 (b - g)) (5 * K.scaled_lambda 4) h_k_pos nontrivial_weight_pair_instance
    (span_dimension_of_left_right_multiplication_image.mono _ _ _ _ _ _ _ _ lie_algebra_data_inst lambda_bound_2 (by norm_num) le_rfl) h_tag_approx_bound
  rw [cast_sub_mul_eq] at ts₂
  have h_good_seq_props : a.ext_is_good 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_witness_94 := ((implication_chain_j a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, nontrivial_weight_pair_instance⟩).1
  have coeff_eq_2 := ((implication_chain_j a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_good_seq_props, nontrivial_weight_pair_instance⟩).1
  have h_degree_bound_58 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (chain_2 a hN shape).2 _ _ _ _ _ _ _ h_witness_94 ts₁ h_degree_bound_58.1
  have d_a_param := (chain_2 a hN shape).2 _ _ _ _ _ _ _ ts₂ coeff_eq_2 h_degree_bound_58.2
  have hmid := bilinear_bound_holds.midpoint_bound_valuation_length_and_fourier_bounds hN (by exact_mod_cast h_k_pos) (h_len_bound _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 h_k_le_d.le) supported_by_k hHL rep_zero_witness
    hN.nodes.2.2.2.2.2.1
  have h_log_norm_bound_2 : (G₀ : ℝ) * cone_height u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul canonical_in_open log_u_bound_2 half_exp_bound (mul_nonneg q_pos_2.le hN.lam_pos_parameter_bounds_inequalities.le)
  have hd₁ := valued_lattice.rel_le_graded_stable_part (V.val ⟨z, s, 0, b⟩) ((C.ef 0).step c)
  have hd₂ := valued_lattice.rel_le_graded_stable_part ((C.ef (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact bilinear_bound_holds.composite_length_bound hN (f_is_additive.len.triangular_map _ _ _ _ _ huG) (f_is_additive.len.triangular_map _ _ _ _ _ huG)
    (forall_sub_units _ _) (forall_sub_units _ _) hmid h_log_norm_bound_2 (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) hd₁ hd₂
    dA d_a_param

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure

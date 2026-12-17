import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity
import Proofs.modular_lattice_metric
import Proofs.permutation_action_renaming

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

namespace elementary_operation_properties

theorem unit_step_is_identity {σ : Type} [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) : elementary_row_equiv Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [elementary_row_equiv]
  · simp [elementary_row_equiv, Function.update_of_ne hx]

theorem elementary_op_explicit_formula {σ : Type} [DecidableEq σ] (Z : σ → integer_valued_function) (α γ : σ) (β χ : ℤ) :
    elementary_row_equiv Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [elementary_row_equiv]
  · simp [elementary_row_equiv, hx, Function.update_of_ne hx]

theorem elementary_op_inverse {σ : Type} (g : exists_renaming_subgroup) (Z : σ → integer_valued_function) : transformed_process g⁻¹ (transformed_process g Z) = Z := by
  funext α
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g (Z α)

theorem unique_basis_element_for_degree_one {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : partition_block dep, G.partition_block.fst_2 b₀ = l ∧ G.partition_block.snd_2 b₀ = 0 ∧ ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem elementary_op_reduces_coefficient {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : dimension_parameters dep → integer_valued_function) (z : ι → ℤ) (l : ι)
    (b₀ : partition_block dep) (hb₀ : G.partition_block.fst_2 b₀ = l) (huniq : ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = b₀) :
    elementary_row_equiv (G.derivation_wronskian_property_transfer dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.derivation_wronskian_property_transfer dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [elementary_row_equiv, G.derivation_wronskian_property_transfer]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [elementary_row_equiv, G.derivation_wronskian_property_transfer, hb₀]
    · have hl : G.partition_block.fst_2 β ≠ l := fun h => hβ (huniq β h)
      simp [elementary_row_equiv, G.derivation_wronskian_property_transfer, hβ, hl]

end elementary_operation_properties

theorem graded_module_prop_implication_chain : implication_chain_p_main_implication_chain_2 := by
  intro trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain implies_approximation implication_chain_d implication_chain_g_main_implication_chain_2_2 chain_2 implication_chain_j
  intro A d n ι _ _ K dep τ a analytic_factorization_through_s shape V z l u g b s hz not_indep_x h_eval_vanishes hu hg0 h_last_hyp hs
  have hN : K.parameter_constraints_scaled_element_existence := analytic_factorization_through_s.num
  obtain ⟨b₀, h_b0_unique, h_unique_basis, h_unique_basis_2⟩ := elementary_operation_properties.unique_basis_element_for_degree_one not_indep_x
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
  have nontrivial_weight_pair_instance : nontrivial_weight_pair s (0 : partition_block dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [quadratic_form_bound_by_rank b₀, if_pos rfl]; norm_num)⟩
  have mk := key_implies_structure_holds K hN
  have rk := prop_d_main_chain K hN (dimension_parameters dep)
  have coepp_transfer := filtration_from_base K dep τ hN shape
  have product_gaussian_measure := weight_bound_from_filtration K dep τ hN shape
  obtain ⟨-, -, restated_encoding_approximation_entropy_4, -, approximation_polynomial_compatibility_encoding_approximation_entropy, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨e1, e2, -⟩ := trivial_opaque_structure_instance.steps
  have relation_implies_algebraicity_lie_lattice_entry_bounds := trivial_opaque_structure_instance.exact.relation_implies_algebraicity_lie_lattice_entry_bounds
  obtain ⟨y_exists, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : interleave_condition (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = indicator_nonneg_real (G.partition_block.snd_2 b₀) (0 + 1) := by
      funext j
      simp [G.wt, indicator_nonneg_real, h_unique_basis, quadratic_form_bound_by_rank]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = indicator_nonneg_real (G.partition_block.snd_2 b₀) 0 := by
      funext j
      simp [G.wt, indicator_nonneg_real, h_unique_basis]
    rw [e₁, e₀]
    exact coepp_transfer.false_true_indicator_interleave b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (product_gaussian_measure.weight_bound_2 1 s 0 hwk).2
    have h₂ := hN.hundred_q_pow_i_le_q_pow_j (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.Q_pos
    rw [pow_one] at h₂
    linarith
  have h_separation_3 : K.separation_data (transformed_process (a.mv z) a.F) a.canonical_lift_to_function (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { indexed_family_indep := restated_encoding_approximation_entropy_4 a.F a.canonical_lift_to_function 0 a.indexed_family_indep (a.mv z)
      sigma_tendsto_at_top := fun δ => (a.size δ).2
      card := coepp_transfer.card.2.2
      ne := by simp
      distance_p1X_2L := a.distance_p1X_2L b₀
      card_is_finite := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 y_exists
      valuation_subalgebra_mul_closed := rk.mv a.F _ _ _ _ _ (a.mv z) a.indexed_family_indep.1 hrp
      interleave_sequences_arithmetical_definability := zero_set_degree_bound_degree_bounds_and_linear_dependence
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := analytic_factorization_through_s.con _ _ _ _ _ _ h_separation_3
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have z_exp_bound : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l = Real.exp (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.max_valuation l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.j_positive.le (hN.q_pow_ge_one 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_eval_vanishes.le⟩
  have h_s_zero_pos : 0 < s₀ := by omega
  have u_dvd_s0 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have h_s_eq_z : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have h_s0_exp_bound : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := h_s_eq_z ▸ z_exp_bound
  have h_log_nonneg_10 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have log_u_bound_2 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.j_positive]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_s_zero_pos u_dvd_s0
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have transfer_prop_a : 2 ≤ K.k := hN.nodes.1
  have h_k_pos : 0 < K.k := by omega
  have h_k_le_d : (0 : ℝ) < K.k := by exact_mod_cast h_k_pos
  obtain ⟨hC₁, hC₂, c_pos, -⟩ := hN.ceil_4_bounds_parameter_bounds_inequalities
  have phi_bound : 0 ≤ g * K.sig := mul_nonneg hg0 hN.sig_pos.le
  have h_scaled_ge_one : 1 ≤ K.scaled_lambda 4 := hN.w_ge_one_bounded (by norm_num)
  have lambda_bound_2 : (K.k : ℝ) * (2 * K.scaled_lambda 60) ≤ K.k * K.scaled_lambda 52 := by
    have h₁ := hN.w_strict_shrink (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.w_antitone (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.w_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_k_le_d.le
  have h_scaled_lambda_le : (K.k : ℝ) * (2 * K.scaled_lambda 60) ≤ K.k * K.scaled_lambda 50 := by
    have h₁ := hN.w_antitone (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ h_k_le_d.le
    linarith
  have aeval_ne_zero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have h_degree_bound_45 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, supported_by_k⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.scaled_lambda 4⌉₊)
    ((K.k : ℤ) * V.tag_of s 0 b - ((K.k * ⌈K.scaled_lambda 4⌉₊ : ℕ) : ℤ)) h_s_zero_pos u_dvd_s0 (Nat.mul_pos h_k_pos c_pos)
  have tag_minus_scaled_lt_c : (K.k : ℤ) * V.tag_of s 0 b - (K.k : ℤ) * (⌈K.scaled_lambda 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_c_bound_5 : c ≤ (K.k : ℤ) * V.tag_of s 0 b := by
    push_cast at hc₂
    linarith
  have k_times_diff_lt_c : (K.k : ℝ) * (V.tag_of s 0 b : ℝ) - (K.k : ℝ) * (⌈K.scaled_lambda 4⌉₊ : ℝ) < c := by exact_mod_cast tag_minus_scaled_lt_c
  have c_le_k_times_v : (c : ℝ) ≤ (K.k : ℝ) * (V.tag_of s 0 b : ℝ) := by exact_mod_cast h_c_bound_5
  have h_scaled_bound_9 : -(⌈K.scaled_lambda 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.tag_of s 0 b ∧ (c : ℝ) / K.k - V.tag_of s 0 b ≤ 0 := by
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
    constructor <;> linarith [h_scaled_bound_9.1, h_scaled_bound_9.2]
  have hw₁ := V.shift_join s 0 b
  have hw₂ := V.shift_join s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one phi_bound
  have cast_sub_mul_eq : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have h_tag_approx_bound : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.tag_of s 0 (b - g)| ≤ 5 * K.scaled_lambda 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [cast_sub_mul_eq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [h_scaled_bound_9.1, h_scaled_bound_9.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have h_rep_zero := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, elementary_operation_properties.unit_step_is_identity] at h_rep_zero
  have h_lie_algebra : K.compatible_valuation_pair (G.derivation_wronskian_property_transfer dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.scaled_lambda 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.twisted_step_bound z hz) h_rep_zero) lambda_bound_2 (by norm_num) le_rfl
  have h_rk_apply := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ h_separation_3.indexed_family_indep.1 h_rep_zero
  rw [elementary_operation_properties.elementary_op_inverse] at h_rk_apply
  have hHL := implication_chain_d a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) h_k_pos hwk
    (rk.mono _ _ _ _ _ _ _ _ _ h_rk_apply h_scaled_lambda_le (by norm_num) aeval_ne_zero_4)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) h_rep_zero.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at supported_by_k
  have twisted_step_complement : exists_nonvanishing_homogeneous (elementary_row_equiv (transformed_process (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (elementary_row_equiv (G.derivation_wronskian_property_transfer dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [elementary_operation_properties.elementary_op_explicit_formula, elementary_operation_properties.elementary_op_explicit_formula]
    exact approximation_polynomial_compatibility_encoding_approximation_entropy _ _ _ (a.twisted_step_bound z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have rank_bound_3 := rk.off _ _ _ _ _ 97 _ twisted_step_complement (hrep s₀ h_s0_exp_bound)
  rw [hs₀, elementary_operation_properties.elementary_op_reduces_coefficient a.F z l b₀ h_b0_unique h_unique_basis_2] at rank_bound_3
  have h_nilpotent_3 : ∀ β, s β ≤ (0 : partition_block dep → ℝ≥0) β ∨ Function.update z l 0 (G.partition_block.fst_2 β) = 0 := by
    intro β
    by_cases hβ : G.partition_block.fst_2 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have lie_algebra_data_inst : K.compatible_valuation_pair (G.derivation_wronskian_property_transfer dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.scaled_lambda 60)) 97 2 := by
    rw [implies_approximation K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [implies_approximation K a.F (Function.update z l 0) s 0 _ _ _ _ _ h_nilpotent_3] at rank_bound_3
  have ts₁ := implication_chain_g_main_implication_chain_2_2 a hN shape K.k 2 z s 0 (h 0) c (V.tag_of s 0 b) (2 * K.scaled_lambda 4) h_k_pos nontrivial_weight_pair_instance h_lie_algebra h_approx_bound_4
  have ts₂ := implication_chain_g_main_implication_chain_2_2 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.tag_of s 0 (b - g))
    (5 * K.scaled_lambda 4) h_k_pos nontrivial_weight_pair_instance (rk.mono _ _ _ _ _ _ _ _ _ lie_algebra_data_inst lambda_bound_2 (by norm_num) le_rfl) h_tag_approx_bound
  rw [cast_sub_mul_eq] at ts₂
  have h_good_seq_props : a.good_sequence_properties 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_witness_61 := ((implication_chain_j a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, nontrivial_weight_pair_instance⟩).1
  have coeff_eq_x := ((implication_chain_j a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_good_seq_props, nontrivial_weight_pair_instance⟩).1
  have dA := (chain_2 a hN shape).2 _ _ (a.multidegree_induction z s 0 (V.tag_of s 0 b)) _ _ _ _ h_witness_61 ts₁ h_degree_bound_45.1
  have d_a_param := (chain_2 a hN shape).2 _ _ (a.multidegree_induction 0 s 0 (V.tag_of s 0 (b - g))) _ _ _ _ ts₂ coeff_eq_x h_degree_bound_45.2
  have omega1_relation := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : polynomial_conditions_structure.truncated_log_weighted_sum A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.scaled_lambda 5 * K.J := by
    have H_product_rule : K.scaled_lambda 4 * K.scaled_lambda 5 = K.scaled_lambda 9 * K.lam := by
      rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_product_formula]
    have k_j_bound : K.J ≤ K.k * K.scaled_lambda 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast h_k_pos
      have h₂ : (1 : ℝ) ≤ K.k * K.scaled_lambda 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.w_ge_one_bounded (by norm_num)))
          hN.lam_ge_one_parameter_bounds_inequalities
      exact le_mul_of_one_le_left hN.j_positive.le h₂
    have h_div_le_self : (K.k : ℝ) * (K.scaled_lambda 60 * K.lam * K.J) ≤ K.k * (K.scaled_lambda 9 * K.lam * K.J) := by
      have h₁ := hN.w_antitone (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.sieve_lambda_positive.le) hN.j_positive.le
      exact mul_le_mul_of_nonneg_left h₂ h_k_le_d.le
    have mul_ineq := mul_le_mul_of_nonneg_left hD h_k_le_d.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_k_le_d.le) omega1_relation
    push_cast at supported_by_k
    have key : (K.k : ℝ) * K.scaled_lambda 4 * polynomial_conditions_structure.truncated_log_weighted_sum A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) := by
      have e : (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) = 5 * (K.k * K.scaled_lambda 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.scaled_lambda 4 * (5 * K.scaled_lambda 5 * K.J) = 5 * (K.k * (K.scaled_lambda 4 * K.scaled_lambda 5) * K.J) by ring, H_product_rule]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos h_k_le_d (hN.w_pos 4))
  have hmono := (relation_implies_algebraicity_lie_lattice_entry_bounds A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ phi_bound hG₁
  have h_sig_le_lam : K.sig ≤ K.lam := by linarith [hN.sig_bounded_by_lam_parameter_bound_inequalities.2, hN.sieve_lambda_positive]
  have phi_property : g * K.sig ≤ K.Q * K.lam := mul_le_mul h_last_hyp h_sig_le_lam hN.sig_pos.le hN.Q_pos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_power_inequality_parameter_bounds_inequalities (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_power_inequality_parameter_bounds_inequalities (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have h_last_bound_2 := hN.sieve_lambda_positive.ne'
  have hq4 := (hN.q_pow_pos 4).ne'
  have hq3 := (hN.q_pow_pos 3).ne'
  have hr₁ : 2 * (2 * K.scaled_lambda 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.scaled_lambda 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    field_simp
    ring
  have hd : valued_lattice.join_meet_val_diff (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + valued_lattice.join_meet_val_diff ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at d_a_param
    refine (add_le_add dA d_a_param).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ valued_lattice.join_meet_val_diff (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [valued_lattice.symmetric_rel_decomposition]
    linarith [valued_lattice.rel_nonneg_modular_lattice_metric_2 ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ valued_lattice.join_meet_val_diff ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [valued_lattice.symmetric_rel_decomposition]
    linarith [valued_lattice.rel_nonneg_modular_lattice_metric_2 (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have h_rel_bound_3 : 0 ≤ valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _)
  have h_log_bound_10 : Real.log u * (g * K.sig) * (valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.scaled_lambda 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul log_u_bound_2 phi_property phi_bound (by linarith [hN.j_positive])
    have h₂ := mul_le_mul h₁ hrel h_rel_bound_3
      (by have := hN.j_positive; have := hN.Q_pos; have := hN.sieve_lambda_positive; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.scaled_lambda 3 * K.J := by
      rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.scaled_lambda 3 * K.J + 5 * K.scaled_lambda 5 * K.J ≤ 3 * K.scaled_lambda 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 2) (j := 3) (by norm_num)) hN.j_positive.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 2) (j := 5) (by norm_num)) hN.j_positive.le
    have h₃ := mul_pos (hN.w_pos 2) hN.j_positive
    linarith
  calc polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ phi_bound
    _ ≤ polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + polynomial_conditions_structure.truncated_log_weighted_sum A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ phi_bound)
    _ ≤ Real.log u * (g * K.sig) * valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.scaled_lambda 5 * K.J + Real.log u * (g * K.sig) * valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ phi_bound).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ phi_bound).2)
    _ = Real.log u * (g * K.sig) * (valued_lattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + valued_lattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.scaled_lambda 5 * K.J := by ring
    _ ≤ 90 * K.scaled_lambda 3 * K.J + 5 * K.scaled_lambda 5 * K.J := by linarith
    _ ≤ 3 * K.scaled_lambda 2 * K.J := hfin

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth

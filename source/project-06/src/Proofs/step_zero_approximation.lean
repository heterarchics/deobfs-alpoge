import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function)
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

private theorem step_zero_le_scaled {L : Type*} [valued_complete_lattice L] (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    simp
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, zero_div]
    exact h

private theorem step_zero_sup_bound_main_implication_chain_2 {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := step_function_structure_entropy_decomposition_determinant.step_inf_le_step_sum_orthogonal_pair_lattice_steps x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem indicator_sum_le_one_main_implication_chain_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem wt_insert_decomposition {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : partition_block dep → ℝ≥0) (c : partition_block dep) (s : Finset (partition_block dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, full_witness_property⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem main_approximation_existence_main_implication_chain_2 {A : masking_structure} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → integer_valued_function}
    {w : almost_commutes_with_matrix dep → 𝒜 → A.computable_with_exp_bound} (hR : good_carry_structure K F w) (hfr : ∀ P, matrix_nonsingularity_mod_p P w) (x : partition_block dep → A.M.F)
    (r : partition_block dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.circuit_decomposition_def F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (partition_block dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.circuit_decomposition_def F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (partition_block dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.circuit_decomposition_def F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [wt_insert_decomposition (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact step_zero_sup_bound_main_implication_chain_2 _ _ (step_zero_le_scaled _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem floor_approximation_error_bound {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : partition_block dep → ℝ≥0) (α : almost_commutes_with_matrix dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (indicator_sum_le_one_main_implication_chain_2 n (G.partition_block.snd_2 α.1))
  obtain ⟨β, full_witness_property⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem prop_implication_chain_m_holds : implication_chain_m_sieve_bilinear_intersection_axioms := by
  intro quad_form_bound filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ a hN hS V t ht
  have hr_applied := filtration_from_base K dep τ hN hS
  have hR : good_carry_structure K a.F (K.row_at_label (almost_commutes_with_matrix dep)) := prop_d_main_chain K hN a.F (K.row_at_label (almost_commutes_with_matrix dep))
  have hw : ∀ P, matrix_nonsingularity_mod_p P (K.row_at_label (almost_commutes_with_matrix dep)) := ((prop_e_bilinear K).1 (almost_commutes_with_matrix dep)).frame
  have mem_adjoin_inverse_eval : Fintype.card (almost_commutes_with_matrix dep) ≤ K.Q ^ 15 := hr_applied.card.2.2
  have h_partition_card : Fintype.card (partition_block dep) ≤ K.Q ^ 15 := by
    have h := mem_adjoin_inverse_eval
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with card_def_2
  have hN1 : 1 ≤ N := hN.q_pow_ge_one_nat 20
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have size_bound_2 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 20) (j := 21) (by norm_num)
    omega
  have h_card_bound_26 : (Fintype.card (partition_block dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (partition_block dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.hundred_q_pow_i_le_q_pow_j_nat (i := 15) (j := 16) (by norm_num)
      have := hN.q_pow_ge_one_nat 15
      omega
    calc (Fintype.card (partition_block dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ size_bound_2
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num)
  have c_le_pow : Fintype.card (partition_block dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_card_bound_26.trans (Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num)))
  let r : partition_block dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_pos_n.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.circuit_decomposition_def a.F (K.row_at_label (almost_commutes_with_matrix dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.scaled_lambda 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, reduce_polynomial_identity_to_S⟩ := main_approximation_existence_main_implication_chain_2 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.scaled_lambda 60) (hN.w_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact c_le_pow)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.circuit_decomposition_def a.F (K.row_at_label (almost_commutes_with_matrix dep)) (G.wt dep 0 t) (V.x 0 t) (K.scaled_lambda 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_descent_approx := hR.smul _ _ _ _ _ N hxt
    have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation a.F ((10 : ℕ) * K.π) :=
      ((h_sieve_axioms K hN).2 a.F a.canonical_lift_to_function a.indexed_family_indep mem_adjoin_inverse_eval).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (prop_i_approx_dist K hN a.F _ _ _ _ _ _ _ _ _ _ _ flat_case_split h_descent_approx hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (quad_form_bound K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : almost_commutes_with_matrix dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (floor_approximation_error_bound N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast mem_adjoin_inverse_eval
    set u := K.scaled_lambda 10 with hu
    have hu1 : 1 ≤ u := hN.w_ge_one_bounded (by norm_num)
    have is_homogeneous_2 : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.w_power_shift (a := 10) (i := 0) (j := 10) rfl, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda]
    have kernel_dist_bound : kernel_induced_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : kernel_induced_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.n_kappa_le_Q_lam_sq
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : almost_commutes_with_matrix dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [is_homogeneous_2]
        have hQ := hN.q_positive
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_scaled_lambda_eq_2 : (N : ℝ) * K.scaled_lambda 60 = K.scaled_lambda 40 := by
      rw [card_def_2, Nat.cast_pow]
      exact hN.w_power_shift (a := 20) rfl
    have power_shift_eq : (K.Q : ℝ) ^ 15 * K.scaled_lambda 40 = K.scaled_lambda 25 := hN.w_power_shift (a := 15) rfl
    have h_card_bound_25 : (Fintype.card (partition_block dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_partition_card
    have hE : ((Finset.univ : Finset (partition_block dep)).card : ℝ) * (N * K.scaled_lambda 60 + 1) ≤
        K.scaled_lambda 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_scaled_lambda_eq_2, ← power_shift_eq]
      have := mul_le_mul_of_nonneg_right h_card_bound_25 (by linarith [hN.w_pos 40] : (0 : ℝ) ≤ K.scaled_lambda 40 + 1)
      linarith
    have h_bound_49 : K.scaled_lambda 40 ≤ u := hN.w_antitone (by norm_num)
    have linear_bound_sq : K.scaled_lambda 25 ≤ u := hN.w_antitone (by norm_num)
    have q_pow_ge_one_2 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.q_pow_ge_one 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_q_pow_i_le_q_pow_j (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_q_pow_i_le_q_pow_j (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_obtain_mid : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) q_pow_ge_one_2
      have log_dist_bound : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          kernel_induced_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.scaled_lambda 60 + ((Finset.univ : Finset (partition_block dep)).card : ℝ) * (N * K.scaled_lambda 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_scaled_lambda_eq_2] at log_dist_bound
      rw [h_scaled_lambda_eq_2] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_pos_n]
    have h_reduction_bound : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [card_def_2, Nat.cast_pow]
    rw [h_reduction_bound]
    exact h_obtain_mid
  ·
    refine step_zero_le_scaled _ _ (reduce_polynomial_identity_to_S S fun b _ => ?_)
    have h := hS' b
    have complex_sign_to_zmod2 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.tag_of 0 (Pi.single b 1) 0) := by
      change A.act_on_subgroup (a.mv 0) _ = _
      rw [a.action_fixes_zero]
      exact A.base_tag_true.one Unit _
    rw [complex_sign_to_zmod2] at h
    have hl : (0 : ℝ) ≤ (V.tag_of 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.shift_join 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

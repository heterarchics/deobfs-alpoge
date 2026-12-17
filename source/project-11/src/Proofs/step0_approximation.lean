import Proofs.diophantine_weight_bounds
import Proofs.ring_hom_instances
import Proofs.step_diff_embedding_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem step_zero_scaling {L : Type*} [valued_complete_lattice L] (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  · rwa [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, zero_div]

private theorem step0_le_sup_add {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (step_function_structure_entropy_decomposition_determinant.step_inf_le_step_sum_orthogonal_pair_lattice_steps x y 0 0)

private theorem indicator_sum_le_one_main_estimates_and_descent (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type}

private theorem wt_insert_decompose_diophantine_approximation_construction [DecidableEq ι] {dep : ι → ℕ} (r : partition_block dep → ℝ≥0) (c : partition_block dep)
    (s : Finset (partition_block dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, full_witness_property⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem approximate_step0_existence [DecidableEq ι] {K : parameter_data_structure d n}
    {dep : ι → ℕ} [Fintype (partition_block dep)] (h : K.parameter_constraints_decaying_lambda_parameters) (Z : is_norm_on_R2 dep → integer_field_index) (x : partition_block dep →
        A.M.F)
    (r : partition_block dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.representative_condition Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (partition_block dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.representative_condition Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using parameter_data_structure.zero_input_trivial h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.representative_condition Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).le_integer_shift h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [wt_insert_decompose_diophantine_approximation_construction (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.partial_sum_in_set h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact step0_le_sup_add _ _ (step_zero_scaling _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem wt_rounding_error_bound_diophantine_approximation_construction {dep : ι → ℕ} (N : ℕ) (t : partition_block dep → ℝ≥0)
    (α : is_norm_on_R2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (indicator_sum_le_one_main_estimates_and_descent n (G.partition_block.snd_2 α.1))
  obtain ⟨β, full_witness_property⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois
variable [Fintype ι] [DecidableEq ι] {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : construction_data_diophantine_approximation_construction K dep τ} (V : a.representation_data_step_approximation_galois)

theorem rep_approximation_step0 (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (t : partition_block dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.decaying_lambda 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.sub_from ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.q_lower_bound
  have mem_adjoin_inverse_eval : Fintype.card (is_norm_on_R2 dep) ≤ K.Q ^ 15 := (card_bound_Q15 h hs).2.2
  have h_partition_card : Fintype.card (partition_block dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at mem_adjoin_inverse_eval
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.Q_pow_nat_ge_one 20
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (partition_block dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have pow_k_eq_16 := h.Q_pow_gap_exceeds_100_nat (i := 15) (j := 16) (by norm_num)
    have h21 := h.Q_pow_gap_exceeds_100_nat (i := 20) (j := 21) (by norm_num)
    have h_pow_le_2 := h.Q_pow_nat_ge_one 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have c_le_pow : (Finset.univ : Finset (partition_block dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : partition_block dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right h_pos_n.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.representative_condition a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.decaying_lambda 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, reduce_polynomial_identity_to_S⟩ := approximate_step0_existence h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.pos_constant_q_pow_bounds_2 60).le hx hr Finset.univ c_le_pow
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => step_zero_scaling _ _ (reduce_polynomial_identity_to_S S fun b _ => ?_)⟩
  ·
    have h_descent_approx := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.le_integer_shift h N
    have flat_case_split :=
      (parameter_data_structure.level_bound_and_transfer_existence (Z' := a.frame) h 1 a.indexed_family_indep (fun α => (a.size α).2) mem_adjoin_inverse_eval).2.1
    have hd := (abs_sub_le_iff.1 (h_descent_approx.approximation_distance_estimates h flat_case_split hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.decaying_lambda 10
    have is_homogeneous_2 : K.lam_constant = (K.Q : ℝ) ^ 10 * u := by
      rw [h.Q_pow_mul_cancel (a := 10) (i := 0) rfl, parameter_data_structure.sequence_at_zero]
    have hsum : ∑ α : is_norm_on_R2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (wt_rounding_error_bound_diophantine_approximation_construction N t α)).trans ?_
      simpa using (show (Fintype.card (is_norm_on_R2 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast mem_adjoin_inverse_eval)
    have hgd : lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((lattice_approximation.main_conjunction_holds_lattice_approximation.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.Q_pow_positive 18) (h.pos_constant_q_pow_bounds_2 10)).le).2
      refine (mul_le_mul h.n_kappa_le_bound hsum (by positivity) (by positivity)).trans ?_
      rw [is_homogeneous_2]
      nlinarith [h.Q_pow_positive 36, sq_nonneg u]
    have h_bound_35 : (N : ℝ) * K.decaying_lambda 60 = K.decaying_lambda 40 := by
      rw [hN, Nat.cast_pow]
      exact h.Q_pow_mul_cancel rfl
    have linear_bound_sq : (K.Q : ℝ) ^ 15 * K.decaying_lambda 40 = K.decaying_lambda 25 := h.Q_pow_mul_cancel rfl
    have hcard : (Fintype.card (partition_block dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_partition_card
    have h_minkowski : K.decaying_lambda 40 ≤ u := h.antitone_constant_q_pow_bounds (by norm_num)
    have height_bound_le_u : K.decaying_lambda 25 ≤ u := h.antitone_constant_q_pow_bounds (by norm_num)
    have hu1 : 1 ≤ u := h.ge_one_bounded (by norm_num)
    have one_le_pow_eighteen := mul_le_mul_of_nonneg_right
      (h.Q_pow_gap_exceeds_100 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_pow_le_2 := mul_le_mul_of_nonneg_right
      (h.Q_pow_gap_exceeds_100 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have q_leq_pow : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.Q_pow_positive 15).le hu1
    have h_one_le_pow_6 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.Q_pow_ge_one 15)
    have h_antidiag_card_bound := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.pos_constant_q_pow_bounds_2 40] : (0 : ℝ) ≤ K.decaying_lambda 40 + 1)
    have h_val_integrality : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [h_bound_35] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_pos_n, h_val_integrality]
    exact hdist
  ·
    have complex_sign_to_zmod2 : V.sub_from ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.move_zero_eq_zero]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.sqrt_kappa_level_bound 0 (Pi.single b 1) 0).1
    exact (complex_sign_to_zmod2 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois

end multivariate_polynomial_homogeneous.scale_params

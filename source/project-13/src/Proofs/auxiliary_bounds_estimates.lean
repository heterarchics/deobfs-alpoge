import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem U_ge_two (h : L.large_parameters_hypotheses) : (2 : ℝ) ≤ L.U := by
  have lam_ge_hundred : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  linarith

private theorem U_pow_ge_two (h : L.large_parameters_hypotheses) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (U_ge_two h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (U_ge_two h)) hk.ne')

private theorem q_pow_ge_one (h : L.large_parameters_hypotheses) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (U_ge_two h))

private theorem lam_at_least_1 (h : L.large_parameters_hypotheses) : (1 : ℝ) ≤ L.S.lam := (q_pow_ge_one h 30).trans h.lam.1

private theorem J_nonneg_main_estimates_and_descent_3 (h : L.large_parameters_hypotheses) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem lift_h_nonneg (h : L.large_parameters_hypotheses) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (J_nonneg_main_estimates_and_descent_3 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem top_nonneg_main_estimates_and_descent_3 (h : L.large_parameters_hypotheses) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (J_nonneg_main_estimates_and_descent_3 h)

private theorem nat_mul_h_le_top (h : L.large_parameters_hypotheses) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (J_nonneg_main_estimates_and_descent_3 h)) (q_pow_ge_one h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (lift_h_nonneg h) (Nat.cast_nonneg _)
    _ = L.top := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]; ring

private theorem energy_bound_implies_S_property (h : L.large_parameters_hypotheses) {y : A.M.F} {E : ℝ} (hy : A.equivariant_module L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.main_arithmetic_geometry_results y := by
  obtain ⟨fin, approximation_step_frobenius_approximation_convergence, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.quadratic_fourier_condition :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.U_at_least_100.1]) 15)).trans h.low.1
  have h_sum_le_height : 2 * L.top ≤ L.S.hensel_lift_main :=
    (mul_le_mul_of_nonneg_right (U_pow_ge_two h (by norm_num : 0 < 16)) (top_nonneg_main_estimates_and_descent_3 h)).trans
      h.low.2.1
  exact ⟨fin, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono approximation_step_frobenius_approximation_convergence hρ, hD.trans (hE.trans h_sum_le_height)⟩

private theorem scaled_c0_lambda_sq_le_h (h : L.large_parameters_hypotheses) : L.S.entropy_bound_m ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (lift_h_nonneg h)
  have hR : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
  have h_cubic : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [U_ge_two h]) 3
  have hsq : (L.S.quadratic_fourier_condition : ℝ) ^ 2 ≤ (L.S.quadratic_fourier_condition : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have iterate_product_le : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := U_pow_ge_two h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this h_cubic.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 := by positivity
  have left_kernel_of_one_minus_eps : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (J_nonneg_main_estimates_and_descent_3 h) (one_le_pow₀ (lam_at_least_1 h))
  rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ h_cubic, algebraic_cocycle_data.entropy_bound_m]
  calc 2 * L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) := mul_le_mul_of_nonneg_right iterate_product_le hc₀
    _ ≤ L.J := h.error_term_def
    _ ≤ _ := left_kernel_of_one_minus_eps

private theorem measurable_matrix_transpose_le_eps_half (h : L.large_parameters_hypotheses) : L.S.sqrt_eight_lambda_eta ≤ L.ε / 2 := by
  have l_pos_pow5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [U_ge_two h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, le_div_iff₀ l_pos_pow5]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (U_pow_ge_two h (by norm_num)) l_pos_pow5.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem S_le_mu1 (h : L.large_parameters_hypotheses) (h0 : 0 ≤ L.S.sieve_constant) : L.S.sieve_constant ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (q_pow_ge_one h 15)).trans h.sieve_constant.1

private theorem exp_bound_by_pi (h : L.large_parameters_hypotheses) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.linear_poly_t - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (U_pow_ge_two h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.normalized_squared_norm.2.2.1

private theorem neg_x_exp_bound_by_pi (h : L.large_parameters_hypotheses) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (exp_bound_by_pi h hk)
  have : 0 ≤ (n : ℝ) * L.S.linear_poly_t := mul_nonneg (Nat.cast_nonneg _) h.normalized_squared_norm.2.2.2.1
  linarith

theorem implication_chain_main_result_main_estimates_and_descent_2 : implication_chain_to_sieve_bilinear_intersection_axioms_7 := by
  intro embedding_bounds_implies_sieve_2 transfer carry_property implication_chain_four finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z morphism_evaluation_at_points
  have K := embedding_bounds_implies_sieve_2 L.S
  have h_trans_basis_2 : realizes_L (Z ∘ Sum.inl) z 0 := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z _ 0 morphism_evaluation_at_points .inl
  have h_transcendence_basis_2 : realizes_L (Z ∘ Sum.inr) z' 0 := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z _ 0 morphism_evaluation_at_points .inr
  obtain ⟨y₁, obj₁, h_lift_proof⟩ := lift _ h_trans_basis_2
  obtain ⟨y₂, obj₂, h_lift_3⟩ := lift' _ h_transcendence_basis_2
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.complexity_card_filter
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.complexity_card_filter
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.complexity_card_filter
  have ht := ok.ht
  have h_sup_le : L.S.main_arithmetic_geometry_results y₁ := energy_bound_implies_S_property hL obj₁ (by linarith [nat_mul_h_le_top hL hc₁])
  have h_right_2 : L.S.main_arithmetic_geometry_results y₂ := energy_bound_implies_S_property hL obj₂ (by linarith [nat_mul_h_le_top hL hc₂])
  obtain ⟨h_pred_trace, transfer_result_3, transfer_result_2⟩ := transfer L.S y₁ y₂ h_sup_le h_right_2
  have rep : L.S.multiplicative_homomorphism_structure Z (sum_elim_weight w w') (sum_type_weight a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.sqrt_eight_lambda_eta) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.sieve_constant) := by
    refine K.mono (K.and (K.and h_lift_proof h_lift_3) transfer_result_2) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := implication_chain_four L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => morphism_evaluation_at_points.1 _) (fun α => morphism_evaluation_at_points.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, of_target⟩ := r
    refine ⟨fr, fun E hE => of_target E ?_⟩
    obtain ⟨u, perm_cond_apply⟩ := hE
    exact ⟨u, perm_cond_apply.trans (by linarith [hL.normalized_squared_norm.1])⟩
  have flat_case_split : L.S.good_tuple_structure_truncated_gauge_approximation Z L.π := by
    intro P hP
    obtain ⟨E, u, perm_cond_apply⟩ := (carry_property Z _ L.x morphism_evaluation_at_points).1 L.S ok.lam_ge_100 P hP
    exact ⟨E, u, perm_cond_apply.trans (exp_bound_by_pi hL ok.card)⟩
  obtain ⟨g, hg⟩ := (carry_property Z _ L.x morphism_evaluation_at_points).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : canonical_choice (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [canonical_choice]
  rw [e] at hg
  have off : twisted_all_steps_in_complement (transformed_process g (canonical_choice id Z)) Z L.π := le_trans hg (neg_x_exp_bound_by_pi hL ok.card)
  have h_obtain_mid : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [scaled_c0_lambda_sq_le_h hL]
  obtain ⟨vanishing_eventually, -, -⟩ := obj₁
  obtain ⟨h_nonzero_vanishing, -, -⟩ := obj₂
  obtain ⟨y, h_witness_35, h_finish_result⟩ := finish L hL Z Z id (sum_elim_weight w w') (sum_elim_weight w w')
    (sum_type_weight a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.sqrt_eight_lambda_eta) (c * L.μ₁ + c' * L.μ₁ + L.S.sieve_constant)
    one_pos (vanishing_eventually.box h_nonzero_vanishing) h_obtain_mid (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) flat_case_split morphism_evaluation_at_points.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, h_witness_35, K.mono h_finish_result (by push_cast; linarith [S_le_mu1 hL transfer_result_3]) fun P _ hq => ?_⟩
  obtain ⟨fr, of_target⟩ := hq
  exact ⟨fr, fun E hE => (of_target E hE).trans (by push_cast; linarith [measurable_matrix_transpose_le_eps_half hL])⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process entropy_decomposition_matrix_word_quotient_entropy_2)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace scaled_valuation_sum_type

variable {𝒜 : Type}

def scaled_valuation_on_sum_type (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem scaled_valuation_is_valuation (u : ℕ) : surjective_pair_condition (scaled_valuation_on_sum_type (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [scaled_valuation_on_sum_type, Pi.add_apply]
    ring
  · funext α
    simp [scaled_valuation_on_sum_type]

theorem scaled_valuation_multiset_identity [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    compatible_weight_pair (scaled_valuation_on_sum_type u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨scaled_valuation_is_valuation u, fun _ v => ?_⟩
  simp only [submodule_x, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, scaled_valuation_on_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem weighted_inequality_base_case {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : entropy_decomposition_matrix_word_quotient_entropy_2 V w I) : realizes_L V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

end scaled_valuation_sum_type

open scaled_valuation_sum_type in
theorem main_implication_chain_result_main_estimates_and_descent_3 : implication_chain_to_sieve_bilinear_intersection_axioms_11 := by
  intro embedding_bounds_implies_sieve_2 approx_implies_alias carry_property doubling_alias finish A n L hL 𝒜 _ _ z z₁ w a u D c h_theta_param hu hz hlift
    Z morphism_evaluation_at_points
  obtain ⟨-, -, -, -, -, -, -, opaque_property_e_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    encoding_monotone_in_cost_proof, -, -, -, composition_of_relations_via_group_element_holds⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_theta_param.card
  have exp_nilpotent_intertiner : Real.exp (-L.x) ≤ Real.exp (n * L.S.linear_poly_t - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.normalized_squared_norm.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_norm_sq_bound := hL.normalized_squared_norm.2.2.1
  have card_ge_two : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.linear_poly_t - L.x)).le
  have h_j_bound_2 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) :=
          mul_le_mul h1 exp_nilpotent_intertiner (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_norm_sq_bound
  have h_exp_bound_9 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
    refine le_trans ?_ h_norm_sq_bound
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have left_kernel_of_one_minus_eps : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h; positivity
  have hε : 0 ≤ L.ε := by unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.sieve_constant.2.2.1
  obtain ⟨V, I, -, hV⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) z₂
  have hVc : realizes_L V z₂ 0 := weighted_inequality_base_case hV
  obtain ⟨y, hy, h_representable⟩ := hlift V hVc
  have height_product_bound_height_invariance_and_dependence := doubling_alias V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : canonical_choice (fun v α => v (.inl α) + u * v (.inr α)) V = canonical_choice (scaled_valuation_on_sum_type u) V := rfl
  rw [happ] at height_product_bound_height_invariance_and_dependence
  obtain ⟨g, hg⟩ := composition_of_relations_via_group_element_holds _ Z z _ 0 height_product_bound_height_invariance_and_dependence morphism_evaluation_at_points
  have hoff : twisted_all_steps_in_complement (transformed_process g (canonical_choice (scaled_valuation_on_sum_type u) V)) Z L.π := by
    unfold twisted_all_steps_in_complement at hg ⊢
    linarith
  have weighted_monomial_function : L.S.good_tuple_structure_truncated_gauge_approximation V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (carry_property V z₂ L.x hVc).1 L.S h_theta_param.lam_ge_100 P hP
    exact ⟨E, encoding_monotone_in_cost_proof _ V E _ _ hE h_exp_bound_9⟩
  have hrep : L.S.multiplicative_homomorphism_structure V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (embedding_bounds_implies_sieve_2 L.S).mono h_representable le_rfl fun P hP hq => ?_
    exact (approx_implies_alias L.S P V _ a y _ _ hP hq).of_target y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.normalized_squared_norm.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_witness_13⟩ :=
    finish L hL V Z (scaled_valuation_on_sum_type u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep weighted_monomial_function (fun α => hVc.1 α) hoff (scaled_valuation_multiset_identity u w)
    (by have := h_theta_param.card; rw [Fintype.card_sum] at this; omega) h_theta_param.sum
  refine ⟨y', hy', (embedding_bounds_implies_sieve_2 L.S).mono h_witness_13 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (approx_implies_alias L.S P Z _ a y' _ _ hP hq).of_target y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open NumberField Module bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem discr_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_sq_bounded_by_degree_dependent_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ complexity_bound_constant F := by
  have := discr_nonneg (F := F)
  unfold complexity_bound_constant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem degree_dependent_constant_nonneg : 0 ≤ complexity_bound_constant F :=
  le_trans (by positivity) (log_sq_bounded_by_degree_dependent_constant (F := F))

private theorem clog_two_le_four_d (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_injection_option_fin_to_finset {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem height_one_eq_zero_main_estimates_and_descent : log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [log_house, h]

private theorem height_zero_eq_zero_main_estimates_and_descent : log_house (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [log_house, h]

private theorem house_bound_by_exponential (x : 𝓞 F) : house (x : F) ≤ Real.exp (log_house x) := by
  rw [log_house, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem basis_element_height_bound_main_estimates_and_descent {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : good_basis F ω)
    (j : Fin (finrank ℚ F)) : log_house (ω j) ≤ complexity_bound_constant F := by
  have hS : 1 ≤ house_bound_algebraic_number_theory_minkowski F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp discr_nonneg
  calc log_house (ω j) ≤ Real.log (house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.house_bounded_by_infinite_places_place_valuation_product_bounds j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, house_bound_algebraic_number_theory_minkowski, Real.log_exp]
    _ ≤ complexity_bound_constant F := by
        unfold complexity_bound_constant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem hypothesis_pair_simple_instance : hypothesis_pair_simple := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have moller_character_formula : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_injection_option_fin_to_finset (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clog_two_le_four_d _ moller_character_formula, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact height_one_eq_zero_main_estimates_and_descent.trans_le degree_dependent_constant_nonneg
      | some j => exact basis_element_height_bound_main_estimates_and_descent hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, height_zero_eq_zero_main_estimates_and_descent]
      exact degree_dependent_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (complexity_bound_constant F + log_house x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : house_bound_algebraic_number_theory_minkowski F ≤ Real.exp (complexity_bound_constant F) :=
            Real.exp_le_exp.2 log_sq_bounded_by_degree_dependent_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ house_bound_algebraic_number_theory_minkowski F * house (x : F) := hω.repr_coeff_bound x j
            _ ≤ Real.exp (complexity_bound_constant F) * Real.exp (log_house x) :=
              mul_le_mul hS (house_bound_by_exponential x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (complexity_bound_constant F + log_house x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

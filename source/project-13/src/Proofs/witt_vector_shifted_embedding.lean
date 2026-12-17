import Proofs.witt_vector_index_type
import Proofs.graded_witt_vector_filtration
import Proofs.bivariate_poly_swap_degree
import Proofs.witt_vector_frobenius_weight
import Proofs.witt_vector_supported_subring
import Proofs.filtered_module_filtration

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework (submodule_span_product bound_q_s_l_m bound_r_s_l_m bound_s_l_m bound_s_l_m_alt bound_q_m global_bound_constant recursive_sequence_definition)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (bound_div_16)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_set_filtration_properties (poly_weight_monotone product_submodule_monotone_filtered_submodule_main_theorem weighted_set_monotone constant_poly_membership
  null_space_step constants_pos_and_bounds)

private theorem base_case_identity_witt_vector_decomposition (q r s l m κ : ℕ) (τ : move_type r → ℝ) :
    recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r) 0 =
      (bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta := by
  simp only [recursive_sequence_definition, bounded_height_framework.height_bound_framework.height_bound_max_expression, height_bound_max_expression, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem p_adic_submodule_membership_witt_vector_decomposition_2 : p_adic_submodule_membership_witt_vector_decomposition_3 := by
  intro poly_eval_hypothesis h_extra_13 h_poly_eval_2 h_intro_var_14 h_identity_fixes_period q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ scaled_eval_bound τ hτ
  obtain ⟨-, hS2, -⟩ := constants_pos_and_bounds (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, tree_lift_data, A, h1, h2⟩ := h_identity_fixes_period poly_eval_hypothesis h_extra_13 h_poly_eval_2 h_intro_var_14 q s l m κ r k hq hr hl hk p
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ scaled_eval_bound
  have hc : 16 * bound_div_16 q r s l m κ ≤ global_bound_constant 1 q r s l m κ := by unfold bound_div_16; omega
  have h_pair_elim : (4 * bound_div_16 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * bound_div_16 q r s l m κ ≤ k by omega)
  have hN : (2 * bound_div_16 q r s l m κ : ℝ) + bound_r_s_l_m r s l m + κ ≤
      ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * bound_div_16 q r s l m κ + bound_r_s_l_m r s l m + κ ≤
        global_bound_constant 1 q r s l m κ / 2 by omega)
  have h_bound_18 : ∀ j, tree_lift_data j ∈ submodule_family_construction p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_mid, hlead⟩ := h2 j
    refine null_space_step (j := 0) (γ := recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))
      (poly_weight_monotone hd (by linarith)) ?_ fun _ => product_submodule_monotone_filtered_submodule_main_theorem le_sup_left (weighted_set_monotone h_pair_elim) hlead
    rw [base_case_identity_witt_vector_decomposition]
    exact h_mid τ hτ
  have hy : map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) =
      variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data j * A j)]
  refine add_mem (product_submodule_monotone_filtered_submodule_main_theorem le_sup_right (weighted_set_monotone (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data j * A j =
    tree_lift_data j * (variable_to_witt p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m move_type.beta ^ bound_r_s_l_m r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_bound_18 j))
    (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_poly_membership m move_type.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

namespace shifted_embedding_fixpoints

theorem rename_commutes_with_aeval_shifted_embedding_fixpoints {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem shifted_embedding_fixes_index_zero (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.index_zero_index_type_constructors_3 = move_type.index_zero_index_type_constructors_3 := rfl

theorem shifted_embedding_fixes_index_one (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.index_one_index_type_constructors_3 = move_type.index_one_index_type_constructors_3 := rfl

theorem shifted_embedding_fixes_var_seven (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.eta_index = move_type.eta_index := rfl

theorem shifted_embedding_fixes_var_eight (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.theta_index = move_type.theta_index := rfl

end shifted_embedding_fixpoints

open shifted_embedding_fixpoints in
theorem polynomial_identity_with_remainder_witt_vector_decomposition_2 : shifted_embedding_fixpoints := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    bounded_height_framework.height_bound_framework.polynomial_data_structure.holds_weighted_homogeneous_ideal_bound_2 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₁, rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₂,
    rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : height_bound_framework.move_type r × Fin 1 => sum_elim_shifted_fin_embedding r y.1)) hQ
  simp only [bounded_height_framework.height_bound_framework.polynomial_data_structure.eval_two_variable_substitution, bounded_height_framework.height_bound_framework.polynomial_data_structure.quadratic_relation_polynomial_weighted_homogeneous_ideal_bound, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, rename_commutes_with_aeval_shifted_embedding_fixpoints, shifted_embedding_fixes_index_zero, shifted_embedding_fixes_index_one, shifted_embedding_fixes_var_seven,
    shifted_embedding_fixes_var_eight] at hR
  have boolean_component_weight : (fun i => rename (fun y : height_bound_framework.move_type r × Fin 1 => sum_elim_shifted_fin_embedding r y.1)
      (![X (height_bound_framework.move_type.index_zero_index_type_constructors_3, 0), X (height_bound_framework.move_type.index_one_index_type_constructors_3, 0)] i)) =
      ![(X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) K), X move_type.index_one_index_type_constructors_3] := by
    funext i
    fin_cases i <;> simp [shifted_embedding_fixes_index_zero, shifted_embedding_fixes_index_one]
  rw [boolean_component_weight] at hR
  exact hR

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework (bound_q_s_l_m global_bound_constant power_sum_coefficient_sequence bound_with_kappa bound_q_m)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (twisted_gl_map)

namespace degree_bound_frobenius_twist

theorem total_degree_norm_bound {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (move_type r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : map_stab p (ring_dim r m) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem frobenius_twist_submodule_membership {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (computable_with_exp_bound K (ring_dim r m))}
    {x f : MvPolynomial (move_type r) K} {n : ℕ} (hx : map_stab p (ring_dim r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    map_stab p (ring_dim r m) K (x * f) ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (total_degree_norm_bound f hf)

theorem product_total_degree_bound_degree_bound_frobenius_twist {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem constants_pos_and_bounds (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    recursive_sequence_base_and_step q s l m κ 1 = 8 * bound_with_kappa q s l m κ ∧ 24 * bound_with_kappa q s l m κ ≤
        global_bound_constant 1 q r s l m κ / 2 := by
  refine ⟨by simp [recursive_sequence_base_and_step, power_sum_coefficient_sequence], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold global_bound_constant
  simp only [power_sum_coefficient_sequence]
  set T := bound_q_m q m + height_bound_framework.bound_m_times_base s l m + bound_q_s_l_m q s l m
  set S := bound_with_kappa q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end degree_bound_frobenius_twist

open degree_bound_frobenius_twist in
theorem monomial_span_membership_witt_vector_decomposition_2 : degree_bound_frobenius_twist := by
  intro polynomial_evaluation_main_result l_pos q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := constants_pos_and_bounds q s l m κ r hq hr
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set coefficient_with_base := bound_q_s_l_m q s l m with h_in_annihilator
  set B := bound_with_kappa q s l m κ with hB
  set G := recursive_sequence_base_and_step q s l m κ 1
  set N := global_bound_constant 1 q r s l m κ / 2
  set c := twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m M
  have hc : c ≠ 0 := (hM.map (twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := l_pos algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r h δ G c h0 hh hc
  set a := (X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
  set u := (C c⁻¹ ^ G : MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (coefficient_with_base + δ) = a ^ coefficient_with_base * aeval ![a, X move_type.index_one_index_type_constructors_3] h * (u * Q₁) + a ^ G *
      (u * a ^ coefficient_with_base * Q₂) +
      (X move_type.eta_index * a + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c) * (u * a ^ coefficient_with_base * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ coefficient_with_base) * hE - (a ^ δ * a ^ coefficient_with_base) * hu1
  have hB1 : coefficient_with_base + κ + 1 ≤ B := by rw [h_in_annihilator, hB, bound_with_kappa]
  have from_membership : 1 ≤ k := by omega
  have h_bezout : map_stab p (ring_dim r m) algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (X move_type.eta_index * a + X move_type.theta_index * X
      move_type.index_one_index_type_constructors_3 - C c) ∈
      submodule_from_evaluated_polynomials p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r m k (construct_polynomials_from_witt_data p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r (bound_q_m q m) g₀ θ s₀ n₀ M) := by
    have e : (X move_type.eta_index * a + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c :
        MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) =
        map (twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m) (construct_polynomials_from_witt_data p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r (bound_q_m q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, construct_polynomials_from_witt_data, constraint_system_algebraic_number_theory_minkowski]
    rw [e]
    exact polynomial_evaluation_main_result p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r m k _ 4 from_membership
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ coefficient_with_base).totalDegree ≤ coefficient_with_base := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (frobenius_twist_submodule_membership ?_ ?_) (frobenius_twist_submodule_membership ?_ ?_)) (frobenius_twist_submodule_membership ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := product_total_degree_bound_degree_bound_frobenius_twist hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := product_total_degree_bound_degree_bound_frobenius_twist (product_total_degree_bound_degree_bound_frobenius_twist hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_bezout)
  · have := product_total_degree_bound_degree_bound_frobenius_twist (product_total_degree_bound_degree_bound_frobenius_twist hu0 haK) h3
    omega

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework (bound_q_s_l_m global_bound_constant recursive_sequence_definition)

namespace monomial_weight_bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev embed_with_zero (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem polynomial_X_pow_monomial (y : move_type r) (N : ℕ) :
    map_stab p (ring_dim r m) K (X y ^ N) = monomial (Finsupp.single (embed_with_zero r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [map_stab, teichm_ller_lift, ring_dim, embed_with_zero, ← pow_mul]

private theorem witt_vector_single_valuation (y : move_type r) (N : ℕ) (ω : move_type r → ℝ) :
    degree_2 p ω (Finsupp.single (embed_with_zero r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
  simp only [monomial_weight, ring_dim]
  push_cast
  field_simp
  ring

private theorem X_pow_in_weight_ball (y : move_type r) (N : ℕ) {ω : move_type r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    map_stab p (ring_dim r m) K (X y ^ N) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ := by
  rw [polynomial_X_pow_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_vector_single_valuation]
  exact h

private theorem sum_le_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    bound_q_s_l_m q s l m + κ ≤ global_bound_constant 1 q r s l m κ := by
  unfold global_bound_constant
  have h_r_le_r_pow4 : 0 < r ^ 4 := by positivity
  have hst : bound_q_s_l_m q s l m + κ ≤ bounded_height_framework.height_bound_framework.power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    simp only [bounded_height_framework.height_bound_framework.power_sum_coefficient_sequence, bounded_height_framework.height_bound_framework.bound_with_kappa]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_r_le_r_pow4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end monomial_weight_bounds

open monomial_weight_bounds in
theorem weight_membership_over_field_result : monomial_weight_bounds := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : bound_q_s_l_m q s l m + δ ≤ bound_q_s_l_m q s l m + κ := by omega
  have hS := sum_le_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨X_pow_in_weight_ball _ _ ?_, X_pow_in_weight_ball _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ move_type.index_zero_index_type_constructors_3 ≤ bounded_height_framework.height_bound_framework.height_bound_max_expression q r (τ ∘ sum_elim_shifted_fin_embedding r) := le_max_left _ _
    have h0 : 0 ≤ τ move_type.index_zero_index_type_constructors_3 := hτ _
    have hN' : ((bound_q_s_l_m q s l m + δ : ℕ) : ℝ) ≤ (bound_q_s_l_m q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [recursive_sequence_definition, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

theorem existence_of_eliminating_polynomial_witt_vector_decomposition : existence_of_eliminating_polynomial_witt_vector_height_bounds_3 :=
  final_main_theorem_witt_vector_decomposition bounded_height_framework.height_bound_framework.polynomial_data_structure.holds_weighted_homogeneous_ideal_bound_3 main_approximation_result_witt_vector_decomposition span_membership_statement_holds witt_vector_ideal_membership_witt_vector_decomposition_3 is_witt_vector_decomposition p_adic_submodule_membership_witt_vector_decomposition_2
      polynomial_identity_with_remainder_witt_vector_decomposition_2
    monomial_span_membership_witt_vector_decomposition_2 weight_membership_over_field_result

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

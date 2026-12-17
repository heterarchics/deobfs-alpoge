import Proofs.support_weight_truncation
import Proofs.null_monotone_approximation
import Proofs.submodule_weight_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem convex_combination_membership_witt_vector_weight_filtration {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : computable_with_exp_bound K dep} (h₁ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₁ a) (h₂ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₂ b) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x * a + y * b) := mem_closed_sublevel_iff.2 fun m hm => by
  have e : ∀ m : grid_index_type dep, dual_vector_sum_formula p (fun l => x * ω₁ l + y * ω₂ l) m = x * dual_vector_sum_formula p ω₁ m + y * dual_vector_sum_formula p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [dual_vector_sum_formula]
    | add a b ha hb => rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
    | single v c => simp only [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (weighted_sum_monotone_in_weights h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₂ m hm) hy

private theorem one_in_norm_set {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x := by
  refine monotone_submodule_weight_bounds hx ?_
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem sum_bound_by_max_function {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    degree_bound_with_growth n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by
  have h1 : ⌈(count_bound_formula n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [count_bound_formula]
    push_cast
    ring)
  have power_2 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := power_2 4 (by norm_num)
  have h3 := power_2 3 (by norm_num)
  have h4 := power_2 1 (by norm_num)
  have e : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * ((n + 1) * k ^ 5) := by rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula]; ring
  have eval_rename_sum_inr_eq_aeval_map : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [degree_bound_with_growth, e, eval_rename_sum_inr_eq_aeval_map]
  omega

theorem main_implication_chain_two_result_witt_vector_weight_filtration : truncation_ghost_implication_chain_two := by
  intro hH hΦ hR hP h1 hB hN ι κ φ _ _ _ n s k hn _ _ matrix_divisibility_implies_subspace_preservation four_element_fin_vector _ diophantine_condition J z ρ u g τ γ left_kernel_of_one_minus_eps hyp p _
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_matrix_div_result, cardinality_val, param_b_k⟩ := hN ι κ φ n s k matrix_divisibility_implies_subspace_preservation hn four_element_fin_vector diophantine_condition J z ρ u g τ γ left_kernel_of_one_minus_eps hyp
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_matrix_div_result l).1, (hyp.1 l).2⟩
  have law := hH ι φ n s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have phi := hΦ ι φ n s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have rel := hR ι κ φ n s k hn four_element_fin_vector τ ρ u p hτ fun i => (hyp.2.1 i).1.1
  have index_to_variable := hP ι κ φ n s k hn four_element_fin_vector τ ρ u g p hτ
  have one := h1 ι κ φ n s k hn τ ρ u p
  have finsupp_sum_single := fun i => (hB ι κ φ n s k hn hk τ ρ u p i).2
  have h_extend_finite : 4 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ) + 2 * k ≤ scaled_k_pow8 k := by exact_mod_cast param_b_k
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have schwarz_lemma_monotonicity : (0 : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := Nat.cast_nonneg _
  generalize witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ = Φ at phi rel index_to_variable ⊢
  have mul : ∀ {a b : ℕ} {F G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration n k τ) a →
      G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration n k τ) b → specialized_shifted_monomial_map p _ n k hn τ (a + b) (F * G) = specialized_shifted_monomial_map p _ n k hn τ a F * specialized_shifted_monomial_map p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [specialized_shifted_monomial_map, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 d →
      specialized_shifted_monomial_map p _ n k hn τ a F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (convex_combination_membership_witt_vector_weight_filtration (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_matrix_div_result l).2.2) hA hA)
    refine ⟨monotone_submodule_weight_bounds ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P h_find_spec
  obtain ⟨-, -, d1, d2, d3⟩ := cardinality_val i hi
  have n_k_plus_deriv_le_degree_bound : (n : ℝ) * k + degree_bound_with_growth n k γ i ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by exact_mod_cast d2
  have wt : Φ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_with_growth n k γ i) := by
    refine monotone_submodule_weight_bounds ?_ ((phi P).2.2.1 _ _ h_find_spec.1.1 (convex_combination_membership_witt_vector_weight_filtration (Nat.cast_nonneg (count_bound_formula n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_matrix_div_result l).2.1) h_find_spec.1.2 h_find_spec.1.1)).1
    linarith
  have coefficientwise_derivation_on_polynomial := monotone_submodule_weight_bounds n_k_plus_deriv_le_degree_bound (dg (degree_bound_with_growth n k γ i) (cof P h_find_spec.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ_decomposition_submodule_weight_bounds]
  refine Submodule.mem_sup_right ⟨⟨monotone_submodule_weight_bounds (by linarith) coefficientwise_derivation_on_polynomial, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : specialized_shifted_monomial_map p _ n k hn τ (degree_bound_with_growth n k γ i) (Φ P) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_with_growth n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * degree_bound_with_growth n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ node_scale_map n k := by unfold node_scale_map decay_rate_formula; positivity
    refine monotone_submodule_weight_bounds (by linarith) (convex_combination_membership_witt_vector_weight_filtration (y := ∑ l, |weight_vector_witt_vector_weight_filtration (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |weight_vector_witt_vector_weight_filtration (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [weight_vector_witt_vector_weight_filtration, real_weight_function_witt_vector_weight_filtration, right_component_weight]; ring)
    · exact le_of_eq (by simp only [weight_vector_witt_vector_weight_filtration, real_weight_function_witt_vector_weight_filtration, right_component_weight]; ring)
    · simpa only [real_weight_function_witt_vector_weight_filtration, right_component_weight, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {witt_power_of_variable (s := s) p n g i f} ⊔
    evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u) ⊔ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k)
      (combined_aeval_witt (s := s) p n k τ ρ u) (weight_vector_witt_vector_weight_filtration (s := s) n k τ u) (shifted_ratio k γ) (witt_power_of_variable (s := s) p n g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {witt_power_of_variable (s := s) p n g i f} ⊔
    evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u) ≤ S := hS ▸ le_sup_left
  have s2 : null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u) (weight_vector_witt_vector_weight_filtration (s := s) n k τ u) (shifted_ratio k γ)
    (witt_power_of_variable (s := s) p n g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ specialized_shifted_monomial_map p _ n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (Φ X) ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ)) :=
    ⟨(S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))).comap (({
      toFun := specialized_shifted_monomial_map p _ n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, epsilon_choice_satisfies_compatible, -⟩ := (hyp.2.2 i hi).1 f
  have project_from_sum : ∀ j ≤ i, null p _ n k (aeval_witt_hom p n ρ) τ γ (witt_power_of_mapped_poly p n u g) j * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_sup_bound_2 =>
      rw [null_succ_decomposition_submodule_weight_bounds, Submodule.sup_mul]
      refine sup_le (h_sup_bound_2 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (morphism_evaluation_at_points _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have lemma_nat_inequality := sum_bound_by_max_function (n := n) hk (cardinality_val j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, degree_bound_coefficient_witt_vector_weight_filtration n k = degree_bound_with_growth n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * degree_bound_coefficient_witt_vector_weight_filtration n k := by exact_mod_cast (show n * k + b ≤ 2 * degree_bound_coefficient_witt_vector_weight_filtration n k by omega)
      have e := mul w (monotone_submodule_weight_bounds (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (null_monotone_in_index_witt_vector_weight_filtration p _ n _ _ _ _ _ hj hw)) (monotone_submodule_weight_bounds hb' (dg b (cof A hA).2))
  have sigma_tendsto_at_top : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 h_find_spec.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (project_from_sum i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((morphism_evaluation_at_points _).2 (mul_le_mul' s1 le_rfl (index_to_variable i hi f du epsilon_choice_satisfies_compatible A hA).2))
    · exact (morphism_evaluation_at_points _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, degree_bound_coefficient_witt_vector_weight_filtration n k = degree_bound_with_growth n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := Nat.cast_le.2 (by omega)
  have gf_le_k : (g i f : ℝ) ≤ k := Nat.cast_le.2 epsilon_choice_satisfies_compatible
  have e := mul wt (one_in_norm_set (Nat.cast_nonneg a))
  have e1 : specialized_shifted_monomial_map (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ a 1 = variable_power_element p _ n hn ^ a := by
    rw [variable_power_element, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [morphism_evaluation_at_points, e] at sigma_tendsto_at_top
  obtain ⟨α, β, γ', hα, hβ, hγ, house_one_le_one_house_function_and_theta_polynomials⟩ := one ⟨i, hi⟩ f a (g i f)
  have nat_equiv_unit_finsupp : witt_power_of_variable (ι := ι) (s := s) p n g i f = map_stab p _ _ (X (nonzero_label ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [witt_power_of_variable, conditional_index, dif_pos hi, map_X]
  rw [← nat_equiv_unit_finsupp] at house_one_le_one_house_function_and_theta_polynomials
  have hb := finsupp_sum_single (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_with_growth n k γ i) (Φ P) = T at sigma_tendsto_at_top coefficientwise_derivation_on_polynomial ⊢
  rw [← mul_one T, house_one_le_one_house_function_and_theta_polynomials, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul sigma_tendsto_at_top hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (subadditive_submodule_weight_bounds.trans (monotone_submodule_weight_bounds (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 coefficientwise_derivation_on_polynomial hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 coefficientwise_derivation_on_polynomial hγ))

end bounded_height_framework.E.diophantine_approximation_main_5

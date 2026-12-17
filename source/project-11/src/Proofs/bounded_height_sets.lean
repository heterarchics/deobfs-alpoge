import Proofs.witt_vector_integrality_2
import Proofs.finsupp_weight_frobenius
import Proofs.ceiling_degree_bounds
import Proofs.weight_submodule_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem convex_combination_membership_bounds_group {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : computable_with_exp_bound K dep} (h₁ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₁ a)
    (h₂ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₂ b) : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x * a + y * b) := mem_closed_sublevel_iff.2 fun m hm => by
  have e : ∀ m : grid_index_type dep,
      field_extension_degree p (fun l => x * ω₁ l + y * ω₂ l) m = x * field_extension_degree p ω₁ m + y * field_extension_degree p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [field_extension_degree]
    | add a b ha hb => rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
    | single v c => simp only [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (weighted_sum_monotone_in_weights h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₂ m hm) hy

private theorem unit_in_set_nonneg_weight {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x := by
  refine tower_double_exp_bound.weight_bounded_monotone hx ?_
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem monotone_null_sequence {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} :
    Monotone (bounded_height_framework.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem quadratic_bound_on_gamma {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    degree_bound_function_bounds_group n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ teichmuller_scaling_factor n k := by
  have h1 : ⌈(scaling_factor_bounds_group n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [scaling_factor_bounds_group]
    push_cast
    ring
  have power_2 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := power_2 4 (by norm_num)
  have h3 := power_2 3 (by norm_num)
  have h4 := power_2 1 (by norm_num)
  have e : teichmuller_scaling_factor n k = 12 * ((n + 1) * k ^ 5) := by rw [teichmuller_scaling_factor, scaling_factor_bounds_group]; ring
  have eval_rename_sum_inr_eq_aeval_map : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [degree_bound_function_bounds_group, e, eval_rename_sum_inr_eq_aeval_map]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem main_inductive_step_bounds_group (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {diophantine_condition : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
    (hP : P ∈ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k (aeval_witt_polynomial_map p n ρ) τ γ (mapped_polynomial_power p n u g) i) :
    alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (vertex_weight_fn (s := s) n k τ) (degree_bound_function_bounds_group n k γ i) ∧
      shift_monomial_support_scaled (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_function_bounds_group n k γ i)
          (alg_hom_evaluation_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) ∈
        bounded_height_framework.null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u)
          (real_evaluation_map (s := s) n k τ u) (normalized_gamma_shift k γ) (variable_power_map (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_matrix_div_result, cardinality_val, pair_index_with_even_embedding⟩ := main_construction_bounds_2 hφ hn hnk left_kernel_of_one_minus_eps hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_matrix_div_result l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have h_extend_finite : 4 * (teichmuller_scaling_factor n k : ℝ) + 2 * k ≤ large_threshold_bounds_group k := by exact_mod_cast pair_index_with_even_embedding
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have schwarz_lemma_monotonicity : (0 : ℝ) ≤ teichmuller_scaling_factor n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n},
      F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn n k τ) a → G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn n k τ) b →
      shift_monomial_support_scaled p _ n k hn τ (a + b) (F * G) =
        shift_monomial_support_scaled p _ n k hn τ a F * shift_monomial_support_scaled p _ n k hn τ b G := fun hF hG => by
    rw [shift_monomial_support_scaled, mul_add]
    exact truncation_mul_bounds_group ((mem_iff_scaled_bound _ _).1 hF) ((mem_iff_scaled_bound _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n},
      F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 d → shift_monomial_support_scaled p _ n k hn τ a F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := mem_bound_shifted (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ
  have cof : ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (n * k) := fun A hA => by
    have h2 := image_weighted_subspace_pair (s := s) (φ := φ) k τ hn hA (convex_combination_membership_bounds_group
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_matrix_div_result l).2.2)
      hA hA)
    refine ⟨tower_double_exp_bound.weight_bounded_monotone ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := cardinality_val i hi
  have n_k_plus_deriv_le_degree_bound : (n : ℝ) * k + degree_bound_function_bounds_group n k γ i ≤ teichmuller_scaling_factor n k := by exact_mod_cast d2
  have wt : Φ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn n k τ) (degree_bound_function_bounds_group n k γ i) := by
    refine tower_double_exp_bound.weight_bounded_monotone ?_ (image_weighted_subspace_pair k τ hn hP.1.1 (convex_combination_membership_bounds_group
      (Nat.cast_nonneg (scaling_factor_bounds_group n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_matrix_div_result l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have coefficientwise_derivation_on_polynomial := tower_double_exp_bound.weight_bounded_monotone n_k_plus_deriv_le_degree_bound (dg (degree_bound_function_bounds_group n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [tower_double_exp_bound.null_succ_decomposition_recursive_bound_estimates]
  refine Submodule.mem_sup_right ⟨⟨tower_double_exp_bound.weight_bounded_monotone (by linarith) coefficientwise_derivation_on_polynomial, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : shift_monomial_support_scaled p _ n k hn τ (degree_bound_function_bounds_group n k γ i) (Φ P) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn n k τ) (degree_bound_function_bounds_group n k γ i) :=
      (mem_iff_scaled_bound _ _).2 fun a ha =>
        le_of_eq (mem_range_of_mem_witt_vector_set ((mem_iff_scaled_bound _ _).1 wt) ha)
    have h3 := mem_bound_preserved (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * degree_bound_function_bounds_group n k γ i)
      (image_in_weighted_subspace_zero (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ normalized_bound n k := by
      unfold normalized_bound small_error_bound_bounds_group linear_factor_bounds_group; positivity
    refine tower_double_exp_bound.weight_bounded_monotone (by linarith) (convex_combination_membership_bounds_group
      (y := ∑ l, |real_evaluation_map (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |real_evaluation_map (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [real_evaluation_map, vertex_weight_fn, indicator_weight_function_bounds_group]; ring)
    · exact le_of_eq (by simp only [real_evaluation_map, vertex_weight_fn, indicator_weight_function_bounds_group]; ring)
    · simpa only [vertex_weight_fn, indicator_weight_function_bounds_group, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {variable_power_map (s := s) p n g i f} ⊔
    bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u) ⊔
    bounded_height_framework.null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u)
      (real_evaluation_map (s := s) n k τ u) (normalized_gamma_shift k γ) (variable_power_map (s := s) p n g) i
  have s1 : Submodule.span _ {variable_power_map (s := s) p n g i f} ⊔
      bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : bounded_height_framework.null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u)
      (real_evaluation_map (s := s) n k τ u) (normalized_gamma_shift k γ) (variable_power_map (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ shift_monomial_support_scaled p _ n k hn τ (teichmuller_scaling_factor n k) (Φ X) ∈
        S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (teichmuller_scaling_factor n k : ℝ)) :=
    ⟨(S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (teichmuller_scaling_factor n k : ℝ))).comap
      (({ toFun := shift_monomial_support_scaled p _ n k hn τ (teichmuller_scaling_factor n k)
          map_add' := truncation_additive _
          map_smul' := truncation_smul_bounds_group _ } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, epsilon_choice_satisfies_compatible, -⟩ := (hC.2.2 i hi).1 f
  have project_from_sum : ∀ j ≤ i, bounded_height_framework.null p _ n k (aeval_witt_polynomial_map p n ρ) τ γ (mapped_polynomial_power p n u g) j *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_sup_bound_2 =>
      rw [tower_double_exp_bound.null_succ_decomposition_recursive_bound_estimates, Submodule.sup_mul]
      refine sup_le (h_sup_bound_2 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have lemma_nat_inequality := quadratic_bound_on_gamma (n := n) hk (cardinality_val j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, teichmuller_scaling_factor n k = degree_bound_function_bounds_group n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * teichmuller_scaling_factor n k := by
        exact_mod_cast (show n * k + b ≤ 2 * teichmuller_scaling_factor n k by omega)
      have e := mul w (tower_double_exp_bound.weight_bounded_monotone (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [morphism_evaluation_at_points, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (monotone_null_sequence hj hw))
        (tower_double_exp_bound.weight_bounded_monotone hb' (dg b (cof A hA).2))
  have lam_ge_100 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (project_from_sum i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((morphism_evaluation_at_points _).2
        (mul_le_mul' s1 le_rfl (main_ideal_membership_and_span hn hnk ρ p hτ hi f du epsilon_choice_satisfies_compatible hA).2))
    · exact (morphism_evaluation_at_points _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (product_integrality_and_norm_bound hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, teichmuller_scaling_factor n k = degree_bound_function_bounds_group n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ teichmuller_scaling_factor n k := Nat.cast_le.2 (by omega)
  have gf_le_k : (g i f : ℝ) ≤ k := Nat.cast_le.2 epsilon_choice_satisfies_compatible
  have e := mul wt (unit_in_set_nonneg_weight (Nat.cast_nonneg a))
  have e1 : shift_monomial_support_scaled (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ a 1 =
      variable_power_prime p _ n hn ^ a := by
    rw [variable_power_prime, ← pow_mul]
    exact truncation_one _
  rw [← ha, mul_one, e1] at e
  rw [morphism_evaluation_at_points, e] at lam_ge_100
  obtain ⟨α, β, γ', hα, hβ, hγ, house_one_le_one_house_function_and_theta_polynomials⟩ := unit_decomposition_exists (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have nat_equiv_unit_finsupp : variable_power_map (ι := ι) (s := s) p n g i f =
      map_stab p _ _ (X (variable_entry ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [variable_power_map, conditional_variable_embedding, hi, ↓reduceDIte, map_X]
  rw [← nat_equiv_unit_finsupp] at house_one_le_one_house_function_and_theta_polynomials
  have hb := coeff_zero_pow_in_range hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize shift_monomial_support_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_function_bounds_group n k γ i) (Φ P) = T at lam_ge_100 coefficientwise_derivation_on_polynomial ⊢
  rw [← mul_one T, house_one_le_one_house_function_and_theta_polynomials, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul lam_ge_100 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (tower_double_exp_bound.weight_submultiplicative_recursive_bound_estimates.trans (tower_double_exp_bound.weight_bounded_monotone
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (tower_double_exp_bound.weight_bounded_monotone (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 coefficientwise_derivation_on_polynomial hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (tower_double_exp_bound.weight_bounded_monotone (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 coefficientwise_derivation_on_polynomial hγ))

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations

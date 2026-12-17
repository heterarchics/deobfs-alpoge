import Proofs.witt_vector_binomial_series

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section good_hypothesis

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem ball_monotonicity {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  (mem_closed_sublevel_iff (p := p)).2 fun a ha => ((mem_closed_sublevel_iff (p := p)).1 h a ha).trans hγ

private theorem one_in_norm_ball : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := 1) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0

private theorem binomial_expansion_in_balls {S T C V : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (a G : ℕ) :
    ∃ α β : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num)
  have h_exists_5 : C * V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST h_exists_5
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, ball_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, ball_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G h_decomposition_5 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_remaining_8, e₂⟩ := h_decomposition_5
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hα₁) ?_)
          (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_exists_5 hα₂) ?_),
        Submodule.add_mem _ (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hST hβ₁) ?_)
          (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC h_remaining_8) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem one_plus_b_power_factorization {B : computable_with_exp_bound K dep} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2) (N : ℕ) :
    ∃ γ : computable_with_exp_bound K dep, γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 :=
    Submodule.add_mem _ (ball_monotonicity one_in_norm_ball (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (ball_monotonicity hγ (by push_cast; linarith))
      (ball_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem bezout_identity_in_balls {S T C V : computable_with_exp_bound K dep} (hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hT : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hC : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : computable_with_exp_bound K dep, α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hT) (by norm_num))
      (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hC hV) (by norm_num))) (ball_monotonicity one_in_norm_ball (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := binomial_expansion_in_balls hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := one_plus_b_power_factorization hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (ball_monotonicity hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem constant_coefficient_frobenius (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (teichm_ller_lift p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      map_stab p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (computable_with_exp_bound K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (computable_with_exp_bound K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (map_stab p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem finsupp_single_identity {n : ℕ} (hn : 0 < n) (v : tree_node_tree_pullback_submodule fun _ : σ => n)
    (boolean_component_weight : v.1.2 = 0) : field_extension_degree p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, Finsupp.weight_single, Pi.one_apply, one_mul, monomial_weight, boolean_component_weight, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem pow_x_v_support_singleton [Nontrivial K] {n : ℕ} (v : tree_node_tree_pullback_submodule fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : computable_with_exp_bound K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem pow_x_v_in_ideal [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : tree_node_tree_pullback_submodule fun _ : σ => n) (boolean_component_weight : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : computable_with_exp_bound K fun _ : σ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => n) K 1 1 :=
  (mem_closed_sublevel_iff (p := p)).2 fun b hb => by
    rw [pow_x_v_support_singleton, Finset.mem_singleton] at hb
    rw [hb, finsupp_single_identity hn v boolean_component_weight]

end good_hypothesis

variable {ι κ φ : Type} {n s k : ℕ}

theorem coeff_zero_pow_eq_mapped (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : auxiliary_index_type_bounds_group κ φ s) :
    ((combined_aeval_map (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _)
        (polynomial_relation_generator n k τ ρ u i)) :=
  constant_coefficient_frobenius _ n _

theorem coeff_zero_pow_in_range (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : auxiliary_index_type_bounds_group κ φ s) :
    ((combined_aeval_map (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u) :=
          by
  let v : tree_node_tree_pullback_submodule fun _ : auxiliary_index_type_bounds_group κ φ s => n := ⟨(i, 0), hn⟩
  have total_coeff_degree := finsupp_single_identity (p := p) hn v rfl
  have hsupp := pow_x_v_support_singleton (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) v
  have hk' : (1 : ℝ) ≤ large_threshold_bounds_group k := by
    unfold large_threshold_bounds_group
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(mem_closed_superlevel_iff (p := p)).2 ?_,
    (mem_closed_sublevel_iff (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, total_coeff_degree]
  · simpa [hsupp, total_coeff_degree] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_witt_X_is_coeff]
    rfl

theorem unit_decomposition_exists (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_bounds_group ι φ s => n),
      α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
      γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
      1 = variable_power_prime p _ n hn ^ a * α + map_stab p _ _ (X (variable_entry j f 0)) ^ G * β +
        ((combined_aeval_map (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) p
  have : ExpChar (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 =
      X (σ := tree_node_tree_pullback_submodule fun _ : variable_index_type_bounds_group ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [teichm_ller_lift, hn]
  let x : variable_index_type_bounds_group ι φ s → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n :=
    fun l => (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun l => by
    simp only [x, hc]
    exact pow_x_v_in_ideal hn _ rfl
  have hB : ((combined_aeval_map (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (variable_entry j f 2) * x zero_marker + x (variable_entry j f 3) * x (variable_entry j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (X (variable_entry j f 2) * X zero_marker + X (variable_entry j f 3) * X (variable_entry j f 0) - 1 :
        MvPolynomial (variable_index_type_bounds_group ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : variable_power_prime p _ n hn = x zero_marker := by
    rw [show x zero_marker = _ from congrArg (· ^ p ^ (n - 1)) (hc zero_marker)]
    rfl
  have hV : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (variable_entry j f 0)) = x (variable_entry j f 0) := by
    simp only [map_stab, aeval_X, x]
  rw [hV, hB, hT]
  exact bezout_identity_in_balls (hx _) (hx _) (hx _) (hx _) a G

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations

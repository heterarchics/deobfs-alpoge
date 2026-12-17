module
public import Proofs.computable_nullstellensatz_approx

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

private theorem filtration_monotone_in_bound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem null_monotone_in_parameters_gaussian_theta_transformations (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k' :=
      filtration_monotone_in_bound (by exact_mod_cast hk)
    have h0 : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
      unfold evaluation_submodule_bounded_height_framework
      exact Submodule.map_mono (inf_le_inf_left _ (filtration_monotone_in_bound (by exact_mod_cast hk)))
    have ih := null_monotone_in_parameters_gaussian_theta_transformations p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (filtration_monotone_in_bound (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem variable_in_unit_interval_ball (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := algebra_map_homogeneous_degree_bound (p := p) (dep := fun _ : ι => 2) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (fun _ => by norm_num) (isHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u)
  exact mem_closed_sublevel_iff.2 fun a ha => by rw [mem_valuation_set_iff_val_eq.1 h a ha]; norm_num

private theorem height_bound_on_generator {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (u : ι) :
    height_bound_algebraic_independence K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [negation_vector] using left_kernel_of_one_minus_eps

private theorem abs_le_implies_nat_abs_le {x : ℤ} {N : ℕ} (h : |x| ≤ N) : negation_vector x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold negation_vector
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem bounded_by_monotone {ι : Type} [Fintype ι] [DecidableEq ι] {V : implicit_function_data_gaussian_theta_transformations ι}
    {N N' : ℕ} (h : V.bounded_size_condition N) (hN : N ≤ N') : V.bounded_size_condition N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def threshold_N (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def scaled_bound_gaussian_theta_transformations (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (threshold_N T k₁ N) + 1) * (n + 1) + 1

private def combined_index (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (threshold_N T k₁ N) (scaled_bound_gaussian_theta_transformations C₀ T k₁ N n) + scaled_bound_gaussian_theta_transformations C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (threshold_N T k₁ N) + 2 * N + 2

private def final_bound_gaussian_theta_transformations_2 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (combined_index T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem final_bound_computable {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (tower_height_base : Computable B) (c_k_in_T : Computable₂ T) (h_k1_computable : Computable₂ k₁)
    (h_comp2_p0 : Computable₂ p₀) (h_computable_15 : Computable C₀) (h_comp_p1 : Computable p₁) (h_computable_k : Computable₂ k') :
    Computable₂ (final_bound_gaussian_theta_transformations_2 B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := computable_add_bounded_height_framework hN (computable_const_bound_expression_positivity 1)
  have hS : Computable fun q : ℕ × ℕ => threshold_N T k₁ q.1 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework hN1 (c_k_in_T.comp hN hN1)) (h_k1_computable.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => scaled_bound_gaussian_theta_transformations C₀ T k₁ q.1 q.2 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (h_computable_15.comp hS) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 1)
  have hK : Computable fun q : ℕ × ℕ => combined_index T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hN (h_computable_k.comp hS ha)) ha) (h_comp2_p0.comp hN hN1))
      (h_comp_p1.comp hS)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hN)) (computable_const_bound_expression_positivity 2)
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (tower_height_base.comp hK) hN1) (computable_const_bound_expression_positivity 1)

theorem main_result_11 : conditional_computable_diophantine := by
  intro B tower_height_base h_tower_var h_tower_param intro_hypothesis_3
  obtain ⟨T, k₁, p₀, c_k_in_T, h_k1_computable, h_comp2_p0, left_kernel_of_one_minus_eps⟩ := h_tower_param
  obtain ⟨C₀, p₁, k', h_computable_15, h_comp_p1, h_computable_k, hT⟩ := intro_hypothesis_3
  refine ⟨final_bound_gaussian_theta_transformations_2 B T k₁ p₀ C₀ p₁ k',
    final_bound_computable tower_height_base c_k_in_T h_k1_computable h_comp2_p0 h_computable_15 h_comp_p1 h_computable_k, ?_⟩
  intro ι _ _ V N k n hprim hV hk transition_bound J z τ u γ M hJ₀ hτ hz hzu hγ hM h_extra_47 h_main_3 hP
  set N' := threshold_N T k₁ N with hN'
  set a := scaled_bound_gaussian_theta_transformations C₀ T k₁ N n with ha
  set K := combined_index T k₁ p₀ C₀ p₁ k' N n with hK
  have h_n_prime_def : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have ha_def : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have h_k_def_2 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have h_height_error_eq : ((final_bound_gaussian_theta_transformations_2 B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [final_bound_gaussian_theta_transformations_2, hK]; push_cast; ring
  rw [h_height_error_eq] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have card_dependent_le_n : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have h_c_plus_one_le : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [ha_def, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have h_bound_cj : (B K : ℝ) ≤ J := by nlinarith
  have bound_product_le_j : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := h_tower_var ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have height_and_eval_zero : ∀ i, height_bound_algebraic_independence K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * negation_vector ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (abs_le_implies_nat_abs_le ((hV.2.1 i).2 m)) hB0
      _ ≤ J := bound_product_le_j
  have h_neg_vec_bound_5 : negation_vector (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_ratio_in_oval : a * γ + C + 1 / (K : ℝ) ≤ a * (negation_vector (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < negation_vector (z u) / J := by rw [lt_div_iff₀ j_squared_eq_neg_one]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (negation_vector (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_mem_filter_snd, h_eta, h_ideal_membership_4⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M h_bound_cj (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) height_and_eval_zero
    (fun j _ => ⟨fun _ => ⟨height_bound_on_generator K (B K) (by omega) j_squared_eq_neg_one.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using h_neg_vec_bound_5⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_ratio_in_oval⟩)
    hM (h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) j_squared_eq_neg_one.le))
  have h_k_le_n : (k : ℝ) ≤ N := by exact_mod_cast transition_bound
  obtain ⟨P, R, h_degree_bound_16, h_intro_var_54, h_prime_bound, hPz, hPR⟩ := hP p (by omega) h_mem_filter_snd
  have hA : P - map_stab p _ _ (X u) * R ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (filtration_monotone_in_bound (by push_cast; linarith) h_degree_bound_16) ?_
    exact filtration_monotone_in_bound (by push_cast; linarith) (norm_set_mul (variable_in_unit_interval_ball p u) h_intro_var_54)
  obtain ⟨B', hB', h_left_kernel_7⟩ := left_kernel_of_one_minus_eps ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_mem_filter_snd (h.trans h_extra_47)
  obtain ⟨P', hP', h_partition_4⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (bounded_by_monotone hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (filtration_monotone_in_bound (by exact_mod_cast transition_bound) h_degree_bound_16) (filtration_monotone_in_bound (by exact_mod_cast transition_bound) h_intro_var_54)
    h_prime_bound hB' h_left_kernel_7 z hz hΔ hPz
  apply h_partition_4
  apply h_ideal_membership_4
  have hmono := null_monotone_in_parameters_gaussian_theta_transformations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (show k' N' a ≤ K by omega) (V.kernel_eval_hom p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end bounded_height_framework.gaussian_theta_transformations

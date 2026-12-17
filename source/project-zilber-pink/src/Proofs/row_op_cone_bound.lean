module
public import Proofs.gauss_sum_cone_definitions
public import Proofs.equivalence_independence_exchange
public import Proofs.energy_decomposition_bound
public import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift


@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace row_op_cone_bound

theorem row_op_congruence {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → saturation_set → ZMod m} {ω ω' : saturation_set}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    update_add_multiple_additive_combinatorics_sieve X i j c α ω = update_add_multiple_additive_combinatorics_sieve Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [update_add_multiple_additive_combinatorics_sieve, h]
  · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα, h]

theorem row_op_involution {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → saturation_set → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : saturation_set) : update_add_multiple_additive_combinatorics_sieve (update_add_multiple_additive_combinatorics_sieve X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
  · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα]

theorem outer_measure_subadditivity_2 {ι : Type} (s : Finset ι) (A : ι → saturation_set → Prop) :
    probability_x (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, probability_x (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (independent_family_measure.probability_of_false_event fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (modular_update_probability.measure_subadditivity_union (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem row_op_option_swap (hij : i ≠ j) (E : I → saturation_set → ZMod (p ^ n)) (s : Option ℤ) :
    update_add_multiple_additive_combinatorics_sieve E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = linear_combination_mod_pn E i j s := by
  rcases s with _ | s
  · funext ω; simp [update_add_multiple_additive_combinatorics_sieve, linear_combination_mod_pn, Function.update_of_ne hij.symm]
  · funext ω; simp [update_add_multiple_additive_combinatorics_sieve, linear_combination_mod_pn]

theorem option_swap_range (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem elim_swap_ne (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem elim_swap_relation (hij : i ≠ j) (G : I → saturation_set → ZMod (p ^ n)) (s : Option ℤ) :
    cone_relation (update_add_multiple_additive_combinatorics_sieve G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (update_add_multiple_additive_combinatorics_sieve G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (one_point_zmod_conversion p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, update_add_multiple_additive_combinatorics_sieve]
    · simp [one_point_linear_combo, one_point_zmod_conversion, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
    · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (distribution_concentration_property p 0) (Subsingleton.elim _ _)
      · rw [teichmuller_zero_is_cast, teichmuller_zero_is_cast, Units.val_one, one_mul]
        simp [one_point_linear_combo, one_point_zmod_conversion, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem cone_bound_approximation (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (h_approx_nonneg : 0 ≤ poly_bounded_at)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (h_inclusion_matrix : proper_analytic_action_data fun ω α => E'' α ω)
    (h_approx_cond_3 : ∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E i j s α ω ≠ update_add_multiple_additive_combinatorics_sieve E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : p_adic_norm_formula u ≤ 2 * poly_bounded_at * T) :
    p_adic_norm_formula (Cone.cone_element_from_finset N' (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) w u)) ^ 2 ≤
      p_adic_norm_formula (Cone.cone_element_from_finset N' (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * mutual_info_fano_fintype (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := mutual_info_fano_fintype ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have phi_bound : 0 ≤ φ := Real.sqrt_nonneg _
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_kernel_cond : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, b α 0 μ ≤ poly_bounded_at.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_approx_nonneg]; exact b_le_approximation α 0 μ
  have third_component_5 : √(Fintype.card I : ℝ) * mutual_info_fano_fintype ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left valuation_subring_integral]; nlinarith
    have h2 : mutual_info_fano_fintype ε (n * Real.log p) ≤ φ := by
      simp only [hφ, mutual_info_fano_fintype]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) valuation_subring_integral
  have hdist : ∀ s : ℤ, dist (cone_construction_additive_combinatorics_sieve S n b E i j s) (cone_construction_additive_combinatorics_sieve S n b E'' i j s) ≤ 4 * poly_bounded_at * T * φ := by
    intro s
    have := distance_bound_independent_families S b hb h_kernel_cond hij hE h_inclusion_matrix hε0 (by linarith) h_approx_cond_3 s
    rw [Real.coe_toNNReal _ h_approx_nonneg] at this
    calc _ ≤ _ := this
      _ ≤ 4 * poly_bounded_at * (T * φ) := by gcongr
      _ = _ := by ring
  have h_red : ∀ (E₀ : I → saturation_set → ZMod (p ^ n)), (proper_analytic_action_data fun ω α => E₀ α ω) → ∀ s : ℤ,
      p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E₀ i j s) ≤ poly_bounded_at * T := by
    intro E₀ h_disjoint_surj_3 s
    have hu := shifted_family_is_smooth hij h_disjoint_surj_3 (s : ZMod (p ^ n))
    have := Cone.cone_norm_bound S hb h_kernel_cond hu
    rw [Real.coe_toNNReal _ h_approx_nonneg] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_approx_nonneg)
    rw [Real.sqrt_le_left valuation_subring_integral]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) valuation_subring_integral
    nlinarith
  set z := Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E i j)) w u with hz
  set h_inductive_2 := Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' i j)) w u with h_trace_eq_3
  have h_extra_45 : ∀ v, dist (z v) (h_inductive_2 v) ≤ 4 * poly_bounded_at * T * φ := by
    intro v
    by_cases boolean_component_weight : v = w
    · rw [boolean_component_weight, hz, h_trace_eq_3, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, h_trace_eq_3, Function.update_of_ne boolean_component_weight, Function.update_of_ne boolean_component_weight]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have h_z_eq_neg_sum : ∀ v, p_adic_norm_formula (z v) + p_adic_norm_formula (h_inductive_2 v) ≤ 4 * poly_bounded_at * T := by
    intro v
    by_cases boolean_component_weight : v = w
    · rw [boolean_component_weight, hz, h_trace_eq_3, Function.update_self, Function.update_self]; linarith
    rw [hz, h_trace_eq_3, Function.update_of_ne boolean_component_weight, Function.update_of_ne boolean_component_weight]
    cases v with
    | infty =>
      have h0 : p_adic_norm_formula (0 : W.M.F) = 0 := dist_self _
      show p_adic_norm_formula (0 : W.M.F) + p_adic_norm_formula (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg h_approx_nonneg valuation_subring_integral]
    | coe v0 =>
      change p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E i j (v0.val : ℤ)) + p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E'' i j (v0.val : ℤ)) ≤ _
      have := h_red E hE (v0.val : ℤ)
      have := h_red E'' h_inclusion_matrix (v0.val : ℤ)
      have : 0 ≤ poly_bounded_at * T := mul_nonneg h_approx_nonneg valuation_subring_integral
      linarith
  have key := norm_difference_bound_additive_combinatorics_sieve N' z h_inductive_2 OnePoint.infty
  rw [cone_defect_entropy_bounds.cone_norm_invariance, cone_defect_entropy_bounds.cone_norm_invariance] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_inductive_2 v) ≤ N'.card * (4 * poly_bounded_at * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_extra_45 v
  have pfaffian_as_determinant_of_submatrix : ∑ v ∈ N', (p_adic_norm_formula (z v) + p_adic_norm_formula (h_inductive_2 v)) ≤ N'.card * (4 * poly_bounded_at * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_z_eq_neg_sum v
  have h_nonzero_action : 0 ≤ ∑ v ∈ N', dist (z v) (h_inductive_2 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have H_product_rule := mul_le_mul hs1 pfaffian_as_determinant_of_submatrix (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [H_product_rule, key]

end row_op_cone_bound

end additive_combinatorics_sieve.Field

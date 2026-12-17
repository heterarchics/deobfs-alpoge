module
public import Proofs.height_data_rules
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_evaluation_as_weighted_sum (a : grid_index_type dep) : dual_vector_sum_formula p 1 a = ∑ v ∈ a.support, (a v : ℝ) * monomial_weight p v := by
  rw [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem one_in_valuation_set : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0)) 0

private theorem one_in_zero_radius_ball : (1 : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_4 (Submodule.zero_mem (weight_eq_submodule p dep K 1 0)) 0

private theorem product_mem_filtered_sum {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (β v)) : ∏ v ∈ s, f v ^ e v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_valuation_set
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prod_in_strict_valuation_set {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_eq_submodule p dep K 1 (β v)) : ∏ v ∈ s, f v ^ e v ∈ weight_eq_submodule p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_zero_radius_ball
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (pow_mem_valuation_set_graded_ideal_witt_constructions_4 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem norm_set_monotone_root_height_bounds_3 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hγ

private theorem weight_eq_subset_weight_le {γ : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).le

private theorem monomial_in_strict_valuation_set (I : grid_index_type dep) : (monomial I 1 : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (dual_vector_sum_formula p 1 I) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem negative_valuation_implies_zero {γ : ℝ} (hγ : γ < 0) {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mem_valuation_set_iff_val_eq.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (h_dep : ι' → ℕ)

theorem ev_coeff_bound_nonneg (z : tree_truncation_data p ι (computable_with_exp_bound K h_dep)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : ev K dep z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (norm_set_monotone_root_height_bounds_3 ?_ (product_mem_filtered_sum a.support _ a (fun v => c * monomial_weight p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * monomial_weight p v) = c * dual_vector_sum_formula p 1 a := by
        rw [monomial_evaluation_as_weighted_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ a ha) hc

theorem ev_coeff_bound_general (z : tree_truncation_data p ι (computable_with_exp_bound K h_dep)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weight_eq_submodule p h_dep K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) : ev K dep z Q ∈ weight_eq_submodule p h_dep K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_in_strict_valuation_set a.support _ a (fun v => c * monomial_weight p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * monomial_weight p v) = c * γ := by
    rw [← mem_valuation_set_iff_val_eq.1 hQ a ha, monomial_evaluation_as_weighted_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem ev_truncation_error_bound (Q : computable_with_exp_bound K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ weight_eq_submodule p _ K 1 γ) (hγ : γ ≤ k)
    (hc : 0 ≤ c) (schwarz_form_and_metric_smoothness ε : tree_truncation_data p (Fin N) (computable_with_exp_bound K fun _ : ι => n)) (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n))
    (E : tree_truncation_data p (Fin N) (computable_with_exp_bound K fun _ : κ => n))
    (h_log_height_nonneg_4 : ∀ j, ∀ l < n, (schwarz_form_and_metric_smoothness j).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ weight_eq_submodule p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j, WittVector.truncate n (ε j) = WittVector.truncate n (tree_truncation_data.map (ev K _ r).toRingHom E j)) :
    ev K _ (schwarz_form_and_metric_smoothness + ε) Q - ∑ I ∈ (frobenius_composition p _ K Q).support with dual_vector_sum_formula p 1 I < 1,
        ev K _ schwarz_form_and_metric_smoothness (D p K I Q) * ev K _ ε (monomial I 1) ∈
      evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * γ) := by
  classical
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.truncated_binomial_matrix schwarz_form_and_metric_smoothness ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => dual_vector_sum_formula p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hQ
  by_cases h_gamma_sq_integrable : dual_vector_sum_formula p 1 I ≤ γ
  · have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_congruent_mod_eq (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, ev_map_commute]
    have aux_hypothesis : ev K _ E (monomial I 1) ∈ weight_eq_submodule p (fun _ : κ => n) K 1 (dual_vector_sum_formula p 1 I) := by
      have h := ev_coeff_bound_general (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomial_in_strict_valuation_set I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) schwarz_form_and_metric_smoothness (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [homogeneous_form_eval_diophantine_approximation_main_2]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 aux_hypothesis a ha).symm ▸ hI.2
      · exact mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 aux_hypothesis a ha).trans_le (h_gamma_sq_integrable.trans hγ)
    · refine norm_set_monotone_root_height_bounds_3 ?_ (ev_coeff_bound_nonneg (fun _ : Fin N => n) (fun _ : ι => n) schwarz_form_and_metric_smoothness hc h_log_height_nonneg_4 (weight_eq_subset_weight_le hD))
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (weighted_sum_nonneg_graded_ideal_witt_constructions (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [negative_valuation_implies_zero (sub_neg.2 (not_le.1 h_gamma_sq_integrable)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

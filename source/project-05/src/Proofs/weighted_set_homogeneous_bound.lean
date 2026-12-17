import Proofs.weighted_ideal_membership
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace weight_set_algebraic_closure

section not_algebraically_independent_wrt_bound
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_in_filtered_module_at_zero (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem norm_set_monotone_root_height_bounds_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem finset_prod_valuation {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_in_filtered_module_at_zero (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem alg_hom_preserves_weighted_bound_homogeneous {σ : Type} (φ : MvPolynomial σ K →ₐ[K] computable_with_exp_bound K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have total_coeff_degree : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← total_coeff_degree, Finset.sum_mul]
  exact finset_prod_valuation _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX i) (e i)

omit [Fact p.Prime] in
theorem witt_vector_single_valuation (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    dual_vector_sum_formula p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem variable_in_valuation_ball (ω : ι → ℝ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K ω (ω l) := by
  have boolean_component_weight : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : map_stab p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), boolean_component_weight⟩ : tree_node_tree_pullback_submodule (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [map_stab, aeval_X, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) boolean_component_weight]
    rfl
  rw [e]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (witt_vector_single_valuation (p := p) ω _ _).trans ?_
  simp only [monomial_weight, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end not_algebraically_independent_wrt_bound

section subalgebra_extension_existence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem homogeneous_component_weighted_bound (ω : move_type r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (move_type.reduce_a_x, i) ≤ M) (hb : ω (move_type.reduce_b_x, i) ≤ M) :
    map_stab p (constant_level_map d r m) K (evaluate_two_var_poly K d r h i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K ω (δ * M) := by
  refine alg_hom_preserves_weighted_bound_homogeneous
    ((map_stab p (constant_level_map d r m) K).comp (aeval ![X (move_type.reduce_a_x, i), X (move_type.reduce_b_x, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using norm_set_monotone_root_height_bounds_3 ha (variable_in_valuation_ball (p := p) (K := K) (m := m) ω (move_type.reduce_a_x, i))
  · simpa using norm_set_monotone_root_height_bounds_3 hb (variable_in_valuation_ball (p := p) (K := K) (m := m) ω (move_type.reduce_b_x, i))

theorem shifted_homogeneous_weighted_bound (ω : move_type r × Fin d → ℝ) {M : ℝ} (root_of_power_in_ring_of_integers : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (move_type.reduce_a_x, i) ≤ M)
    (hb : ω (move_type.reduce_b_x, i) ≤ M) :
    map_stab p (constant_level_map d r m) K (monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K ω (((root_of_power_in_ring_of_integers : ℝ) + δ) * M) := by
  rw [monomial_times_evaluated_poly, map_mul, map_pow]
  refine norm_set_monotone_root_height_bounds_3 (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (norm_set_monotone_root_height_bounds_3 ha
    (variable_in_valuation_ball (p := p) (K := K) (m := m) ω (move_type.reduce_a_x, i))) root_of_power_in_ring_of_integers) (homogeneous_component_weighted_bound ω h i hh ha hb))

theorem multi_shift_weighted_bound (ω : move_type r × Fin d → ℝ) {M : ℝ} (root_of_power_in_ring_of_integers E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (move_type.reduce_a_x, i') ≤ M) :
    map_stab p (constant_level_map d r m) K (shifted_monomial_product K d r root_of_power_in_ring_of_integers E δ i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K ω (((root_of_power_in_ring_of_integers : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [shifted_monomial_product, map_mul, map_pow, map_pow, map_prod]
  have hP := finset_prod_valuation (p := p) (Finset.univ.erase i)
    (fun i' => map_stab p (constant_level_map d r m) K (X (move_type.reduce_a_x, i'))) (fun _ => M)
    fun i' _ => norm_set_monotone_root_height_bounds_3 (ha i') (variable_in_valuation_ball (p := p) (K := K) (m := m) ω (move_type.reduce_a_x, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (norm_set_monotone_root_height_bounds_3 (ha i) (variable_in_valuation_ball (p := p) (K := K) (m := m) ω (move_type.reduce_a_x, i)))
    (root_of_power_in_ring_of_integers + δ i)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP E)
  refine norm_set_monotone_root_height_bounds_3 (le_of_eq ?_) H
  push_cast
  ring

theorem finset_filter_range_sum_eq {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem complementary_filter_constant_sum {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem cumulative_weighted_bound (ω : move_type r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (root_of_power_in_ring_of_integers κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (move_type.reduce_a_x, i) ≤ M) (hb : ∀ i, ω (move_type.reduce_b_x, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    map_stab p (constant_level_map d r m) K (factored_polynomial K d r root_of_power_in_ring_of_integers E h δ j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K ω
      (((d : ℝ) * ((root_of_power_in_ring_of_integers : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((root_of_power_in_ring_of_integers : ℝ) + δ i) * M ≤ ((root_of_power_in_ring_of_integers : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 root_of_power_in_ring_of_integers) hM
  rw [factored_polynomial, map_mul, map_prod, map_prod]
  have h1 := finset_prod_valuation (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => map_stab p (constant_level_map d r m) K (monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h i)) (fun _ => ((root_of_power_in_ring_of_integers : ℝ) + κ) * M)
    fun i _ => norm_set_monotone_root_height_bounds_3 (hδ i) (shifted_homogeneous_weighted_bound ω root_of_power_in_ring_of_integers h i (hh i).1 (ha i) (hb i))
  have h2 := finset_prod_valuation (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => map_stab p (constant_level_map d r m) K (shifted_monomial_product K d r root_of_power_in_ring_of_integers (E ((i : ℕ) + 1)) δ i))
    (fun i => ((root_of_power_in_ring_of_integers : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => norm_set_monotone_root_height_bounds_3 (add_le_add_left (hδ i) _) (multi_shift_weighted_bound ω root_of_power_in_ring_of_integers (E ((i : ℕ) + 1)) δ i ha)
  refine norm_set_monotone_root_height_bounds_3 (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, complementary_filter_constant_sum,
    finset_filter_range_sum_eq hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end subalgebra_extension_existence

theorem degree_bound_inequality_weight_set_algebraic_closure {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (bound_q_s_l_m q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1) ≤
      global_bound_constant d q r s l m κ := by
  set P := (8 * d) ^ d * bound_with_kappa q s l m κ with h_p_def_3
  have house_pow_le_pow_house : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : bound_q_s_l_m q s l m + κ ≤ P := by
    have : bound_q_s_l_m q s l m + κ ≤ bound_with_kappa q s l m κ := by unfold bound_with_kappa; omega
    exact this.trans (Nat.le_mul_of_pos_left _ house_pow_le_pow_house)
  have log_height_bound : ∀ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ log_height_bound).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : power_sum_coefficient_sequence d q s l m κ (d + 1) = 8 * d * P := by
    simp only [power_sum_coefficient_sequence, h_p_def_3, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have h_det_norm_lower_bound : 100 * d * q * r ^ 4 * power_sum_coefficient_sequence d q s l m κ (d + 1) ≤ global_bound_constant d q r s l m κ := by
    unfold global_bound_constant
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have eval_rename_sum_inr_eq_aeval_map : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := eval_rename_sum_inr_eq_aeval_map
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at h_det_norm_lower_bound
  calc d * (bound_q_s_l_m q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans h_det_norm_lower_bound

end weight_set_algebraic_closure

open weight_set_algebraic_closure in
theorem main_theorem_8 : weight_set_algebraic_closure := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 h_j_def
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := cumulative_weighted_bound (p := p) (K := K) (r := r) (m := m) (1 : move_type r × Fin d → ℝ) zero_le_one
      (bound_q_s_l_m q s l m) κ (power_sum_coefficient_sequence d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) h_j_def
    refine norm_set_monotone_root_height_bounds_3 ?_ H
    have hN := degree_bound_inequality_weight_set_algebraic_closure (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) h_j_def
    have hR : ((d * (bound_q_s_l_m q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), power_sum_coefficient_sequence d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (global_bound_constant d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ height_bound_max_expression q r τ := (hτ _).trans (le_max_left _ _)
    have H := cumulative_weighted_bound (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (bound_q_s_l_m q s l m) κ (power_sum_coefficient_sequence d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) h_j_def
    refine norm_set_monotone_root_height_bounds_3 (le_of_eq ?_) H
    simp only [weight_function_diophantine_complexity_bounds]

end bounded_height_framework.height_bound_framework.polynomial_data_structure

import Proofs.graded_ideal_valuation
import Proofs.witt_frobenius_coeff_2

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

variable {p : ℕ} [Fact p.Prime]
section limit_of_primewise_limit
variable {K : Type} [Field K]

theorem support_disjoint_from_index_is_zero {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : grid_index_type dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : level_weight p a l = 0 := by
  rw [level_weight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v boolean_component_weight => by rw [if_neg (h v boolean_component_weight), smul_zero]

theorem weighted_sum_bound_witt_vector_filtration_2 {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : grid_index_type fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (h_u_fourth_bound : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e)
    (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : level_weight p a u + level_weight p a e = p ^ j)
    (h2 : level_weight p a u + ∑ k, level_weight p a (y k) = p ^ j) (ω : ι → ℝ) (special_element_condition_special_element_closure_congruence special_val : ℝ) (h_omega_eq : ∀ k, ω (y k) = special_val)
    (hu : ω u ≤ special_element_condition_special_element_closure_congruence) (he : ω e + special_val ≤ special_element_condition_special_element_closure_congruence) : field_extension_degree p ω a ≤ special_element_condition_special_element_closure_congruence * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [weight_one_eval_formula]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, level_weight p a l = 0 := fun l hl => support_disjoint_from_index_is_zero fun v boolean_component_weight v_eval_ratio_eq => hl (by
    rcases hs v boolean_component_weight with h | h | ⟨k, hk⟩
    · rw [← v_eval_ratio_eq, h]; exact Finset.mem_insert_self _ _
    · rw [← v_eval_ratio_eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← v_eval_ratio_eq, ← hk]; exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨h_u_fourth_bound, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have coroot_commutes_with_other_e : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert coroot_commutes_with_other_e, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [h_omega_eq]
  have hsum : (∑ k, (level_weight p a (y k) : ℝ)) = level_weight p a e := by
    have : ∑ k, level_weight p a (y k) = level_weight p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, special_val * ((level_weight p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      special_val * ((level_weight p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (level_weight p a u : ℝ) + level_weight p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_submodule_pow_le : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((level_weight p a u : ℝ) + level_weight p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [h_submodule_pow_le]
  have hU : (0 : ℝ) ≤ level_weight p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ level_weight p a e := Nat.cast_nonneg _
  have ceiling_quotient_formula := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have degree_formula_local_embedding_approximation := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((level_weight p a u : ℝ) * p / (p : ℝ) ^ n) =
      ω u * (level_weight p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((level_weight p a e : ℝ) * p / (p : ℝ) ^ n) =
      ω e * (level_weight p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have eval_rename_sum_inr_eq_aeval_map : special_val * ((level_weight p a e : ℝ) * p / (p : ℝ) ^ n) =
      special_val * (level_weight p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  nlinarith

theorem weighted_sum_single_nonzero {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : grid_index_type fun _ : Fin (N + 1) => m + 1}
    (h0 : level_weight p a 0 = m * p ^ j) (hk : level_weight p a k.succ = p ^ j)
    (ho : ∀ k', k' ≠ k → level_weight p a k'.succ = 0) :
    field_extension_degree p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [weight_one_eval_formula, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp)
      (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem weighted_sum_linearity_decomposition {n N : ℕ} (ω : Fin N → ℝ) (b : grid_index_type fun _ : Fin N => n) :
    field_extension_degree p ω b = ∑ k, ω k * field_extension_degree p (indicator_function_graded_ideal_witt_constructions {k}) b := by
  rw [weight_one_eval_formula]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_one_eval_formula, Finset.sum_eq_single k (fun l _ hl => by simp [indicator_function_graded_ideal_witt_constructions, hl]) (by simp)]
  simp [indicator_function_graded_ideal_witt_constructions]

theorem monomial_in_weighted_set_height_and_lattice_definitions {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 * monomial_weight p v) := by
  rw [X, mem_closed_sublevel_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, Finsupp.weight_single, one_smul]

theorem monomial_power_in_weighted_set {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : computable_with_exp_bound K fun _ : ι => m + 1) ^ k ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine valuation_set_monotone_in_gamma (le_of_eq ?_) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (monomial_in_weighted_set_height_and_lattice_definitions ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight]
  field_simp
  ring

theorem variable_in_weighted_set_height_and_lattice_definitions {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [map_stab, aeval_X, teichmuller_coeff_zero_is_variable]
  refine valuation_set_monotone_in_gamma (le_of_eq ?_) (monomial_power_in_weighted_set m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end limit_of_primewise_limit

section liouville_type_bound
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem coefficient_membership_basic (hL : witt_coeff_support_property) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (ω : index_type_injections N q d × Fin d → ℝ) (kronecker_delta_index : ℝ) (wn : Fin N → ℝ) (h0 : ω (index_type_injections.case_2 ρ, i) = kronecker_delta_index)
    (hn : ∀ k b, ω (index_type_injections.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < squared_base_times_linear_param N q t + 1, (witt_vector_construction p N q d t i ρ a l).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((Fin.cases kronecker_delta_index wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (index_type_injections.case_2 ρ, i)).coeff j =
        X ⟨((index_type_injections.case_2 ρ, i), j), hj⟩ := by
      simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [witt_vector_construction, Fin.cases_zero]
    rw [hc]
    refine valuation_set_monotone_in_gamma (le_of_eq ?_) (monomial_in_weighted_set_height_and_lattice_definitions ω _)
    simp only [monomial_weight, h0]
  · simp only [witt_vector_construction, Fin.cases_succ]
    refine mem_closed_sublevel_iff.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) (Fin (N - 1)) a
        (fun b => (index_type_injections.n ρ k b, i)) j hj a' ha'
    rw [constant_weight_valuation_sum ω (wn k) a' (fun v
        boolean_component_weight => by obtain ⟨b, hb⟩ := hs v boolean_component_weight; rw [← hb, hn]), hd]

theorem coeff_membership_with_bounds (hL : witt_coeff_support_property) (hR : wittr_vector_coefficient_support)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (ω : index_type_injections N q d × Fin d → ℝ) (special_element_condition_special_element_closure_congruence special_val : ℝ) (hy : ∀ b j, ω (index_type_injections.y b j, i) = special_val)
    (hu : ∀ k b, ω (index_type_injections.n ρ k b, i) ≤ special_element_condition_special_element_closure_congruence) (he : ω (index_type_injections.case_2 ρ, i) + special_val ≤ special_element_condition_special_element_closure_congruence) :
    ∀ l : Fin (N + 1), ∀ j < squared_base_times_linear_param N q t + 1, (mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a
        l).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((Fin.cases 0 (fun _ => special_element_condition_special_element_closure_congruence) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [mapped_witt_vector, witt_vector_construction_b, witt_vector_family.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [mapped_witt_vector, witt_vector_family.map, Fin.cases_succ, WittVector.map_coeff]
  refine evaluation_preserves_valuation_partial_witt_vector_filtration_2 ω (fun _ => special_element_condition_special_element_closure_congruence)
    {x | ∃ b, x = ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [evaluation_of_generator_formula]
    refine mem_closed_sublevel_iff.2 fun a' ha' => ?_
    have h_u_fourth_bound : ((index_type_injections.n ρ k b : index_type_injections N q d), i) ≠ (index_type_injections.case_2 ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((index_type_injections.y b j : index_type_injections N q d), i) ≠ (index_type_injections.n ρ k b, i) ∧
        ((index_type_injections.y b j : index_type_injections N q d), i) ≠ (index_type_injections.case_2 ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((index_type_injections.y b j : index_type_injections N q d), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) N (fun j => σ i (B (h_lift_growth_bound ρ) k j))
      (index_type_injections.n ρ k b, i) (index_type_injections.case_2 ρ, i) (fun j => (index_type_injections.y b j, i)) h_u_fourth_bound hy' hinj j' hj' a' ha'
    exact weighted_sum_bound_witt_vector_filtration_2 _ _ _ h_u_fourth_bound hy' hinj hs h1 h2 ω special_element_condition_special_element_closure_congruence special_val (fun j => hy b j) (hu k b) he
  · refine mem_closed_sublevel_iff.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i)) j hj a' ha'
    rw [constant_weight_valuation_sum (fun _ => special_element_condition_special_element_closure_congruence) special_element_condition_special_element_closure_congruence a' (fun _ _ => rfl), hd]
  · intro a' ha' v boolean_component_weight
    obtain ⟨hs, _⟩ := hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (squared_base_times_linear_param N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v boolean_component_weight
    exact ⟨b, hb.symm⟩

theorem evaluation_preserves_module (hL : witt_coeff_support_property) {m N : ℕ}
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N galois_orbit_finiteness_2) P ∈
      weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D := by
  have h := evaluation_maps_strict_level_set (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N galois_orbit_finiteness_2) (c := 1) (fun l j hj => mem_valuation_set_iff_val_eq.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin N) (m + 1) (Fin N) (fun j => galois_orbit_finiteness_2 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem evaluation_scales_bound (hS : witt_coeff_valuation_pattern) {m N : ℕ}
    {P' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => m + 1) (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N) P' ∈
      weight_eq_submodule p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((m + 1) * D) :=
  evaluation_maps_strict_level_set (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
      (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => mem_valuation_set_iff_val_eq.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N k j hj a ha
      rw [weighted_sum_single_nonzero 1 k h0 hk ho]
      simp) hP

theorem evaluation_with_finite_weight_transfer (hS : witt_coeff_valuation_pattern) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m + 1} {valuation_maximal_ideal_adjoin : ℝ}
    (hP : P' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) valuation_maximal_ideal_adjoin) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => m + 1) (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N) P' ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω' valuation_maximal_ideal_adjoin :=
  evaluation_preserves_valuation_global_witt_vector_filtration_2 ω' _ (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N) (fun k j hj => mem_closed_sublevel_iff.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m N k j hj a ha
    exact le_of_eq (weighted_sum_single_nonzero ω' k h0 hk ho)) hP
end liouville_type_bound

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem module_membership_shift (hL : witt_coeff_support_property) (hR : wittr_vector_coefficient_support)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1)
    (ω : index_type_injections N q d × Fin d → ℝ) (kronecker_delta_index : ℝ) (wn : Fin N → ℝ) (special_element_condition_special_element_closure_congruence special_val h_weight valuation_maximal_ideal_adjoin : ℝ)
    (h0 : ω (index_type_injections.case_2 ρ, i) = kronecker_delta_index) (hn : ∀ k b, ω (index_type_injections.n ρ k b, i) = wn k)
    (hy : ∀ b j, ω (index_type_injections.y b j, i) = special_val)
    (hu : ∀ k, wn k ≤ special_element_condition_special_element_closure_congruence) (he : kronecker_delta_index + special_val ≤ special_element_condition_special_element_closure_congruence) (hWr : 0 ≤ special_element_condition_special_element_closure_congruence)
    (exists_orthogonal_nilpotent_element : ∀ l, h_weight ≤ (Fin.cases kronecker_delta_index wn : Fin (N + 1) → ℝ) l) (sieve_nonzero_cond : h_weight ≤ special_element_condition_special_element_closure_congruence)
    (hQ : iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (Fin.cases kronecker_delta_index wn : Fin (N + 1) → ℝ) valuation_maximal_ideal_adjoin) :
    define_witt_vector_sum_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω
        (valuation_maximal_ideal_adjoin + (special_element_condition_special_element_closure_congruence - h_weight)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := evaluation_preserves_valuation_global_witt_vector_filtration_2 ω _ (witt_vector_construction p N q d t i ρ a)
    (coefficient_membership_basic N q d t hL i ρ a ω kronecker_delta_index wn h0 hn) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ)
  have hm : (monomial I 1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin.cases 0 (fun _ => special_element_condition_special_element_closure_congruence) : Fin (N + 1) → ℝ)
        (field_extension_degree p (Fin.cases 0 (fun _ => special_element_condition_special_element_closure_congruence) : Fin (N + 1) → ℝ) I) :=
    mem_closed_sublevel_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := evaluation_preserves_valuation_global_witt_vector_filtration_2 ω _ (mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a)
    (coeff_membership_with_bounds N q d t hL hR σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a ω special_element_condition_special_element_closure_congruence special_val hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine valuation_set_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2)
  have hI0 : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hlo : h_weight * field_extension_degree p 1 I ≤ field_extension_degree p (Fin.cases kronecker_delta_index wn : Fin (N + 1) → ℝ) I := by
    rw [← constant_weight_valuation_sum (fun _ => h_weight) h_weight I (fun _ _ => rfl)]
    exact weighted_sum_monotone_in_weights exists_orthogonal_nilpotent_element I
  have hhi : field_extension_degree p (Fin.cases 0 (fun _ => special_element_condition_special_element_closure_congruence) : Fin (N + 1) → ℝ) I ≤ special_element_condition_special_element_closure_congruence * field_extension_degree p 1 I := by
    rw [← constant_weight_valuation_sum (fun _ => special_element_condition_special_element_closure_congruence) special_element_condition_special_element_closure_congruence I (fun _ _ => rfl)]
    refine weighted_sum_monotone_in_weights (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def constructed_polynomial_element (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) :
    witt_poly_ring_type_witt_vector_filtration_2 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X (index_type_injections.case_2 ρ, i)) ^ cn ρ) *
    X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ₀, i)) ^ (p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W) *
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (X (index_type_injections.n' ρ₀, i)) ^ cubic_expansion_param N q d t *
    define_witt_vector_sum_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a P

theorem arithmetic_identity_for_exponents {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem weight_bound_of_constructed_element (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) (ω : index_type_injections N q d × Fin d → ℝ)
    (kronecker_delta_index wn closed_ball_in_X : ℝ) (h0 : ∀ ρ, ω (index_type_injections.case_2 ρ, i) = kronecker_delta_index) (hn : ω (index_type_injections.n' ρ₀, i) = wn)
    (ideal_restriction_norm_bound : define_witt_vector_sum_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ a P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω closed_ball_in_X)
    (hsum : ∑ ρ, cn ρ = scaled_product_param N q d t * cubic_expansion_param N q d t) :
    constructed_polynomial_element p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ₀ cn W a P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω
      (((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) - cn ρ₀ : ℝ) * kronecker_delta_index +
        ((p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W : ℕ) :
            ℝ) * (kronecker_delta_index / (p : ℝ) ^ squared_base_times_linear_param N q t) +
        cubic_expansion_param N q d t * wn + closed_ball_in_X) := by
  have h1 := product_in_valuation_set ω (Finset.univ.erase ρ₀)
    (fun ρ => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ, i)))
    cn (fun ρ => ω (index_type_injections.case_2 ρ, i)) (fun ρ _ => variable_in_weighted_set_height_and_lattice_definitions (squared_base_times_linear_param N q t) ω _)
  have h2 := monomial_power_in_weighted_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) ω
      (index_type_injections.case_2 ρ₀, i)
    (p ^ squared_base_times_linear_param N q t * (cn ρ₀ - cubic_expansion_param N q d t) - (squared_base_times_linear_param N q t + 1) * W)
  have h3 := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_weighted_set_height_and_lattice_definitions (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d)
      (squared_base_times_linear_param N q t) ω (index_type_injections.n' ρ₀, i)) (cubic_expansion_param N q d t)
  refine valuation_set_monotone_in_gamma (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2) h3) ideal_restriction_norm_bound)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((scaled_product_param N q d t * cubic_expansion_param N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section section_name_8
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem frobenius_twist_of_variable_witt_vector_filtration_2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι =>
             m + 1) ^ p ^ m := by
  rw [map_stab, aeval_X, teichmuller_coeff_zero_is_variable, Nat.add_sub_cancel]
  try rfl

theorem difference_in_ideal_membership (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_1, i)) -
             (∑ ρ, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.case_2 ρ, i))) ^
               scaled_product_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                   (X (index_type_injections.sc_nnreal, i)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have h := frobenius_constant_coeff_ideal_membership_holds N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inl 0))) i
      (grand_bound_counting_positive N q d t u)
  simpa [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem frobenius_n_difference_in_ideal (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.n' ρ, i)) -
             map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.case_2 ρ, i)) *
               map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.sc_nnreal, i)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have h := frobenius_constant_coeff_ideal_membership_holds N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inl ρ)) i
      (grand_bound_counting_positive N q d t u)
  simpa [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, map_sub, map_mul, rename_X, map_X] using h
end section_name_8

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2

import Proofs.reduction_valuation_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace local_height_difference

variable {A : masking_structure} {k : ℕ}

open Classical in
def defect_at_b (E : A.B.bounded_matrix_family k) (π : A.e7_structure) : ℝ :=
  if h : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k, E.matrix_family_local_compat π E' then
    ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (h.choose.atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1)))
  else 0

def local_contribution_at_prime (E : A.B.bounded_matrix_family k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.local_relation_at_prime P (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).sum_submodule (matrix_submodule_construction.lam E.z E.R))).toReal

def global_height_sum_at_prime (E : A.B.bounded_matrix_family k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.is_real_vector), local_contribution_at_prime E P j

theorem tower_step_preserves_membership (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_step_membership (fun v => (E.fin v).2) e e).2

theorem local_height_difference_unfold (E : A.B.bounded_matrix_family k) {π : A.e7_structure} (h : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k, E.matrix_family_local_compat π E') :
    defect_at_b E π = ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (h.choose.atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1))) := by
  rw [defect_at_b, dif_pos h]

theorem local_height_nonneg_local_height_difference (length : degree_bound_main_assembly.ring_hom_reduction_properties) (E : A.B.bounded_matrix_family k) (π : A.e7_structure) : 0 ≤ defect_at_b E π := by
  by_cases h : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k, E.matrix_family_local_compat π E'
  · rw [local_height_difference_unfold E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [defect_at_b, dif_neg h]

theorem global_height_sum_nonneg (E : A.B.bounded_matrix_family k) (P : Nat.Primes) : 0 ≤ global_height_sum_at_prime E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem height_sum_bounded_by_dim (length : degree_bound_main_assembly.ring_hom_reduction_properties) (E : A.B.bounded_matrix_family k) (P : Nat.Primes)
    (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)) : ∑ τ ∈ s, defect_at_b E ⟨P, τ⟩ ≤ A.dim * global_height_sum_at_prime E P := by
  classical
  set t := s.filter fun τ => ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res P).M k, E.matrix_family_local_compat ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, defect_at_b E ⟨P, τ⟩ = ∑ τ ∈ t, defect_at_b E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ kernel_nonzero => ?_).symm
    by_contra h
    exact kernel_nonzero (by rw [defect_at_b, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, h_tau0_nonneg⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.dim_ge_one) (global_height_sum_nonneg E P)
  have h₀ := (Finset.mem_filter.1 h_tau0_nonneg).2
  let E' : (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P) → matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res P).M k, E.matrix_family_local_compat ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.matrix_family_local_compat ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have reindex_valuation : ∀ τ ∈ t, defect_at_b E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map ((E' τ).atom_collection (j + 1)) - finite_strict_complete_distance.theta_log_map (E.atom_collection (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [local_height_difference_unfold E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl reindex_valuation, Finset.sum_comm, global_height_sum_at_prime, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem log_weighted_height_bound (indicator_nnreal_module_map_teichmuller : degree_bound_main_assembly.degree_lower_bound_with_prime_correction) (E : A.B.bounded_matrix_family k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, global_height_sum_at_prime E P * Real.log (P : ℕ) ≤
      2 * E.is_real_vector * (∑ v, A.D (E.z v) + 90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) := by
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hpos
  · simp [global_height_sum_at_prime, h0]
  have reindex_valuation : ∀ j ∈ Finset.range (2 * E.is_real_vector), ∑ P ∈ t, Real.log (P : ℕ) * local_contribution_at_prime E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.is_real_vector + 1 := by have := Finset.mem_range.1 hj; omega
    have low := indicator_nnreal_module_map_teichmuller A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (tower_step_preserves_membership E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold local_contribution_at_prime
    linarith
  calc ∑ P ∈ t, global_height_sum_at_prime E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.is_real_vector), ∑ P ∈ t, Real.log (P : ℕ) * local_contribution_at_prime E P j := by
        simp only [global_height_sum_at_prime, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.is_real_vector), (∑ v, A.D (E.z v) + 90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) :=
        Finset.sum_le_sum reindex_valuation
    _ = 2 * E.is_real_vector * (∑ v, A.D (E.z v) + 90 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem rank_equals_kR {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) : C.E.is_real_vector = k * R := by
  simp [matrix_step_function_data_structure.is_real_vector, C.range]

theorem unit_implies_valuation_condition {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (π : A.e7_structure)
    (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k) (hE : C.E.matrix_family_local_compat π E') (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (unit : ∀ v, IsUnit (π.2 s - (N v : witt_vector_over_Zp π.1))) : E'.bounded_prime_predicate (Pair.lift_zmod_equidistribution_approximation π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [matrix_step_function_data_structure.linear_combination_of_evaluations, hE.1 v, C.parameterized_level_map v, shear_update_and_product_bounds.negated_fin_embedding, Pair.lift_zmod_equidistribution_approximation, sub_eq_add_neg] using hu

end local_height_difference

open local_height_difference in
theorem module_main_result_bilinear_form_box_bounds (data : degree_bound_main_assembly.injective_mod_p_reduction) (length : degree_bound_main_assembly.ring_hom_reduction_properties) (fiber : degree_bound_main_assembly.reduction_measure_inequalities)
    (eval_mod_p_with_shift : degree_bound_main_assembly.pairing_normalize_second_component_2) (indicator_nnreal_module_map_teichmuller : degree_bound_main_assembly.degree_lower_bound_with_prime_correction) : local_height_difference := by
  intro A k R H N z C
  have rr : (C.E.is_real_vector : ℝ) = k * R := by exact_mod_cast rank_equals_kR C
  refine ⟨defect_at_b C.E, global_height_sum_at_prime C.E, ⟨local_height_nonneg_local_height_difference length C.E, height_sum_bounded_by_dim length C.E⟩,
    ⟨global_height_sum_nonneg C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (log_weighted_height_bound indicator_nnreal_module_map_teichmuller C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.scaled_ker_projection
    simp only [hz, C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, rr, error_term_bound_sieve_bilinear_intersection_axioms]
    have proj_second_component : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := unit_implies_valuation_condition C P hex.choose hex.choose_spec s unit
    rw [eval_mod_p_with_shift A C P hex.choose s hex.choose_spec inj off, local_height_difference_unfold C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

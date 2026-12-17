import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace elliptic_integral_height_bounds
variable {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem tower_step_preserves_membership (e : ℕ) : A.B.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem periodic_function_property (h₀ : E.twisted_all_steps_in_complement (0, 1)) : A.finite_step_range_condition (E.ef (0, 1)) := by
  rw [← E.step_identity_on_valid_points h₀]
  refine ⟨(E.range_of_bound_elements_finite.image (·.ef (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, E.bound_element_eval_nonzero_point _ h₀.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) _ _).1

theorem ratio_bound_at_origin (h₀ : E.twisted_all_steps_in_complement (0, 1)) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef (0, 1)) E.total_rank_sum :=
  E.step_identity_on_valid_points h₀ ▸ E.ratio_bound_at_origin h₀.1

theorem height_at_least_one_height_and_prime_bounds (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.degree_shifted_map v = 0 := by
    ext i j
    have : (E.degree_shifted_map v i j).natAbs ≤ matrix_max_abs_entry (E.degree_shifted_map v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.degree_shifted_map v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem two_r_times_five_phi_bound {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * entropy_bound_m (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_apply_27 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_apply_27
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [entropy_bound_m]
  push_cast at this ⊢
  linarith

theorem degree_sum_range_reindexing (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.degree_2 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.degree_2 (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end elliptic_integral_height_bounds

open elliptic_integral_height_bounds in
theorem global_height_sum_at_prime (matrix_reduction : prime_sum_degree_bound) (h_witness_22 : log_two_hr_nonneg_lemma) (h_intro_16 : d_equals_sum_over_steps) : elliptic_integral_height_bounds := by
  intro A k E h₀ s
  have hD := h_intro_16 A _ E.total_rank_sum (periodic_function_property E h₀) (ratio_bound_at_origin E h₀)
  have lhs : ∑ ℓ ∈ s, sum_to_real A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.total_rank_sum),
      ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ := by
    simp only [sum_to_real, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.depth_nonnegative (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · have last_component_3 : A.D (E.ef (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [last_component_3, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.total_rank_sum),
        ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1))) + A.degree_2 ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) +
            4 * entropy_bound_m (4 * E.total_rank_sum) := fun e he => by
      have step := matrix_reduction A E h₀ s e
      have error_term_def : entropy_bound_m (2 * e + 2) ≤ entropy_bound_m (4 * E.total_rank_sum) := scaled_c0_times_lambda_sq_is_monotone (by have := Finset.mem_range.1 he; omega)
      linarith
    have telescoping_valuation_bound : ∑ e ∈ Finset.range (2 * E.total_rank_sum), (A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1))) =
        A.dg.deg (E.atom_collection 0) - A.dg.deg (E.atom_collection (2 * E.total_rank_sum)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.total_rank_sum), A.degree_2 ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) =
        -A.D (E.ef (0, 1)) := by
      rw [degree_sum_range_reindexing, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, telescoping_valuation_bound, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have indicator_nnreal_module_map_teichmuller := h_witness_22 A E (2 * E.total_rank_sum) (by omega) hR
    rw [Finset.sum_neg_distrib] at indicator_nnreal_module_map_teichmuller
    have top := A.dg.nonpos _ (tower_step_preserves_membership E 0)
    have hH := height_at_least_one_height_and_prime_bounds E hR
    have error_term_def := two_r_times_five_phi_bound hR hH
    have nonvanishing_log_representation : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.total_rank_sum := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := mul_nonneg (by positivity) nonvanishing_log_representation
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

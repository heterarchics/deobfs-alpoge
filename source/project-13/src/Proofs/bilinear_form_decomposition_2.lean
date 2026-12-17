import Proofs.degree_defect_height_bound

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace bilinear_form_sum_decomposition
variable {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem tower_step_preserves_membership (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem pair_satisfies_property {q : A.F × A.F} (hq : E.twisted_all_steps_in_complement q) : A.finite_step_range_condition (E.ef q) := by
  rw [← E.step_identity_on_valid_points hq]
  refine ⟨(E.range_of_bound_elements_finite.image (·.ef q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, E.bound_element_eval_nonzero_point _ hq.1]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) _ _).1

theorem ratio_bound_at_origin {q : A.F × A.F} (hq : E.twisted_all_steps_in_complement q) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef q) E.total_rank_sum :=
  E.step_identity_on_valid_points hq ▸ E.ratio_bound_at_origin hq.1

theorem b_trivial_submodule_zero (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.prime_eval_at_point ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup ℓ).lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem b_top_submodule_zero_on_kernel (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.prime_subgroup ℓ).atom_2 n = 0) :
    A.B.prime_eval_at_point ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup ℓ).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem b_as_sum_of_steps (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) {n : A.X ℓ}
    (hn : (A.prime_subgroup ℓ).atom_2 n = 0) :
    (A.prime_subgroup ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.prime_eval_at_point ℓ (y.step i) n := by
  have hy' := bounded_iff.2 hy
  have integral : (A.prime_subgroup ℓ).b y n = ∫ c, A.B.prime_eval_at_point ℓ (y.step c) n := by
    simp only [(A.prime_subgroup ℓ).bilinear_form_integral_representation y (hy'.delta_bounded_finite_range one_pos) n hn, witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point,
        A.B.uniform_avg_eq]
  rw [integral, hy'.integral_discretization one_pos (fun S => A.B.prime_eval_at_point ℓ S n) (b_trivial_submodule_zero ℓ n) (b_top_submodule_zero_on_kernel ℓ hn)
      (mul_one _).ge]
  simp

theorem symmetric_sum_reindex (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem step_sum_identity {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (y.step (R - j)) = R + y.step_mean := by
  rw [← hy.F_image_has_zero_mean, A.top_val, mul_one, add_comm]

theorem double_sum_range_reindex (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem step_difference_sum_sq_identity {q : A.F × A.F} (hq : E.twisted_all_steps_in_complement q) :
    ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.log_cubed_bound (E.atom_collection j) - j * finite_strict_complete_distance.log_cubed_bound ((E.ef q).step (E.total_rank_sum - j))) =
      norm_from_origin (E.ef q) ^ 2 - E.total_rank_sum ^ 2 := by
  simp only [E.degree_as_sum_of_steps_step_submodule_rank_defects hq.1, E.step_identity_on_valid_points hq]
  rw [(ratio_bound_at_origin E hq).rep_norm_squared, A.top_val, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      double_sum_range_reindex,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem log_inequality_bound_padic_matrix_height_bounds_2 (R : ℕ) : (2 * R : ℕ) * (5 * entropy_bound_m (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : entropy_bound_m (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [entropy_bound_m, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end bilinear_form_sum_decomposition

open bilinear_form_sum_decomposition in
theorem main_composite_result_degree_bound_main_theorems (matrix_reduction_2 : telescoping_defect_inequality) (h_degree_bound_21 : stepwise_defect_bound) (h_intro_4 : d_equals_sum_over_steps) :
    bilinear_form_sum_decomposition := by
  intro A k E p 𝔓 hc hp hd
  have int := ratio_bound_at_origin E hp
  have fin := pair_satisfies_property E hp
  have step_diff_sq_id := step_difference_sum_sq_identity E hp
  have indicator_nnreal_module_map_teichmuller := A.dg.nonpos _ (tower_step_preserves_membership E 0)
  set y := E.ef ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.prime_eval_at_point ℓ (y.step ((E.total_rank_sum : ℝ) - j))
    ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.total_rank_sum), ((A.dg.deg (E.atom_collection (j + 1)) - A.dg.deg (E.atom_collection j)) +
      ht p * (finite_strict_complete_distance.log_cubed_bound (E.atom_collection j) - j * finite_strict_complete_distance.log_cubed_bound (y.step ((E.total_rank_sum : ℝ) - j))) + finite_strict_complete_distance.log_cubed_bound
          (y.step ((E.total_rank_sum : ℝ) - j)) * L -
      5 * entropy_bound_m (4 * E.total_rank_sum + 1)) ≤ ∑ j ∈ Finset.range (2 * E.total_rank_sum),
          (b j + A.degree_2 (y.step ((E.total_rank_sum : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [matrix_reduction_2 A E p 𝔓 j hc hp hd, h_degree_bound_21 A E p j hc hp hj,
        scaled_c0_times_lambda_sq_is_monotone (show 2 * j + 1 ≤ 4 * E.total_rank_sum + 1 by omega)]
  have existence_of_good_assignment : ∑ j ∈ Finset.range (2 * E.total_rank_sum), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.prime_subgroup ℓ).b y
      ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [b_as_sum_of_steps ℓ int ((A.prime_subgroup ℓ).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1, ← Finset.mul_sum,
      symmetric_sum_reindex _ fun a => A.B.prime_eval_at_point ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.total_rank_sum), A.degree_2 (y.step ((E.total_rank_sum : ℝ) - j)) = -A.D y := by
    rw [h_intro_4 A y E.total_rank_sum fin int, neg_neg, symmetric_sum_reindex _ fun a => A.degree_2 (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * entropy_bound_m _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.atom_collection j), step_diff_sq_id, step_sum_identity int, existence_of_good_assignment, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [log_inequality_bound_padic_matrix_height_bounds_2 E.total_rank_sum]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

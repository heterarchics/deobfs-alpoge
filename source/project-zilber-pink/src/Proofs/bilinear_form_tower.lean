import Proofs.degree_height_telescoping

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace bilinear_form_sum_decomposition
variable {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem tower_step_preserves_membership (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_step_membership (fun v => (E.fin v).2) e e).2

theorem field_element_property {q : A.F × A.F} (hq : E.bounded_prime_predicate q) : A.finite_step_range_condition (E.box_sum_over_finite_set q) := by
  rw [← E.step_id_on_valid hq]
  refine ⟨(E.divided_power_range_finite.image (·.box_sum_over_finite_set q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_of_eval_map_decomposition, E.div_pow_map_eq_map _ hq.1]
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (E.unit_step_membership (fun v => (E.fin v).2) _ _).1

theorem bound_at_infinity {q : A.F × A.F} (hq : E.bounded_prime_predicate q) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set q) E.is_real_vector :=
  E.step_id_on_valid hq ▸ E.bound_at_infinity hq.1

theorem b_trivial_submodule_zero (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.prime_eval_at_point ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq, (A.filter_add_step ℓ).lattice_map_bot_is_bot, ring_like_structure_on_relation.height_of_bot_is_zero n.pt.2]

theorem valuation_annihilator_element_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.filter_add_step ℓ).atom_2 n = 0) : A.B.prime_eval_at_point ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.height_of_full_pow (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq, (A.filter_add_step ℓ).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem b_decomposition_as_sum (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) {n : A.X ℓ} (hn : (A.filter_add_step ℓ).atom_2 n = 0) :
    (A.filter_add_step ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.prime_eval_at_point ℓ (y.step i) n := by
  have hy' := bounded_at_one_iff.2 hy
  have integral : (A.filter_add_step ℓ).b y n = ∫ c, A.B.prime_eval_at_point ℓ (y.step c) n := by
    simp only [(A.filter_add_step ℓ).b_as_integral_over_steps y (hy'.step_property_implies_finite_step_range one_pos) n hn, structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq]
  rw [integral, hy'.integral_equals_finite_sum one_pos (fun S => A.B.prime_eval_at_point ℓ S n) (b_trivial_submodule_zero ℓ n) (valuation_annihilator_element_zero ℓ hn) (mul_one _).ge]
  simp

theorem sum_Ioc_eq_range_shift (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem step_sum_identity {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (y.step (R - j)) = R + y.step_mean := by
  rw [← hy.eq_integral_step, A.lift_sum_formula, mul_one, add_comm]

theorem double_sum_weighted (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_step_identity {q : A.F × A.F} (hq : E.bounded_prime_predicate q) :
    ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E.atom_collection j) - j * finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set q).step (E.is_real_vector - j))) =
      p_adic_norm_formula (E.box_sum_over_finite_set q) ^ 2 - E.is_real_vector ^ 2 := by
  simp only [E.bound_as_sum_of_steps hq.1, E.step_id_on_valid hq]
  rw [(bound_at_infinity E hq).norm_sq_of_G_eq_j_times_v, A.lift_sum_formula, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, double_sum_weighted,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem real_inequality_bound_log_real_inequality_bounds (R : ℕ) : (2 * R : ℕ) * (5 * entropy_bound_m (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : entropy_bound_m (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [entropy_bound_m, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end bilinear_form_sum_decomposition

open bilinear_form_sum_decomposition in
theorem main_result_assembly_degree_bound_main_theorems (matrix_reduction : filtration_step_height_bounds) (h_degree_bound_47 : degree_drop_bound_degree_bound_main_theorems) (h_intro_16 : d_equals_sum_over_steps) : bilinear_form_sum_decomposition := by
  intro A k E p 𝔓 hc hp hd
  have int := bound_at_infinity E hp
  have fin := field_element_property E hp
  have step_diff_sq_id := sum_step_identity E hp
  have indicator_nnreal_module_map_teichmuller := A.dg.nonpos _ (tower_step_preserves_membership E 0)
  set y := E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.prime_eval_at_point ℓ (y.step ((E.is_real_vector : ℝ) - j))
    ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.is_real_vector), ((A.dg.deg (E.atom_collection (j + 1)) - A.dg.deg (E.atom_collection j)) +
      ht p * (finite_strict_complete_distance.theta_log_map (E.atom_collection j) - j * finite_strict_complete_distance.theta_log_map (y.step ((E.is_real_vector : ℝ) - j))) + finite_strict_complete_distance.theta_log_map (y.step ((E.is_real_vector : ℝ) - j)) * L -
      5 * entropy_bound_m (4 * E.is_real_vector + 1)) ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector), (b j + A.degree_2 (y.step ((E.is_real_vector : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [matrix_reduction A E p 𝔓 j hc hp hd, h_degree_bound_47 A E p j hc hp hj,
        entropy_bound_m_is_monotone (show 2 * j + 1 ≤ 4 * E.is_real_vector + 1 by omega)]
  have existence_of_good_assignment : ∑ j ∈ Finset.range (2 * E.is_real_vector), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.filter_add_step ℓ).b y
      ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [b_decomposition_as_sum ℓ int ((A.filter_add_step ℓ).g_lipschitz_and_bilinear_bound _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_range_shift _ fun a => A.B.prime_eval_at_point ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.is_real_vector), A.degree_2 (y.step ((E.is_real_vector : ℝ) - j)) = -A.D y := by
    rw [h_intro_16 A y E.is_real_vector fin int, neg_neg, sum_Ioc_eq_range_shift _ fun a => A.degree_2 (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * entropy_bound_m _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.atom_collection j), step_diff_sq_id, step_sum_identity int, existence_of_good_assignment, height, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [real_inequality_bound_log_real_inequality_bounds E.is_real_vector]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

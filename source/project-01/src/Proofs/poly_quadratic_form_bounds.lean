import Proofs.theta_abelian_heights_2
set_option autoImplicit false

namespace theta_abelian_variety_heights.Poly
open Module

structure proof_dependency_graph : Prop where
  main_theorem_duality : extended_data_nonempty
  implies_4 : complex_torus_lattice.galois_automorphisms_alg_closure
  den : sublevel_set_bound_property
  n_lt_T_bound : small_height_element_count_bound
  option_condition : sum_log_norm_bound_theta_abelian_variety_heights
  dual_main_result_2 : omega_property_condition
  height_conductor_dtau_implies_conclusion : height_monotonicity_condition
  finiteness_transfer_condition_holds : finiteness_transfer_condition
  num : growth_rate_inequalities_theta_abelian_variety_heights
  can : height_function_property
  homogeneous_independent_count_bound : property_with_bound
  reg : auxiliary_adjoin_property

variable (o : proof_dependency_graph)
include o

theorem poly_bound_threshold_element_result : poly_bound_threshold_element_poly_main_theorems_and_height_properties_2 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.main_theorem_duality K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have real_combined_power_bound := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have degree_triple : cons_bit A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [cons_bit, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left real_combined_power_bound 3))
    (Nat.mul_le_mul_left _ real_combined_power_bound)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have index_three : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.option_condition K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 degree_triple) (by positivity))
  have F := o.dual_main_result_2 K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have primrec_snd_unpair : a * t ≤ a * (a * t) := by nlinarith
  have witt_vector_generator_root_height_bounds_3_2 : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have h_snd_bound : a ≤ a * (a * t) := by nlinarith
  exact (o.height_conductor_dtau_implies_conclusion K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem poly_bound_single_element_result : poly_bound_single_element_poly_main_theorems_and_height_properties_2 := fun K _ A m c g P G => poly_bound_threshold_element_result o K A m c g _ <|
  o.finiteness_transfer_condition_holds K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.callahan_height P))) G

theorem exponential_sum_implies_main (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A) (m) (c : cover_data_theta_abelian_variety_heights (K := K) A m) : gowers_sphere_energy_bounds c.conductor_sum :=
  (o.main_theorem_duality K A m c).elim fun s => (o.can K A m c s).1

theorem bounded_by_implies_exp_dominance : exp_dominance_condition := fun K _ A m c => by
  have q := (exponential_sum_implies_main o K A m c).2
  obtain ⟨u, v⟩ := o.homogeneous_independent_count_bound _ c.callahan_height _ q (o.n_lt_T_bound o.implies_4 K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem poly_bound_linear_independence_holds_poly_main_theorems_and_height_properties : poly_bound_linear_independence_poly_main_theorems_and_height_properties_2 := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.callahan_height _ r P (exponential_sum_implies_main o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (bounded_by_implies_exp_dominance o K A m c).1 l
  exact ⟨u, fun g G => (o.height_conductor_dtau_implies_conclusion K A _ _).1 b (poly_bound_threshold_element_result o K A m c g t
    (o.finiteness_transfer_condition_holds K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end theta_abelian_variety_heights.Poly

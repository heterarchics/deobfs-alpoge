import Proofs.germ_weight_complexity

namespace bounded_height_framework.V.height_bound_roth_theorem.germ_weight_and_complexity_bounds
open diophantine_approximation_height_bounds (sub_fin_succ)

private theorem nat_le_two_pow_algebraic_independence_bounding (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem sum_of_counting_terms_bound {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (ev_join_meet_defect N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (ev_join_meet_defect N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [ev_join_meet_defect, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem log2_le_level {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem log_product_exponential_bound {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((ev_join_meet_defect 1 S ^ n * ev_join_meet_defect (ev_join_meet_defect 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (ev_join_meet_defect (ev_join_meet_defect 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := sum_of_counting_terms_bound (N := 1) (n := 0) le_rfl hS
  have h2 := sum_of_counting_terms_bound h1 hS
  have h3 := sum_of_counting_terms_bound h1 hS'
  generalize ev_join_meet_defect (ev_join_meet_defect 1 S) S' = N₃ at h3
  generalize ev_join_meet_defect (ev_join_meet_defect 1 S) S = N₂ at h2
  generalize ev_join_meet_defect 1 S = N₁ at h1
  have boolean_component_weight := nat_le_two_pow_algebraic_independence_bounding W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 boolean_component_weight hy'
  have hv1 : 1 ≤ v := hW.trans boolean_component_weight
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans boolean_component_weight))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := log2_le_level (N₁ ^ n * N₃).pos h4
  have q_times_H1_times_exp_le_H1_pi := log2_le_level N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have H1_pi_plus_terms_le_exp_T : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 H1_pi_plus_terms_le_exp_T
  generalize 2 * v ^ 4 = p' at q_times_H1_times_exp_le_H1_pi H1_pi_plus_terms_le_exp_T
  generalize 2 ^ y = Y at H1_pi_plus_terms_le_exp_T
  have cp_log_q_times_H1_pi_le_q_times : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast H1_pi_plus_terms_le_exp_T
  linarith

private theorem iterated_function_growth_step (g : ℕ) : 4 * threshold_power (g + 1) 4 ≤ threshold_power g 5 := by
  have : threshold_power (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [tower_succ_step_height_bound_roth_theorem g 4, threshold_power, threshold_power] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem iterate_monotone_exponent {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * threshold_power a 5 ≤ 2 ^ threshold_power g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (nat_le_two_pow_algebraic_independence_bounding _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have exponential_size_bound := nat_le_two_pow_algebraic_independence_bounding (g + 2)
    have product_le_exponential : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 product_le_exponential
    generalize 2 ^ (g + 2) = v at exponential_size_bound
    nlinarith [Nat.mul_le_mul product_le_exponential exponential_size_bound, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ threshold_power g 3 := by
    rw [threshold_power, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem count_scaled {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (nat_le_two_pow_algebraic_independence_bounding _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (nat_le_two_pow_algebraic_independence_bounding c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem existence_of_archimedean_height_witnesses {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, parameter_constraints_germ_weight_and_complexity_bounds g j (2 ^ threshold_power g 5 + x) (sub_fin_succ 3 (threshold_power g 3)) (sub_fin_succ 4 (threshold_power g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := iterate_monotone_exponent ha
  have c1 := iterated_function_growth_step g
  have c2 := binom_a_lt_k (a := a) (show 0 < 5 by norm_num)
  have matrix_divisibility_implies_subspace_preservation : threshold_power (g + 1) 5 ≤ threshold_power a 5 := tower_monotone_base 5 hga
  have four_element_fin_vector : threshold_power (g + 1) 4 ≤ threshold_power (g + 1) 5 := function_monotone_in_k _ (by norm_num)
  have shifted_cl_index : threshold_power (g + 1) 3 ≤ threshold_power (g + 1) 4 := function_monotone_in_k _ (by norm_num)
  have main_result_134 : threshold_power (g + 1) 2 ≤ threshold_power (g + 1) 3 := function_monotone_in_k _ (by norm_num)
  have main_classification_result := binom_a_lt_k (a := g + 1) (show 0 < 2 by norm_num)
  have secondary_classification_result : threshold_power a 3 ≤ threshold_power a 5 := function_monotone_in_k _ (by norm_num)
  have combined_symplectic_specialization_result : threshold_power g 2 ≤ threshold_power (g + 1) 2 := tower_monotone_base 2 (Nat.le_succ g)
  have weight_bound_via_dp_holds : 2 * threshold_power g 3 ≤ threshold_power g 4 := binom_double_le_succ g 3
  have parameter_growth_conditions_hold := binom_a_lt_k (a := g) (show 0 < 3 by norm_num)
  have h_pow_le_8 : (g + 2) * (2 * g + 5) ≤ threshold_power g 2 := by
    rw [threshold_power, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ c, sub_fin_succ 3 c = size (2 ^ c) := fun _ => rfl
  have symplectic_action_implies_matrix_en : ∀ c, sub_fin_succ 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (threshold_power g 5) ≤ 2 ^ (2 ^ threshold_power g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have im_lower_bound_relaxation : 2 ^ threshold_power g 3 + 1 ≤ 2 ^ threshold_power g 4 := Nat.pow_lt_pow_right one_lt_two (show threshold_power g 3 < threshold_power g 4 by omega)
  rw [bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en]
  generalize 2 ^ threshold_power g 3 = p at hl im_lower_bound_relaxation
  generalize 2 ^ threshold_power g 4 = p' at im_lower_bound_relaxation
  refine ⟨a, _, _, rfl, hga, rfl, size_monotone_inductive_step_arithmetic (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (count_scaled h h_pow_le_8).trans ((size_monotone_inductive_step_arithmetic (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have exponential_size_bound := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have product_le_exponential := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have exponential_size_bound : g + 1 ≤ size (g + 1 + threshold_power (g + 1) 3) := (Nat.le_add_right _ _).trans (L_le_size_L _)
    have product_le_exponential : size (g + 1 + threshold_power (g + 1) 3 + 1) ≤ size (threshold_power g 5) := size_monotone_inductive_step_arithmetic (by omega)
    rw [hsq] at product_le_exponential
    rw [pow_add]
    change _ ≤ size (threshold_power g 5) * 2 ^ x
    generalize size (g + 1 + threshold_power (g + 1) 3) = S at exponential_size_bound product_le_exponential
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ exponential_size_bound))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ product_le_exponential
  · have exponential_size_bound := L_le_size_L p
    have product_le_exponential : size (p + 1) ≤ size p' := size_monotone_inductive_step_arithmetic im_lower_bound_relaxation
    rw [hsq] at product_le_exponential
    exact log_product_exponential_bound (W := size p) (by omega) (size_monotone_inductive_step_arithmetic (by omega)) (size_monotone_inductive_step_arithmetic (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end bounded_height_framework.V.height_bound_roth_theorem.germ_weight_and_complexity_bounds

module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
import Proofs.quadratic_form_distance_bounds
import Proofs.weighted_integral_cone
import Proofs.normed_cone_structure
import Proofs.probabilistic_independence_bounds_4
import Proofs.uniform_random_var_equiv
import Proofs.independent_family_props
import Proofs.kernel_equivariance_local

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

namespace power_bounds_and_independence

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem dist_sq_expansion_normed_cone_structure (x y : w.A.M.F) : dist x y ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - 2 * inner_product_form x y := by
  unfold inner_product_form
  ring

theorem power_growth_bound_power_bounds_and_independence (sc : sieve_parameter_context) (hT : sieve_condition sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have eval_sum_result : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := eval_sum_result.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le analytic_approx hr

theorem negative_power_bound_power_bounds_and_independence (sc : sieve_parameter_context) (hT : sieve_condition sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (power_growth_bound_power_bounds_and_independence sc hT (by norm_num) hc) (Real.rpow_nonneg valuation_subring_integral.le _)

theorem e_times_T_bound (sc : sieve_parameter_context) (hT : sieve_condition sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 valuation_subring_integral.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one valuation_subring_integral.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)

theorem power_division_identity_power_bounds_and_independence (sc : sieve_parameter_context) (hT : sieve_condition sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]
  norm_num

theorem small_power_bound (sc : sieve_parameter_context) (hT : sieve_condition sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := power_growth_bound_power_bounds_and_independence sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem pair_independence_from_joint {W : product_finite_type → ZMod Q'} {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q}
    (h : uniform_random_variable fun o => (W o, (B o, X o))) :
    uniform_random_variable W ∧ uniform_random_variable B ∧ uniform_random_variable X ∧ uniform_random_variable (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : uniform_random_variable (shifted_pair B X) := uniform_random_variable.snd (E := W) (E' := shifted_pair B X) h
  exact ⟨uniform_random_variable.fst_2 (E := W) (E' := shifted_pair B X) h, uniform_random_variable.fst_2 hBX, uniform_random_variable.snd hBX, hBX,
    uniform_random_variable.indep_2 (E := W) (E' := shifted_pair B X) h, (uniform_random_variable.indep_2 hBX).symm⟩

theorem linear_combination_independence {W : product_finite_type → ZMod Q'} {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q}
    (h : uniform_random_variable fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    uniform_random_variable (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := pair_independence_from_joint h
  have hs := Indep.rel_update hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end power_bounds_and_independence

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_bound_with_modular_construction (h_sum_le_tower : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (analytic_tangent_kernel_series : w.field_sieve_data sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (log_q_bound_6 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_approximation_conditions_2 : w.field_sieve_data sc Q' a)
    {ζ : structure_with_cell_distance_bound w sc q a} (hζ : approximation_structure_zmod_equidistribution_main ζ) {W : product_finite_type → ZMod Q'} {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q}
    (proper_analytic_action_15 : uniform_random_variable fun o => (W o, (B o, X o))) :
    dist (h_approximation_conditions_2.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (analytic_tangent_kernel_series.Y B) ^ 2 ≤
      dist (torsion_character_quotient_representation.Y (fun o => B o + ((X o).val : ZMod Q))) (analytic_tangent_kernel_series.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := power_bounds_and_independence.pair_independence_from_joint proper_analytic_action_15
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, bounded_analytic⟩ := power_bounds_and_independence.linear_combination_independence proper_analytic_action_15
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV bounded_analytic
  simp only [← add_assoc] at hV bounded_analytic
  have hS : uniform_random_variable fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.rel_update hB (uniform_random_variable.indep_2 hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with h_eval_2
  set S := fun o => B o + ((X o).val : ZMod Q) with h_s_def_2
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hF
  have h0 : inner_product_form (h_approximation_conditions_2.Y V) (analytic_tangent_kernel_series.Y B) = 0 :=
    inner_indep_families_zero bounded_analytic (zero_implies_vanishing_under_hypothesis w.A.prod (h_approximation_conditions_2.mean V hV)) (h_approximation_conditions_2.fix V hV) (analytic_tangent_kernel_series.fix B hB)
  have hn1 := abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w h_approximation_conditions_2 hV)
  have hn2 := abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w torsion_character_quotient_representation hS)
  have nonvanishing_log_representation : Real.log Q ≤ sc.T / 2 := pair_second_component.trans (power_bounds_and_independence.small_power_bound sc hT)
  have h_approx_cond_14 : shift_label B (lift_vec_to_O X) = S := by
    funext o
    simp [shift_label, lift_vec_to_O, h_s_def_2]
  have hc := ζ.cell Q hQ nonvanishing_log_representation torsion_character_quotient_representation B X hBX
  rw [h_approx_cond_14] at hc
  have h_zeta_pow_2 : is_nonpositive_on_special_set (ζ.Y X) := zero_implies_vanishing_under_hypothesis w.A.prod (ζ.mean X hX)
  have H_product_rule := (pythagorean_indep_families (Z := X) (Z' := B) hXB h_zeta_pow_2 (x' := 0) (fun p _ => by simp)
    (by rwa [op_zero_right]) (ζ.fix X hX) (fixed_set_of_cocycle_nonempty_closed X).1.zero (W_Z_satisfies_predicate hB.1) (analytic_tangent_kernel_series.fix B hB)).2.1
  rw [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at H_product_rule
  have hsup := additive_pairing (analytic_tangent_kernel_series.Y B) (torsion_character_quotient_representation.Y S) F
  have hlip := inner_lipschitz_in_second_arg (analytic_tangent_kernel_series.Y B) (torsion_character_quotient_representation.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := norm_nonneg_normed_cone_structure_3 (analytic_tangent_kernel_series.Y B)
  have poly_ineq := distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT analytic_tangent_kernel_series hB
  have hg : norm_from_origin (analytic_tangent_kernel_series.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := power_bounds_and_independence.power_growth_bound_power_bounds_and_independence sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (norm_from_origin (analytic_tangent_kernel_series.Y B) - 1)]
  have hd : norm_from_origin (analytic_tangent_kernel_series.Y B) * dist (torsion_character_quotient_representation.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc norm_from_origin (analytic_tangent_kernel_series.Y B) * dist (torsion_character_quotient_representation.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ norm_from_origin (analytic_tangent_kernel_series.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := inner_symm_normed_cone_structure (analytic_tangent_kernel_series.Y B) (ζ.Y X ⊞₂ F)
  have c2 := inner_symm_normed_cone_structure (analytic_tangent_kernel_series.Y B) F
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure (torsion_character_quotient_representation.Y S) (analytic_tangent_kernel_series.Y B)
  have he := power_bounds_and_independence.e_times_T_bound sc hT
  have hr := power_bounds_and_independence.power_division_identity_power_bounds_and_independence sc hT
  have hm := power_bounds_and_independence.negative_power_bound_power_bounds_and_independence sc hT (c := 206) (by norm_num)
  rw [power_bounds_and_independence.dist_sq_expansion_normed_cone_structure, power_bounds_and_independence.dist_sq_expansion_normed_cone_structure, h0]
  nlinarith

theorem dist_bound_via_zeta (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (log_q_bound_6 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : sieve_condition sc) (analytic_tangent_kernel_series : w.field_sieve_data sc Q g) (h_approximation_conditions_2 : w.field_sieve_data sc Q' a) {ζ : structure_with_cell_distance_bound w sc q a}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) {W : product_finite_type → ZMod Q'} {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q}
    (proper_analytic_action_15 : uniform_random_variable fun o => (W o, (B o, X o))) :
    dist (h_approximation_conditions_2.Y (fun o => W o + ((X o).val : ZMod Q'))) (analytic_tangent_kernel_series.Y B) ^ 2 ≤
      dist (ζ.Y X) (analytic_tangent_kernel_series.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := power_bounds_and_independence.pair_independence_from_joint proper_analytic_action_15
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, bounded_analytic⟩ := power_bounds_and_independence.linear_combination_independence proper_analytic_action_15 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV bounded_analytic
  set V := fun o => W o + ((X o).val : ZMod Q') with h_eval_2
  have h0 : inner_product_form (h_approximation_conditions_2.Y V) (analytic_tangent_kernel_series.Y B) = 0 :=
    inner_indep_families_zero bounded_analytic (zero_implies_vanishing_under_hypothesis w.A.prod (h_approximation_conditions_2.mean V hV)) (h_approximation_conditions_2.fix V hV) (analytic_tangent_kernel_series.fix B hB)
  have h1 : inner_product_form (ζ.Y X) (analytic_tangent_kernel_series.Y B) = 0 :=
    inner_indep_families_zero hXB (zero_implies_vanishing_under_hypothesis w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (analytic_tangent_kernel_series.fix B hB)
  have hn1 := abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w h_approximation_conditions_2 hV)
  have hn2 := abs_le.mp (hζ.sq_norm_eq_integral_sq X hX)
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := power_bounds_and_independence.power_growth_bound_power_bounds_and_independence sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right house_one_le_one_house_function_and_theta_polynomials valuation_subring_integral.le
  have he := power_bounds_and_independence.e_times_T_bound sc hT
  have hr := power_bounds_and_independence.power_division_identity_power_bounds_and_independence sc hT
  have hm := power_bounds_and_independence.negative_power_bound_power_bounds_and_independence sc hT (c := 101) (by norm_num)
  rw [power_bounds_and_independence.dist_sq_expansion_normed_cone_structure, power_bounds_and_independence.dist_sq_expansion_normed_cone_structure, h0, h1]
  nlinarith

end spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

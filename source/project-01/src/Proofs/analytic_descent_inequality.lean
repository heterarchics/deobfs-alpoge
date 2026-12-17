import Proofs.sieve_bilinear_implication_chain
import Proofs.master_conjunction_placeholder
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField

private theorem weighted_sum_bound_main_estimates_and_descent_2 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    measure_minkowski_constructions.top_val n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold measure_minkowski_constructions.top_val
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem filtered_prime_card_bound (h_intro_43 : prime_splitting_finiteness) {A : masking_structure} (W : Finset A.homogeneous_prime_annihilator)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.homogeneous_prime_annihilator) : Set A.homogeneous_prime_annihilator).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.homogeneous_prime_annihilator) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_intro_43 A.F).1 q _
  unfold masking_structure.dim
  exact_mod_cast key

private theorem exponential_decay_bound_main_estimates_and_descent {t J : ℝ} (left_kernel_of_one_minus_eps : 100 ≤ J) (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_pos_2 : 0 < J := by linarith
  have h_inv_nonneg : 0 ≤ J⁻¹ := inv_nonneg.2 h_pos_2.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) left_kernel_of_one_minus_eps
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le exp_nilpotent_intertiner 10
  have phi_preserves_sum_condition : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have bounded_rational_projection_from_linear_map : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem power_inequality_J {J : ℝ} (left_kernel_of_one_minus_eps : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_pos_2 : 0 < J := by linarith
  have witness_not_subset : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_pos_2.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_pos_2]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_pos_2 5]

private theorem elementary_log_bound {t U n : ℝ} (hU : 100 ≤ U) (ten_n_le_u : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have u_pos_at_places : 0 < U := by linarith
  have extension_defect : 1 ≤ U := by linarith
  have flat_subproperty_from_valuation_separation : 1 ≤ t := (one_le_pow₀ extension_defect).trans hUt
  have h_t_pos : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨u_pos_at_places.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extension_defect (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_t_pos (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_t_pos (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have phi_preserves_sum_condition : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ u_pos_at_places.le hsq h_t_pos (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have h_four_le_pow : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extension_defect (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos u_pos_at_places 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_four_le_pow (by positivity)
      _ = U ^ 60 := by ring
  have bounded_rational_projection_from_linear_map : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_t_pos (by positivity)]
    linarith
  have bounded_height_and_index_main_implication : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem admissible_D_bound {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (ten_n_le_u : 10 * n ≤ U) (hUt : U ≤ t)
    (h_nonneg_expression : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (left_kernel_of_one_minus_eps : 0 ≤ J) (hV : 1 ≤ V) (norm_nonneg_z : 0 ≤ z)
    (h_mem_u : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have u_pos_at_places : 0 < U := by linarith
  have flat_subproperty_from_valuation_separation : 1 ≤ t := by linarith
  have h_t_pos : 0 < t := by linarith
  have h_mul_le_mul_6 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have left_kernel_of_one_minus_eps : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_log_height_nonneg_4 : 0 ≤ X := by positivity
  have log_height_nonneg_5 : 0 ≤ X / U ^ 3 := by positivity
  have half_pow_sq : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_t_pos.le).2 (by linarith)
  have h_factorial_ne_zero_2 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 half_pow_sq
    linarith
  have h_linear_inequality : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_nonneg_expression (by positivity)) h_mem_u norm_nonneg_z (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have scaled_lambda_le_2 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ u_pos_at_places.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)
  have h_ratio_bound_4 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_log_height_nonneg_4 (by positivity) scaled_lambda_le_2
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_linear_inequality) h_factorial_ne_zero_2
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem condition_l_main_result : condition_l_proposition := by
  classical
  intro h_intro_43 h_intro_146 diophantine_approximation_property_main_result A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z morphism_evaluation_at_points
  dsimp only [derived_object, auxiliary_structure_sieve_bilinear_intersection_axioms.h, auxiliary_structure_sieve_bilinear_intersection_axioms.ε]
  obtain ⟨-, -, exp_nilpotent_intertiner, ⟨dioph_component, -, -⟩, -, -, -, -, -, -, -, -⟩ := diophantine_approximation_property_main_result hpre
  obtain ⟨hzt, -, h_mem_u⟩ := (h_intro_146 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_q_ge_100, -, n_lt_q, h_vol_lower_bound, hUt⟩ := hpre.par.q_lower_bound
  have h_pow_le_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans dioph_component
  have ten_n_le_u : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) n_lt_q
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_pow_le_2
  have prime_le_pb : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have lower_bound_u : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extension_defect : (1 : ℝ) ≤ U := by linarith
  have h_ten_n_le_u : 10 * (n : ℝ) ≤ U := by exact_mod_cast ten_n_le_u
  have u_le_t : (U : ℝ) ≤ t := (le_self_pow₀ extension_defect (by norm_num)).trans hUt
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := by linarith
  have hKW : E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 ≠ 0 := by unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates; omega
  have htJ : t ≤ J := (le_self_pow₀ flat_subproperty_from_valuation_separation hKW).trans hpre.par.level.2.1
  have h_hundred_le_j : (100 : ℝ) ≤ J := by linarith
  have h_pos_2 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have derivation_valuation_transfer_from_hypotheses : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ flat_subproperty_from_valuation_separation
  have z_in_sizes : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, evaluate_at_onepoint, h_mem_filter_8, -, hD, h_mem_6⟩ := E.homogeneous_eval_membership_relation.combined_approximation_property_holds.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.sigma_tendsto_at_top (fun _ => ⟨z_in_sizes, E.all_axioms_conjunction_holds.2.1 Z _ 0 morphism_evaluation_at_points ()⟩) (Real.rpow_nonneg h_pos_2.le _) derivation_valuation_transfer_from_hypotheses hst
  obtain ⟨box_witness_2, box_witness, hD'⟩ := S.f_is_additive.box.ext y₀ _ evaluate_at_onepoint h_mem_filter_8
  have is_homogeneous_5 : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.filter_from_extension y₀, _, ⟨box_witness_2, box_witness, hD'.trans ?_⟩, ?_⟩
  · rw [is_homogeneous_5]
    have norm_nonneg_z : 0 ≤ z := (sq_nonneg t).trans hzt
    have top_val_eq : ∑ α : Unit, measure_minkowski_constructions.top_val n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := weighted_sum_bound_main_estimates_and_descent_2 S₀.kappa_nonneg (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 norm_nonneg_z
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (admissible_D_bound lower_bound_u h_ten_n_le_u u_le_t S₀.kappa_nonneg
      (hpre.num.sum_lo_sq_times.2.1.trans hpre.num.sum_lo_sq_times.2.2.2) h_pos_2.le hV1 norm_nonneg_z h_mem_u top_val_eq)
  · obtain ⟨B, card_b_le_g, hB⟩ := h_mem_6
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP theta_in_nonunits => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.dim_ge_one
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filtered_prime_card_bound h_intro_43 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right card_b_le_g hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (power_inequality_J (by linarith)) hdim
    · unfold matrix_nonsingularity_mod_p matrix_submodule_retraction
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_not_in_b : P.1 ∉ B := fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
      have good_poly_approx : E.good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exponential_decay_bound_main_estimates_and_descent h_hundred_le_j exp_nilpotent_intertiner)⟩
      have h1 : dist (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_not_in_b H good_poly_approx
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (a x : ℝ) :=
        S₀.of_target P.1 hP₀ H a hH.1
      have existence_special_eigenvector : S.scaled_y0 (fun _ _ => (1 : A.computable_with_exp_bound)) a P H = S₀.ζ' P.1 H a := by
        have h_matrix_def : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.computable_with_exp_bound)) = 1 := by
          ext
          simp
        rw [algebraic_cocycle_data.scaled_y0, h_matrix_def, (S.cont P hP).construct_jacket_instance.base H a hH.1, hpre.above.zeta]
      rw [masking_structure.map_commutes_with_B_embedding, existence_special_eigenvector, is_homogeneous_5]
      have h_coeff_eq_13 : dist (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.teichmuller_lift_zero_teichmuller_lift_aggregation ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.teichmuller_lift_zero_teichmuller_lift_aggregation.2
      have l_pos : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (elementary_log_bound lower_bound_u h_ten_n_le_u hUt) l_pos
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_coeff_eq_13, h2, hX, key, e, e', h3]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

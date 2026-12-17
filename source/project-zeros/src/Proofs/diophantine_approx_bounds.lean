module

public import Proofs.automorphism_energy
public import Proofs.height_function_structure
public import Proofs.ball_truncation_lattice
public import Proofs.normed_cone_structure
public import Proofs.approximation_map_existence_3
public import Proofs.approximation_distance_bound_3
public import Proofs.cone_module_bounds
public import Proofs.field_sieve_approximation
public import Proofs.jacobian_transfer_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem ceiling_power_exp_inequality {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have from_membership : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have e2_intertwining : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have h_pos_denom := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with boolean_component_weight
  have cons_le_sum_pairs : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [boolean_component_weight]
    field_simp
  have coeff_ne_zero_2 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [boolean_component_weight, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have h_val_lt_one_4 : v ^ k ≤ u ^ 8 := by
    by_cases h_pow_le_pow_48 : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ cons_le_sum_pairs hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at h_pow_le_pow_48
      have h_u_le_pow5 : u ≤ 5 := by nlinarith
      have hgk_component : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast h_u_le_pow5)
      have h_sub_ne_zero : 0 ≤ u ^ 2 - 9 := by nlinarith
      have valuation_increase : v ≤ u := by nlinarith [mul_nonneg cons_le_sum_pairs h_sub_ne_zero]
      exact (pow_le_pow_left₀ cons_le_sum_pairs valuation_increase k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h_exp_bound_26 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have v_pow_nonneg : 0 ≤ v ^ k := pow_nonneg cons_le_sum_pairs k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have eta_in_interval : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem diophantine_approximation_main_sieve_independence_approximation {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (norm_inv_two_complex_le_one : 2 ≤ c) :
    approximable_within_error w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.sieve_map_definition a q X) := by
  classical
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg valuation_subring_integral.le _
  have eta_in_interval : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨-, -, h_ae_nonsingular⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ h_ae_nonsingular (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc ha hq hX P hP
  have trunc_error_bound : uniform_random_variable (fun o i => E i o) := by convert hE.1
  have hd : dist (w.residual_map P (R.sieve_map_definition a q X)) (w.omega_is_good.cone_module_from_family P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds.condition_monotone_in_epsilon w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.tau_positive_2]))
  obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop m (a i.2) := fun i => (h_main_implication_2 i.2).1
  have hnm := w.omega_is_good.cone_norm_bound P h7 hst (ϱ := 1) (fun i μ _ => (h_main_implication_2 i.2).2.2 0 μ) trunc_error_bound
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := approximation_distance_cardinality_bounds.card_q_auts_le_card_D (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_log_nonneg_31 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.scaled_component_has P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) log_witness_bound h_log_nonneg_31 (by positivity)) hm
  have hσ : norm_from_origin (w.omega_is_good.cone_module_from_family P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : subgaussian_moment_bound (w.omega_is_good.cone_module_from_family P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.omega_is_good.equals_core_cone_construction P h7]
    exact additive_combinatorics_sieve.Field.field_galois_approximation.core_map_preserves_property_field_galois_approximation _ fun k => Cone.satisfies_approximation_property (w.omega_is_good.sys P h7) hst trunc_error_bound k
  set x := w.omega_is_good.cone_module_from_family P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with h_a0_def
  have ball_image_subset : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, ball_image_subset]
    exact Real.sqrt_pos.2 valuation_subring_integral
  have from_membership : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.trunc_dist_sq_bound hσ ha0 from_membership
  rw [ball_image_subset, Real.sq_sqrt valuation_subring_integral.le, Real.sq_sqrt hu0, ← eta_in_interval] at h1
  have h2 := h1.trans (ceiling_power_exp_inequality hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.is_rat_trunc a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.is_rat_trunc a0)]
  set y := R.sieve_map_definition a q X with hy
  have analyticity_hyp : dist y (y.is_rat_trunc a0) = dist (w.residual_map P y) ((w.residual_map P y).is_rat_trunc a0) := by
    have h1 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a0 y
    have h2 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a0 (w.residual_map P y)
    rw [w.preserves_field_sieve_construction hSp] at h2
    have hsq : dist y (y.is_rat_trunc a0) ^ 2 = dist (w.residual_map P y) ((w.residual_map P y).is_rat_trunc a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.is_rat_trunc a0)
    have d2 := dist_nonneg (x := w.residual_map P y) (y := (w.residual_map P y).is_rat_trunc a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.is_rat_trunc a0) ((w.residual_map P y).is_rat_trunc a0) ≤ sc.e := by
    have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a0).dist_le_mul x (w.residual_map P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.residual_map P y)).trans_le hd)
  have equivariant_data : dist y (y.is_rat_trunc a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [analyticity_hyp]
    calc dist (w.residual_map P y) ((w.residual_map P y).is_rat_trunc a0)
        ≤ dist (w.residual_map P y) x + dist x (x.is_rat_trunc a0) + dist (x.is_rat_trunc a0) ((w.residual_map P y).is_rat_trunc a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.is_rat_trunc a0, trunc_satisfies_truncation_predicate a0 y, equivariant_data.trans ?_⟩
  rw [← eta_in_interval]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have find_greatest_le_six : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have h_succ_bound : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have z_sub_x_ne_zero : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_succ_bound he0.le
  have h_sub_ne_zero : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left find_greatest_le_six he0.le
  have eval_sum_result : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have h_sqrt_eq : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [h_sqrt_eq]
  linarith

theorem diophantine_approximation_from_local {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    approximable_within_error w.toExt (√sc.T) (sc.e * sc.T ^ 2) (kernel_quotient_path_construction w.W Z) := by
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg valuation_subring_integral.le _
  have eta_in_interval : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have term_odirzr := norm_sq_W_eq_H (W := w.W) one_point_weighted_sum_probabilistic_independence_bounds
  have hσ : norm_from_origin (kernel_quotient_path_construction w.W Z) ≤ √u := by
    have h2 : norm_from_origin (kernel_quotient_path_construction w.W Z) ^ 2 ≤ u := by rw [term_odirzr]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have ball_image_subset : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, ball_image_subset]
    exact Real.sqrt_pos.2 valuation_subring_integral
  have from_membership : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (satisfies_probabilistic_independence_bounds_6 (W := w.W) one_point_weighted_sum_probabilistic_independence_bounds).trunc_dist_sq_bound hσ ha0 from_membership
  rw [ball_image_subset, Real.sq_sqrt valuation_subring_integral.le, Real.sq_sqrt hu0, ← eta_in_interval] at h1
  have h2 := h1.trans (ceiling_power_exp_inequality hu3)
  have hd := dist_nonneg (x := kernel_quotient_path_construction w.W Z) (y := (kernel_quotient_path_construction w.W Z).is_rat_trunc a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← eta_in_interval]
    have pow_le_pow_base : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have reduction_coordinate_height_dichotomy : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have z_sub_x_ne_zero : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left pow_le_pow_base sc.chain_edge_lengths_positive.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(kernel_quotient_path_construction w.W Z).is_rat_trunc a, trunc_satisfies_truncation_predicate a _, ?_⟩
  nlinarith

theorem diophantine_approx_additive {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : approximable_within_error w.toExt ρ o y) (hz : approximable_within_error w.toExt ρ' o' z) :
    approximable_within_error w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', h_field_estimate_2, h_directed⟩ := hy
  obtain ⟨z', h_z_prime, h_extra_34⟩ := hz
  exact ⟨y' ⊞₂ z', h_field_estimate_2.box h_z_prime, (op_lipschitz y z y' z').trans (add_le_add h_directed h_extra_34)⟩

theorem diophantine_approx_scalar_mult {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : approximable_within_error w.toExt ρ o y) :
    approximable_within_error w.toExt ρ o (κ • y) := by
  obtain ⟨y', h_field_estimate_2, h_directed⟩ := hy
  have hm1 : top_val (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := h_field_estimate_2.ball_radius_nonneg_probabilistic_independence_bounds_3 hm1
  refine ⟨κ • y', (h_field_estimate_2.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [normed_smul_metric_space.dist_smul_nnreal]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation

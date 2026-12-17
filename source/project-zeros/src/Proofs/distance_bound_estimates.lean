module
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction
public import Proofs.field_element_sum
public import Proofs.rational_approx_covering
public import Proofs.weighted_integral_sum_bounds
public import Proofs.approx_homomorphism_bounds
public import Proofs.field_reduction_independence
public import Proofs.projection_contraction_props
public import Proofs.weighted_entropy_defs
public import Proofs.cone_cross_entropy_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L}

private theorem field_bound_nonneg {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.supported_by_K_only * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans moller_column_decomposition w.card_D_le_bound)) (by linarith)

private theorem field_bound_upper {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.supported_by_K_only * (√G + 1) ≤ 3000 * w.supported_by_K_only * G := by
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (by norm_num) (le_trans moller_column_decomposition w.card_D_le_bound)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb spec_map_comp_eq
  linarith

private theorem field_G_upper {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.supported_by_K_only * G := by
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := le_trans moller_column_decomposition w.card_D_le_bound
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_local_map {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_coefficient_data : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.basis_poly_term β) (infinite_place_coefficient_data c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ kernel_quotient_path_construction w.W Z) (J.Y X ⊞₂ kernel_quotient_path_construction w.W Z) ≤ 50 * sc.e := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := J.omega_is_valid
  have hX' : uniform_random_variable (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) :=
    (Indep.rel_update hX hXZ fun c => Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term β) q (infinite_place_coefficient_data c))).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W Z))
        (w.residual_map P (J.Y X) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, trunc_error_bound, h_indep_29, hE, h_k_exists_2⟩ := field_reduction_single w hX hXZ infinite_place_coefficient_data hκ hSp sc.n
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]
      push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h_diff_at_4 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_find_spec) moller_column_decomposition
      linarith only [h_find_spec, J.hat, h_diff_at_4]
    have span_eps_eq_span_h : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => lift_vec_to_O (w.basis_poly_term β) (X o)) := ⟨trunc_error_bound, by linarith⟩
    have exceptional_set_density : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o)))
        (fun o => lift_vec_to_O (w.basis_poly_term β) (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z) o)) := by
      refine ⟨(Indep.rel_update trunc_error_bound h_indep_29 fun c => Equiv.addRight (w.sieve_map_definition P sc.n (infinite_place_coefficient_data c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ exceptional_set_density
    have d₂ := h₂ _ span_eps_eq_span_h
    have hcone : w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂
        kernel_quotient_path_construction (w.A.res P) Z = w.omega_is_good.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) Z := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun c => w.sieve_map_definition P sc.n (infinite_place_coefficient_data c)) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) trunc_error_bound h_indep_29
      simpa only [one_smul] using this
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) (w.residual_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
        ≤ dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
            (w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) +
          dist (w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
            (w.residual_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (op_lipschitz _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have hF0 : (kernel_quotient_path_construction w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (field_bound_nonneg w moller_column_decomposition hsq) (field_bound_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_two_constructions {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) (J' : w.field_sieve_data sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : product_finite_type → vec_mod_q w.D q}
    {Y' : product_finite_type → vec_mod_q w.D q'} (hXY : uniform_random_variable (shifted_pair X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := J.omega_is_valid
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hX' : uniform_random_variable (w.elementary_row_map β X (w.twisted_module_map β Y')) :=
    (Indep.rel_update hX h_prob_indep fun c => Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term β) q (lift_vec_to_O (w.basis_poly_term β) c))).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.residual_map P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.residual_map P (J'.Y Y'))
        (w.residual_map P (J.Y X) ⊞₂ w.residual_map P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₃ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names Y' hY
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    have h_diff_at_4 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) h_find_spec) moller_column_decomposition
    obtain ⟨E, h_field_reduction, h_idempotent, hE, h_winding_integral, hsum⟩ := field_reduction_pair w (β := β) hXY hSp sc.n
    obtain ⟨trunc_error_bound, h_prob_bound_11, h_eisenstein_data⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_idempotent
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast; linarith only [h_find_spec, J.hat, h_diff_at_4]
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]; push_cast; linarith only [h_find_spec, J'.hat, h_diff_at_4]
    have h_eq_q : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ zero_character_bounded_denominator]; linarith
    have d₁ := h₁ (fun o => E o + h_field_reduction o)
      ⟨(Indep.rel_update h_prob_bound_11 h_eisenstein_data.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨trunc_error_bound, by linarith⟩
    have d₃ := h₃ h_field_reduction ⟨h_prob_bound_11, by linarith⟩
    have hcone : w.omega_is_good.parallel_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.parallel_set P sc.n a' h_field_reduction =
        w.omega_is_good.parallel_set P sc.n a E ⊞₂ w.omega_is_good.parallel_set P sc.n a' h_field_reduction := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_shift_invariance_cone_evaluation_decomposition (w.sys P h7) J.iterative_join J'.iterative_join 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_idempotent
      simpa using this
    calc dist (w.residual_map P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.residual_map P (J'.Y Y'))
          (w.residual_map P (J.Y X) ⊞₂ w.residual_map P (J'.Y Y'))
        ≤ dist (w.residual_map P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.residual_map P (J'.Y Y'))
            (w.omega_is_good.parallel_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.parallel_set P sc.n a' h_field_reduction) +
          dist (w.omega_is_good.parallel_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.parallel_set P sc.n a' h_field_reduction)
            (w.residual_map P (J.Y X) ⊞₂ w.residual_map P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (op_lipschitz _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (op_lipschitz _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have const_fn_bound : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) (J'.apply_satisfies Y' hY).step_mean
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (field_G_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_coefficient_data : Δ → 𝓞 L) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.basis_poly_term β) (infinite_place_coefficient_data c) ≤ τ₀ * q) :
    dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ kernel_quotient_path_construction w.W Z) (J.Y X ⊞₂ kernel_quotient_path_construction w.W Z) ≤
      50 * sc.e + 20 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := J.omega_is_valid
  have hX' : uniform_random_variable (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) :=
    (Indep.rel_update hX hXZ fun c => Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term β) q (infinite_place_coefficient_data c))).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_le_bound_2]
  have h_sqrt_nonneg : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX'
    have hn₂ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX
    have hd : dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ kernel_quotient_path_construction w.W Z) (J.Y X ⊞₂ kernel_quotient_path_construction w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (op_lipschitz _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm_from_origin _ + norm_from_origin _ ≤ _
      linarith
    have epsilon_minus_one_mem : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_binomial_expansion : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) epsilon_minus_one_mem
    have hs : √(sc.T / 4) ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_binomial_expansion, hε, hT])
    have h_matroid_closure_2 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_mul_le_26 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W Z))
        (w.residual_map P (J.Y X) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤
          2 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, trunc_error_bound, h_indep_29, hE, h_k_exists_2⟩ := field_reduction_single w hX hXZ infinite_place_coefficient_data hκ hSp sc.n
    obtain ⟨E'', h_inclusion_matrix⟩ := w.v_mod_p_reduction hSp (n := sc.n) hX'
    have integrality_iff_real_cast : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h_diff_at_4 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_find_spec) moller_column_decomposition
      linarith only [h_find_spec, J.hat, h_diff_at_4]
    have h_remaining_27 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_remaining_27] at h_k_exists_2
    have proper_analytic_data_20 : uniform_random_variable (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) :=
      (Indep.rel_update trunc_error_bound h_indep_29 fun c => Equiv.addRight (w.sieve_map_definition P sc.n (infinite_place_coefficient_data c))).1
    have d₁ := h₁ E'' ⟨h_inclusion_matrix.1, by linarith [h_inclusion_matrix.2]⟩
    have d₂ := h₂ E ⟨trunc_error_bound, by linarith⟩
    have hcone : w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂
        kernel_quotient_path_construction (w.A.res P) Z = w.omega_is_good.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) Z := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun c => w.sieve_map_definition P sc.n (infinite_place_coefficient_data c)) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) trunc_error_bound h_indep_29
      simpa only [one_smul] using this
    have hp : probability_x (fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := modular_update_probability.nonneg_modular_update_probability (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o)) ≠
        w.sieve_map_definition P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o))
      have : probability_x (fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤
          probability_x (fun o => E'' o ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) +
            probability_x (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o)) ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) :=
        modular_update_probability.measure_subadditivity_union (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_inclusion_matrix.2]
    have h_prob_bound_8 : probability_x (fun o => E'' o ≠ w.sieve_map_definition P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := h_inclusion_matrix.2
    have h_log_decomposition : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_diag
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_34, mul_le_mul_of_nonneg_left log_witness_bound quadratic_form_real_part_nonnegativity]
    have log_nonneg_4 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o)))) ≤
        Real.binEntropy (probability_x fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) +
          (probability_x fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_bound_by_cardinality (modular_update_probability.loc_pair_fst_snd h_inclusion_matrix.1.1 proper_analytic_data_20.1 (fun a b => a - b)) 0
    have hp0 := modular_update_probability.nonneg_modular_update_probability (fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0)
    have h_binomial_expansion : Real.binEntropy (probability_x fun o => E'' o - (E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_decomposition log_nonneg_4 (by linarith)
    have infimum_related_value : dist (w.omega_is_good.parallel_set P sc.n a E'')
        (w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o)))) ≤
        4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      erw [(w.core P).core_map_is_isometry.dist_eq]
      refine le_trans (additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) J.iterative_join (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        h_inclusion_matrix.1 proper_analytic_data_20) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) (w.residual_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
        ≤ dist (w.residual_map P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
            (w.omega_is_good.parallel_set P sc.n a E'' ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) +
          dist (w.omega_is_good.parallel_set P sc.n a E'' ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
            (w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) +
          dist (w.omega_is_good.parallel_set P sc.n a (fun o => E o + w.sieve_map_definition P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z)
            (w.residual_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (op_lipschitz _ _ _ _) ?_) (le_trans (op_lipschitz _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add infimum_related_value le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have hF0 : (kernel_quotient_path_construction w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (field_bound_nonneg w moller_column_decomposition hsq) (field_bound_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation

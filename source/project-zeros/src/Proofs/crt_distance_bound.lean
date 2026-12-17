module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.weighted_integral_cone
public import Proofs.convex_sum_pairing_bounds
public import Proofs.entropy_sqrt_inequalities
public import Proofs.equidistribution_density
public import Proofs.inner_product_boxplus_ops
public import Proofs.group_action_independence
public import Proofs.good_regime_eventual_bounds
public import Proofs.character_distance_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data metric_approximation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem dist_bound_crt {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (_J : w.field_sieve_data sc Q a) {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q' a}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) (hζ' : approximation_structure_zmod_equidistribution_main ζ') {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'}
    (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
      (ζ'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ sieve_decay_power sc 2 := by
  classical
  obtain ⟨h_sc_lower_bound, he, h_scheme_bound⟩ := scheme_parameter_bounds hT pair_second_component
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have q_ne_zero_6 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have approximation_bound_4 : (q' : ℝ) ≤ q := by nlinarith
  have h_q_prime_le_q : q' ≤ q := by exact_mod_cast approximation_bound_4
  have h_mem_3 : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have h_log_inverse_eq : Real.log q ≤ Real.log Q := Real.log_le_log zero_character_bounded_denominator h_mem_3
  have log_card_bound_2 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : product_finite_type → ZMod q × ZMod q' := shifted_pair Z X' with h_c_def
  have hcU : uniform_random_variable c := h_subset_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := independent_family_measure.indep_fst hcU
  have h_indep_z_x : Indep Z X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := exists_independent_rename (ZMod Q) hcU.1
  set X : product_finite_type → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hx_def
  have h_analytic_at_2 : measurable_wrt X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_x_le_u : uniform_random_variable X :=
    (Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds h_indep_z_x fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have h_finite_dg := Indep.rel_update hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : product_finite_type → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with h_b_prime_def
  have analytic_action_2 : uniform_random_variable B' := h_finite_dg.1
  have h_coeff_val_bound : Indep B' c := h_finite_dg.2
  have upper_unipotent_map_2 := Indep.rel_update hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : product_finite_type → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with h_b_one_def
  have proper_action_3 : uniform_random_variable B₁ := upper_unipotent_map_2.1
  have h_indep_48 : Indep B₁ c := upper_unipotent_map_2.2
  have hU : shift_label B₁ (lift_vec_to_O X) = shift_label B' (lift_vec_to_O X') := by
    funext o
    simp only [shift_label, lift_vec_to_O, B₁, B', Int.cast_natCast]
    ring
  have h_indep_11 : Indep B₁ Z := Indep.mono h_indep_48 (independent_family_measure.indep_self _) (independent_family_measure.indep_left Z X')
  have h_indep_59 : Indep B' Z := Indep.mono h_coeff_val_bound (independent_family_measure.indep_self _) (independent_family_measure.indep_left Z X')
  have gauss_additivity_left := (indep_pair_map_add_and_orthogonal (W := W) h_indep_11).1
  have h_indep_gauss := (indep_pair_map_add_and_orthogonal (W := W) h_indep_59).1
  have sY := Indep.rel_update proper_action_3 h_indep_11 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : product_finite_type → ZMod Q × ZMod q := shifted_pair (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with pos_def_preserved
  have proper_action_independent : uniform_random_variable Y₁ := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨sY.1, one_point_weighted_sum_probabilistic_independence_bounds, sY.2⟩
  have h_analytic_6 : uniform_random_variable (shifted_pair B' Z) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨analytic_action_2, one_point_weighted_sum_probabilistic_independence_bounds, h_indep_59⟩
  have h_quotient_path_eq : kernel_quotient_path_construction W (shifted_pair B₁ Z) = kernel_quotient_path_construction W Y₁ := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have h_card_eq_4 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ω, Y₁ ω ≠ shifted_pair B' Z ω → Z ω ∈ A := by
    intro ω kernel_nonzero_2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply kernel_nonzero_2
    have h_x_val_lt : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have x_eq_inverse_transpose : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h_x_val_lt h_q_prime_le_q),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', x_eq_inverse_transpose, Nat.cast_add]
    ring
  have hpr : probability_x (fun ω => Y₁ ω ≠ shifted_pair B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have h_chart_def : (A.card : ℝ) ≤ q' := by exact_mod_cast h_card_eq_4
    calc probability_x (fun ω => Y₁ ω ≠ shifted_pair B' Z ω) ≤ probability_x (fun ω => Z ω ∈ A) := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_monotone_in_event homogeneous_form_eval_diophantine_approximation_main_2
      _ ≤ A.card / Fintype.card (ZMod q) := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.membership_density_bound one_point_weighted_sum_probabilistic_independence_bounds A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ zero_character_bounded_denominator]
        linarith
  have t_le_t_pow_four : sc.T ≤ sc.T ^ 4 := le_self_pow₀ analytic_approx (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have third_component_4 := local_zeta_distance_bound W proper_action_independent.1 h_analytic_6.1 hpr hτ2 log_card_bound_2
  have h_mutual_info_bound : entropy_growth_bound (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply entropy_linear_bound_under_constraints (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos valuation_subring_integral 4)
      linarith
    · apply product_sqrt_inequality (by positivity) valuation_subring_integral.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_m_sq_delta_le : dist (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W Z) ≤ 6 / sc.T := by
    rw [← gauss_additivity_left, ← h_indep_gauss, h_quotient_path_eq]
    calc _ ≤ 2 * entropy_growth_bound (sc.T ^ 4)⁻¹ sc.T := third_component_4
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (core_construction h_sc_lower_bound he h_scheme_bound hQ hQ' log_card_bound_2 _J hζ hζ' hcU h_x_le_u h_analytic_at_2 proper_action_3 h_indep_48 analytic_action_2 h_coeff_val_bound hU h_m_sq_delta_le).trans
    (main_inequality_with_delta sc.T hT.1 le_rfl)

theorem dist_bound_crt_product {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (_J : w.field_sieve_data sc Q a) {ζ : structure_with_cell_distance_bound w sc (q' * r) a}
    {ζ' : structure_with_cell_distance_bound w sc q' a} (hζ : approximation_structure_zmod_equidistribution_main ζ) (hζ' : approximation_structure_zmod_equidistribution_main ζ') {V : product_finite_type → ZMod r} {D : product_finite_type → ZMod q'}
    (h_third : uniform_random_variable fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V)
      (ζ'.Y D ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤ sieve_decay_power sc 2 := by
  classical
  obtain ⟨h_sc_lower_bound, he, h_scheme_bound⟩ := scheme_parameter_bounds hT pair_second_component
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_n_ne_zero : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [h_n_ne_zero] at hQ
  have q_le_q_times_r : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have rq_add_one_le : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) h_radius
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right q_le_q_times_r (by positivity)) hQ
  have h_con_seq : (r : ℝ) ≤ Q := le_trans (rq_add_one_le.trans (le_mul_of_one_le_right (by positivity) t_plus_s1_ne)) hQ
  have nonvanishing_log_representation : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) h_con_seq
    linarith
  rw [← h_n_ne_zero] at hQ
  set c : product_finite_type → ZMod r × ZMod q' := shifted_pair V D with h_c_def
  have hcU : uniform_random_variable c := h_third
  have hV : uniform_random_variable V := independent_family_measure.indep_fst hcU
  obtain ⟨B, hB, hBc⟩ := exists_independent_rename (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have norm_sq_eq_x : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have h_q_prime_pos : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (norm_sq_eq_x y).symm.trans (h ▸ norm_sq_eq_x y')
    have matrix_dim : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have idempotent_commutes_with_a : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div h_q_prime_pos, Nat.mul_add_div h_q_prime_pos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ idempotent_commutes_with_a) (ZMod.val_injective _ matrix_dim)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : product_finite_type → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with hx_def
  have h_x_le_u : uniform_random_variable X := independent_family_measure.indep_equiv_map hcU (Equiv.ofBijective f hfbij)
  have x_eq_inverse_transpose : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => norm_sq_eq_x (V o, D o)
  have h_analytic_at_2 : measurable_wrt X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have h_finite_dg := Indep.rel_update hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : product_finite_type → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with h_b_prime_def
  have analytic_action_2 : uniform_random_variable B' := h_finite_dg.1
  have h_coeff_val_bound : Indep B' c := h_finite_dg.2
  have hU : shift_label B (lift_vec_to_O X) = shift_label B' (lift_vec_to_O D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [x_eq_inverse_transpose o]
    push_cast
    ring
  have h_prod_eq_one : Indep B V := Indep.mono hBc (independent_family_measure.indep_self _) (independent_family_measure.indep_left V D)
  have indep_mono_4 : Indep B' V := Indep.mono h_coeff_val_bound (independent_family_measure.indep_self _) (independent_family_measure.indep_left V D)
  have hδ : dist (kernel_quotient_path_construction W B ⊞₂ kernel_quotient_path_construction W V) (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W V) ≤ 0 := by
    rw [← (indep_pair_map_add_and_orthogonal (W := W) h_prod_eq_one).1, ← (indep_pair_map_add_and_orthogonal (W := W) indep_mono_4).1]
    have hcg : kernel_quotient_path_construction W (shifted_pair B V) = kernel_quotient_path_construction W (shifted_pair B' V) := by
      apply W_eq_of_mutual_equiv
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (core_construction h_sc_lower_bound he h_scheme_bound hQ hQ' nonvanishing_log_representation _J hζ hζ' hcU h_x_le_u h_analytic_at_2 hB hBc analytic_action_2 h_coeff_val_bound hU hδ).trans
    (main_inequality_with_delta sc.T hT.1 (by positivity))

end spectral_character_approximation.zmod_equidistribution_main

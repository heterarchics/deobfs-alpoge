import Proofs.polynomial_degree_tower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C
open MvPolynomial Module Matrix height_chain_conjectures.approximation_germ_main
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem height_bounded_divisor_existence.mono {f : monomial_map_structure 2} {J β β' : ℕ} {H H' : ℝ} (h : height_bounded_divisor_existence f J β H) (a : β ≤ β') (b : H ≤ H') : height_bounded_divisor_existence f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem primitive_prime_divisor.mono {f : monomial_map_structure 2} {E : exponential_map_posdef 2} {L L' : ℕ} (h : primitive_prime_divisor f E L) (a : L' ≤ L) : primitive_prime_divisor f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem T_bound_by {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ iterated_power_tower_bounded_height_finiteness y 1 := (tower_function_upper_bound k x).trans (iterate_monotone_approximation_growth_bounds h 1)

theorem non_existence_special_element_result (one : gaussian_kernel_properties) (p_adic_quotient_comp : p_adic_quotient_completion) (a7 : holomorphic_approximation) (h_height_bound_12 : height_bound_from_degree_and_divisor) (polynomial_root_encard_bound : height_bound_or_special_polynomial) (e7_weight_finset : pair_data_approximation_germ_main) (h_vanishing_bound : vanishing_sequence_bound) : non_existence_of_special_element := by
  intro f n J c j hn hj w
  have d2 := c.sum_is_type_fn.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have lie_algebra_map_abbrev : f.d ≤ L := hL ▸ shifted_iterate_le_self _ _
  have bL : 65536 ≤ L := hL ▸ shifted_iterate_satisfies_predicate _ _
  have fiber_structure : ∀ k ≤ 150, T k L ≤ n := fun k a => (T_monotone_in_both_args (tower_le_monotone hL.le)).trans hn
  have growth_bound_schwarz : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (T_bound_by ((show k + L + 4 ≤ L + 65536 by omega).trans
    (iterate_ge_self_approximation_growth_bounds 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (shifted_iterate_le_self 0 L)).add (Le.le_of_le_R (T_lower_bound_via_x 0 lie_algebra_map_abbrev)))
  have upper_sub : 0 ≤ c.U := zero_le_one.trans c.sum_is_type_fn.2.1
  have galois_sum_bound : 15 * T 34 L ≤ J := c.tower_bound_implies_x_le_J (T_inequality_via_sum_indices 1 34 (Le.mul Le.le_of_le_default (Le.le_of_le_R le_rfl)) le_rfl) (T_lower_bound_via_x _ lie_algebra_map_abbrev) (fiber_structure _ (by omega))
  have s_unit_equation_bound : 65536 ≤ T 34 L := shifted_iterate_satisfies_predicate _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ height_bounded_divisor_existence f J β (k * c.U) := fun β k a b h => e7_weight_finset f n J c _ j (T_lower_bound_via_x _ lie_algebra_map_abbrev)
    ((tower_le_monotone le_rfl).trans (fiber_structure _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) upper_sub))
    ((tower_le_monotone le_rfl).trans (growth_bound_schwarz _ (by omega)))
  by_cases r_log_bound : ∃ E, E ∣ f.to_matrix ∧ primitive_prime_divisor f E L
  · obtain ⟨E, e1, e2⟩ := r_log_bound
    by_cases n_lt_T_bound : ∀ i ≤ 4, (T 20 f.d : ℕ) * (variety_of_ideal (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, main_composite_result_height_bounds⟩ := a7 f _ c.toauxiliary_sequence_data j E d2 (by omega) (e2.mono (by omega)) e1
        ((shifted_iterate_monotone le_rfl lie_algebra_map_abbrev).trans (growth_bound_schwarz 30 (by omega))) n_lt_T_bound
      have phi_preserves_sum_condition : f.d + 1 + e ≤ T 12 L := by
        have := T_monotone_in_both_args he le_rfl lie_algebra_map_abbrev
        exact T_inequality_via_sum_indices 2 10 (((Le.le_of_le_R (T_lower_bound_via_x _ lie_algebra_map_abbrev)).add Le.le_of_le_default).add (Le.le_of_le_R this))
      have := (h_vanishing_bound f n J c 1 e P one_pos ((tower_le_monotone phi_preserves_sum_condition).trans (fiber_structure _ (by omega))) p1 p2 (by rwa [f.pow_one_2]) j (by omega)).le (c.pr j) p1 p2
      have := growth_bound_schwarz 12 (by omega)
      omega
    push Not at n_lt_T_bound
    obtain ⟨i, choice_K_times_bound_choice_cardinality_bounds_2, hi⟩ := n_lt_T_bound
    obtain ⟨B, box_power, box_scalar_multiple⟩ := p_adic_quotient_comp f _ c.toauxiliary_sequence_data _ L j (j + i) E d2 (le_trans (tower_monotone_upper _ (T_inequality_via_sum_indices 1 20
      ((Le.le_of_le_R (shifted_iterate_le_self _ _)).add (Le.le_of_le_R le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (shifted_iterate_le_self _ _).trans box_power
    exact src _ _ (T_lower_bound_via_x _) (T_monotone_in_both_args (sum_bound_delta_pow_674 (j := 10) box_power)) (h_height_bound_12 f _ B E J c.sum_is_type_fn (e2.mono box_power) box_scalar_multiple)
  rcases polynomial_root_encard_bound f _ L J c.sum_is_type_fn (by omega) (fun E a b => r_log_bound ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, eta2_over_eta3_cubed⟩
  · exact src _ _ (tower_monotone_upper 34 L1) (tower_monotone_upper 34 L1) h
  obtain ⟨nat_index_eq, a, a0, pair_two_eq_add⟩ := swap_sum_components f _ c.toauxiliary_sequence_data j J (by omega)
  have pair_three_eq_mul := one _ _ _ _ _ _ a (c.pr j) a0 pair_two_eq_add ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((T_inequality_via_sum_indices 3 3
    ((Le.le_of_le_R (shifted_iterate_monotone le_rfl lie_algebra_map_abbrev)).mul ((Le.le_of_le_R (T_lower_bound_via_x _ lie_algebra_map_abbrev)).pow Le.le_of_le_default)) le_rfl).trans (fiber_structure 6 (by omega))) (fun _ => id)
    (fun y h x => (height_chain_conjectures.eval_smul_homogeneous_height_chain_conjectures g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.pow_one_2]; exact eta2_over_eta3_cubed)).anti fun t h => by
      obtain ⟨s, h⟩ := iterate_vanishing_from_pow f h
      replace h : eval (f.primrec_fst_of_tuple^[s] (scaled_y0 (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((eta2_over_eta3_cubed _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have pair_four_eq_neg := c.le (j + J) (by omega)
  have pair_five_eq_inv : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := fiber_structure 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.sigma_tendsto_at_top
  exact ((Nat.mul_le_mul_right _ pair_five_eq_inv).trans (nat_index_eq.ge.trans (Nat.mul_le_mul_left _ pair_four_eq_neg))).not_gt
    ((Nat.mul_lt_mul_of_pos_right pair_three_eq_mul c.D_positive).trans_eq (mul_right_comm _ _ _))

theorem iterated_99_composition {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem conditional_propagation_chain_result : transcendence_basis_extension_prop := fun single_element trivial_placeholder_theorem_placeholder_stub word_map_in_power δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = iterated_power_tower_bounded_height_finiteness (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have lie_algebra_map_abbrev : δ ≤ T 0 L := T_lower_bound_via_x 0 (hL ▸ shifted_iterate_le_self _ _)
  have box_power : T (300 * δ) δ ≤ b := hb ▸ T_bound_by (T_inequality_via_sum_indices 3 0 (((Le.mul Le.le_of_le_default (Le.le_of_le_R lie_algebra_map_abbrev)).add (Le.le_of_le_R lie_algebra_map_abbrev)).add Le.le_of_le_default))
  have bounded_mv_polynomial_norm : L ≤ b := hL ▸ (shifted_iterate_monotone (by omega) le_rfl).trans box_power
  have fourier_transform_sum_b_identity : δ ≤ b := (shifted_iterate_le_self _ _).trans box_power
  have ball_norm_equivalence : b ≤ n := hn ▸ shifted_iterate_le_self _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.le_of_le_R le_rfl).T 120
    refine ((l.mul l) ((shifted_iterate_satisfies_predicate _ _).mono box_power)).trans ?_
    rw [hb, iterate_add_approximation_growth_bounds]
    exact iterate_monotone_approximation_growth_bounds (T_inequality_via_sum_indices 1 (220 * δ + 26) (Le.add Le.le_of_le_default (Le.le_of_le_R (tower_monotone_upper _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := single_element δ n h2 (((shifted_iterate_monotone (by omega) le_rfl).trans box_power).trans ball_norm_equivalence) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (T_inequality_via_sum_indices 4 60 ((Le.le_of_le_R (T_lower_bound_via_x _ fourier_transform_sum_b_identity)).pow
    (((Le.le_of_le_R (T_lower_bound_via_x _ bounded_mv_polynomial_norm)).add (Le.le_of_le_R le_rfl)).add (Le.le_of_le_R (T_lower_bound_via_x _ bounded_mv_polynomial_norm))))) hn.ge
  have w' := c.tag_of w
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := word_map_in_power F n J c b L fourier_transform_sum_b_identity hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.D_positive.ne') L).trans
      (Nat.pow_le_pow_right c.D_positive hL.le))) c.sigma_tendsto_at_top)
  obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp⟩ := iterated_99_composition (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).to_nat_primrec)) (by rw [Nat.succ_mul]; omega)
  exact trivial_placeholder_theorem_placeholder_stub F n J c j (box_power.trans ball_norm_equivalence) (by omega) (hL ▸ ⟨by omega, by omega, by omega, commutator_prop_imp⟩)

end
end hilbert_function_degree_bounds.C

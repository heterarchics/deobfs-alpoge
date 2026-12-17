module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_domination_bounds
public import Proofs.shifted_join_distance_bound
public import Proofs.equidistribution_height_bound
public import Proofs.measurable_independence_transfer
public import Proofs.finset_sum_pair_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.crt_error_comparison

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

private theorem le_monotone_increasing {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_mul_le_16 => (h.2 A X h_mul_le_16).trans hδ⟩

private theorem log_Q_bound_tow (hT : sieve_condition sc) {Q : ℕ} [NeZero Q] (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q a) : matrix_word_data.valuation_ordering_property J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (Real.log Q) 8 (sieve_decay_power sc 1) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.sc_T_lower_bound]) (by norm_num)
  have hpi := product_equidistribution_bound (σ := Unit) hT (by simpa using analytic_approx) (Q := fun _ => Q) (fun _ => pair_second_component)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : product_finite_type → ZMod Q, uniform_random_variable Z → uniform_random_variable (f ∘ Z) := fun Z one_point_weighted_sum_probabilistic_independence_bounds => one_point_weighted_sum_probabilistic_independence_bounds.comp (equiv_is_valid f)
  have h_destructured_2 : probability_x (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_destructured_2
  have hY : ∀ Z : product_finite_type → ZMod Q,
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit => J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (f ∘ Z) = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y Z := by
    intro Z
    show span_of_finset_pairwise Finset.univ (fun α : Unit => J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => (f ∘ Z) o α) = _
    rw [modular_pair_constructions.finprod_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem property_of_swap (Q q : ℕ) [NeZero Q] [NeZero q] :
    uniform_fiber_cardinality (fun p : ZMod Q × ZMod q => zmod_add_from_other_mod Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // zmod_add_from_other_mod Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [zmod_add_from_other_mod]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [zmod_add_from_other_mod]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem collision_count_bound {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (h_eq_q : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmod_add_from_other_mod Q q' (zmod_add_from_other_mod Q q p.1 p.2.1) p.2.2 ≠ zmod_add_from_other_mod Q q p.1 (zmod_add_from_other_mod q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmod_add_from_other_mod Q q' (zmod_add_from_other_mod Q q p.1 p.2.1) p.2.2 ≠ zmod_add_from_other_mod Q q p.1 (zmod_add_from_other_mod q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have h_q_in_omega_set : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [h_q_in_omega_set]; omega), h_q_in_omega_set]
    simp only [zmod_add_from_other_mod, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmod_add_from_other_mod Q q' (zmod_add_from_other_mod Q q p.1 p.2.1) p.2.2 ≠ zmod_add_from_other_mod Q q p.1 (zmod_add_from_other_mod q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem aggregate_bound_cubic (hT : sieve_condition sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    sieve_decay_power sc 1 + 2 * (1 / sc.T) + sieve_decay_power sc 1 + 8 * sqrt_three_tau_power_plus_tau_h τ S ≤ sieve_decay_power sc 2 := by
  have h_sub_ne_zero : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_sub_ne_zero
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sub_ne_zero
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul h_t_pos_2.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tau_in_s : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg h_t_pos_2.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one h_t_pos_2.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg h_t_pos_2.le, one_div]; norm_num
  have hk : sqrt_three_tau_power_plus_tau_h τ S ≤ 1 / sc.T := by
    unfold sqrt_three_tau_power_plus_tau_h
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [eval_rename_sum_inr_eq_aeval_map] at im_lower_bound_relaxation h_tau_in_s
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have iterated_tower_bounds_2 : 0 < sc.T ^ 2 := by positivity
      have implies_chain_step : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, implies_chain_step, mul_one_div, div_le_div_iff₀ (by positivity) iterated_tower_bounds_2]
      nlinarith
    linarith
  have h32 := pointwise_domination_bounds.lower_bound_on_pointwise_domination_bounds hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_t_pos_2 _
  have h_mem_filter : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have weight_product_bound : sieve_decay_power sc 1 = (u ^ 3)⁻¹ := by
    unfold sieve_decay_power
    rw [pow_one, Real.rpow_neg h_t_pos_2.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have valuation_product_bound : sieve_decay_power sc 2 = u⁻¹ := by
    unfold sieve_decay_power
    rw [Real.rpow_neg h_t_pos_2.le, hu]; norm_num
  have coeff_zero_prod_2 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_mem_filter] at h_sub_ne_zero
    exact (not_le.2 hlt) h_sub_ne_zero
  have h3 : 3 * sieve_decay_power sc 1 ≤ sieve_decay_power sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [weight_product_bound, valuation_product_bound, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have h_kronecker : 0 ≤ sieve_decay_power sc 1 := by rw [weight_product_bound]; positivity
  have eval_sum_result : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ sieve_decay_power sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 h_t_pos_2]
    linarith
  nlinarith

theorem main_le_comparison : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.field_sieve_data sc Q a)
    (_J' : w.field_sieve_data sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_approx_cond_5 : w.field_sieve_data sc Q₂ a) {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q' b}, approximation_structure_zmod_equidistribution_main ζ → approximation_structure_zmod_equidistribution_main ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → sieve_condition sc →
    Le (zmod_add_from_other_mod q q') ζ.toapproximation_data_field_sieve_construction ζ'.toapproximation_data_field_sieve_construction (sieve_decay_power sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' h_eq_q h_mem_3 h_bound_q_two h_q2_ne_q pair_second_component hT
  have h_sub_ne_zero : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sub_ne_zero
  have h_t_pos_2 : 0 < sc.T := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have q_ne_zero_6 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_t_le_sq : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_q_le_q_prime : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right q_ne_zero_6.le h_t_le_sq) h_eq_q
  have q_le_q : q' ≤ q := by exact_mod_cast h_q_le_q_prime
  have h_cov_2 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left t_plus_s1_ne q_ne_zero_6.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right zero_character_bounded_denominator.le (one_le_pow₀ analytic_approx)
    linarith
  have neg_pow_three_inv := auxiliary_scalar_inequalities.T_pow_one_thousandth_le_T hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
  have log_upper_bound_3 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (zmod_add_from_other_mod Q q') J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ζ'.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) :=
    shifted_join_bounds.le_property_main_construction hab J J' h_bound_q_two h_q2_ne_q J₂ hζ' h_cov_2 pair_second_component hT
  have h_act_def : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => zmod_add_from_other_mod q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have box_extension_bound : matrix_word_data.corner_distance_structure (matrix_word_data.perturbed_element_construction 1 Prod.fst
      (matrix_word_data.preimage_2 (fun p : ZMod Q × ZMod q => zmod_add_from_other_mod Q q p.1 p.2) (property_of_swap Q q) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid ζ.toapproximation_data_field_sieve_construction)) (1 / sc.T) := by
    intro P hP
    have hP' : uniform_random_variable fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q h_mem_3 log_upper_bound_3 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have h_approx_cond_14 : shift_label (fun o => (P o).1) (lift_vec_to_O fun o => (P o).2) = fun o => zmod_add_from_other_mod Q q (P o).1 (P o).2 := by
      funext o; simp [zmod_add_from_other_mod, shift_label, lift_vec_to_O]
    rw [h_approx_cond_14] at h
    show dist (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => zmod_add_from_other_mod Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (P o).1))
      (ζ.toapproximation_data_field_sieve_construction.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have infimum_related_value := log_Q_bound_tow hT pair_second_component J
  have h_factorization_6 := collision_count_bound (Q := Q) q_le_q
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one zero_character_bounded_denominator]; exact h_q_le_q_prime
  have hd := matrix_word_data.action_transfer_le_property h_act_def (property_of_swap Q q) 1 box_extension_bound infimum_related_value (div_nonneg q_ne_zero_6.le zero_character_bounded_denominator.le) hτ1
    (by convert h_factorization_6 using 3; ext p; simp) hle
  refine le_monotone_increasing hd (aggregate_bound_cubic hT (div_nonneg q_ne_zero_6.le zero_character_bounded_denominator.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg h_t_pos_2.le]; norm_cast]
    rw [div_le_iff₀ zero_character_bounded_denominator, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end spectral_character_approximation.zmod_equidistribution_main.crt_error_comparison

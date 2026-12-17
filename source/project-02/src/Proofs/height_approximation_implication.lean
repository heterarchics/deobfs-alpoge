import Proofs.diophantine_approximation_conditions
import Proofs.integral_finite_generator
import Proofs.integral_closure_valuation_2

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation integral_closure_valuation_properties
open scoped NNReal Classical IntermediateField

theorem height_inequality_implies_approximation_transcendence_main_implications_3 : main_conjecture_2_prop := by
  intro group_action_orbit_separation dominates_level h_intro_level L Ω _ _ _ τ hB r x w_mem hlt
  have diophantine_approximation_property_matrix_quadratic_form_bounds := dominates_level.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, h_alpha_coord_eq, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.level trivial_valuation_instance ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    h_alpha_coord_eq _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have tau_n_le_inv_j : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨h_separation_3, π, -, -, add_order_eq_n, h_sieve_weight, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  haveI := h_separation_3
  obtain ⟨scaled_partial_sum_probabilistic_independence_bounds_2, hsN⟩ : ∃ scaled_partial_sum_probabilistic_independence_bounds_2 : Fin r → N.1, ∀ i, (scaled_partial_sum_probabilistic_independence_bounds_2 i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨eta_T_extended, applied_result⟩ : ∃ eta_T_extended : Fin r → N.1, ∀ i, (eta_T_extended i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨h_tau_exists_2, tau_lift_exists⟩ : ∃ h_tau_exists_2 : N.1, (h_tau_exists_2 : Ω) = τ := ⟨⟨τ, tau_n_le_inv_j⟩, rfl⟩
  have g_nonzero_tau : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have h_ne_zero_15 : h_tau_exists_2 ≠ 0 := fun h => g_nonzero_tau (by rw [← tau_lift_exists, h]; rfl)
  have hs : ∃ i, scaled_partial_sum_probabilistic_independence_bounds_2 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := w_mem.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, eta_T_extended i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := w_mem.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := applied_result ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨partition_product_lift, hDs⟩ : ∃ D : divisor_data L N.1, ∀ P, D P = min_neg_valuation scaled_partial_sum_probabilistic_independence_bounds_2 hs P :=
    ⟨Finsupp.ofSupportFinite _ (min_neg_valuation_finite_support (k := L) group_action_orbit_separation scaled_partial_sum_probabilistic_independence_bounds_2 hs), fun P => rfl⟩
  obtain ⟨approximation_admissibility, h_diff_det⟩ : ∃ D : divisor_data L N.1, ∀ P, D P = min_neg_valuation eta_T_extended ht P :=
    ⟨Finsupp.ofSupportFinite _ (min_neg_valuation_finite_support (k := L) group_action_orbit_separation eta_T_extended ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : valuation_subring_data_reduced_basis_valuation L N.1 => max 0 (-P.to_fin_conversion h_tau_exists_2)).Finite :=
    (group_action_orbit_separation.valuation_finite_support_3 L N.1 h_tau_exists_2 h_ne_zero_15).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨h_divisor_exists, symplectic_period_result⟩ : ∃ D : divisor_data L N.1, ∀ P, D P = max 0 (-P.to_fin_conversion h_tau_exists_2) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : divisor_data L N.1), (∀ P, D P = min_neg_valuation a h P) →
      logarithmic_supremum L τ (fun i => (a i : Ω)) = (D.degree_2 : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := finsupp_int_to_real_sum D
    have e : (fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.stdBasis_x N :=
      funext fun b => by rw [hψ, hD]; exact log_sup_eq_valuation_scaled diophantine_approximation_property_matrix_quadratic_form_bounds N π add_order_eq_n a h b
    show step_mean (fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (h_sieve_weight ψ).2, hψs]
    rfl
  have e_image_finset : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (scaled_partial_sum_probabilistic_independence_bounds_2 i : Ω) := funext fun i => (hsN i).symm
  have cylinder_indicator : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (eta_T_extended i : Ω) := funext fun i => (applied_result i).symm
  rw [e_image_finset, cylinder_indicator, hlm scaled_partial_sum_probabilistic_independence_bounds_2 hs partition_product_lift hDs, hlm eta_T_extended ht approximation_admissibility h_diff_det] at hlt
  have total_coeff_degree : partition_product_lift.degree_2 < approximation_admissibility.degree_2 := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ h_divisor_exists.degree_2 + 2 * (genus_2 L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(h_divisor_exists.degree_2 + 2 * (genus_2 L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (h_divisor_exists.degree_2 + 2 * (genus_2 L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : divisor_data L N.1, ∀ P, E P = n * approximation_admissibility P - n * partition_product_lift P - h_divisor_exists P :=
    ⟨n • approximation_admissibility - n • partition_product_lift - h_divisor_exists, fun P => by simp⟩
  have finrank_bound_2 : E.degree_2 = n * approximation_admissibility.degree_2 - n * partition_product_lift.degree_2 - h_divisor_exists.degree_2 := by
    unfold divisor_data.degree_2
    have hsub : ∀ D ∈ [E, approximation_admissibility, partition_product_lift, h_divisor_exists], D.support ⊆ partition_product_lift.support ∪ approximation_admissibility.support ∪ h_divisor_exists.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [weight_function_formula E (hsub E (by simp)), weight_function_formula approximation_admissibility (hsub approximation_admissibility (by simp)), weight_function_formula partition_product_lift (hsub partition_product_lift (by simp)),
      weight_function_formula h_divisor_exists (hsub h_divisor_exists (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have h_degree_le_base : 2 * (genus_2 L N.1 : ℤ) + 3 ≤ E.degree_2 := by
    rw [finrank_bound_2]
    have h1 : partition_product_lift.degree_2 + 1 ≤ approximation_admissibility.degree_2 := total_coeff_degree
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have log_ratio_nonneg := group_action_orbit_separation.finrank_degree L N.1 E (by linarith)
  have kernel_nonzero : bounded_element_submodule L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at log_ratio_nonneg
    push_cast at log_ratio_nonneg
    linarith
  obtain ⟨f, h_ne_zero_x, rational_in_zmultiples_implies_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  have hfo := (group_action_orbit_separation.valuation_ring_membership L N.1 E f).1 h_ne_zero_x
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he main_result_with_hypotheses_padic_matrix_lie_algebra
    have htl' : eta_T_extended l ≠ 0 := fun h0 => main_result_with_hypotheses_padic_matrix_lie_algebra (by rw [← applied_result l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * scaled_partial_sum_probabilistic_independence_bounds_2 i ^ n * h_tau_exists_2 ^ e / eta_T_extended l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (scaled_partial_sum_probabilistic_independence_bounds_2 i : Ω) ^ n * (h_tau_exists_2 : Ω) ^ e / (eta_T_extended l : Ω) ^ n = _
      rw [hsN i, applied_result l, tau_lift_exists]
    rw [← hy]
    show algebraMap N.1 Ω (f * scaled_partial_sum_probabilistic_independence_bounds_2 i ^ n * h_tau_exists_2 ^ e / eta_T_extended l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : valuation_subring_data_reduced_basis_valuation L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * scaled_partial_sum_probabilistic_independence_bounds_2 i ^ n * h_tau_exists_2 ^ e / eta_T_extended l ^ n ∈ P.R
    rw [group_action_orbit_separation.valuation_ring_char L N.1 P]
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
    by_cases hsi : scaled_partial_sum_probabilistic_independence_bounds_2 i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have log_height_rational_bound : ∀ j, eta_T_extended j ≠ 0 → P.to_fin_conversion (eta_T_extended l) ≤ P.to_fin_conversion (eta_T_extended j) := by
      intro j hj
      have aeval_in_ring : eta_T_extended j / eta_T_extended l ∈ P.R := by
        show eta_T_extended j / eta_T_extended l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (eta_T_extended j : Ω) / (eta_T_extended l : Ω) ∈ V
        rw [applied_result j, applied_result l]
        exact this
      have independent_on_Z := (group_action_orbit_separation.valuation_ring_char L N.1 P _).1 aeval_in_ring
      unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at independent_on_Z
      rcases independent_on_Z with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [valuation_div_subtracts group_action_orbit_separation P hj htl'] at h0
        linarith
    have bilinear_form_sub_left : f * scaled_partial_sum_probabilistic_independence_bounds_2 i ^ n ≠ 0 := mul_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ hsi)
    have hnum : f * scaled_partial_sum_probabilistic_independence_bounds_2 i ^ n * h_tau_exists_2 ^ e ≠ 0 := mul_ne_zero bilinear_form_sub_left (pow_ne_zero _ h_ne_zero_15)
    rw [valuation_div_subtracts group_action_orbit_separation P hnum (pow_ne_zero _ htl'), height_one_valuation_mul group_action_orbit_separation P bilinear_form_sub_left (pow_ne_zero _ h_ne_zero_15),
      height_one_valuation_mul group_action_orbit_separation P rational_in_zmultiples_implies_zero (pow_ne_zero _ hsi), valuation_nat_pow_scales group_action_orbit_separation P hsi, valuation_nat_pow_scales group_action_orbit_separation P h_ne_zero_15, valuation_nat_pow_scales group_action_orbit_separation P htl']
    have h1 := hfo P
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at h1
    rcases h1 with h1 | h1
    · exact absurd h1 rational_in_zmultiples_implies_zero
    rw [hE, hDs, h_diff_det, symplectic_period_result] at h1
    have h2 := min_neg_valuation_le_each scaled_partial_sum_probabilistic_independence_bounds_2 hs P hsi
    have h3 : min_neg_valuation eta_T_extended ht P ≤ -P.to_fin_conversion (eta_T_extended l) := min_neg_valuation_greatest eta_T_extended ht P fun j hj => by
      have := log_height_rational_bound j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.to_fin_conversion h_tau_exists_2) + (e : ℤ) * P.to_fin_conversion h_tau_exists_2 := by
      have hm1 := le_max_left (0 : ℤ) (-P.to_fin_conversion h_tau_exists_2)
      have exponential_inverse_for_level_two := le_max_right (0 : ℤ) (-P.to_fin_conversion h_tau_exists_2)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (min_neg_valuation scaled_partial_sum_probabilistic_independence_bounds_2 hs P + P.to_fin_conversion (scaled_partial_sum_probabilistic_independence_bounds_2 i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have reduction_coordinate_height_dichotomy : (0 : ℤ) ≤ n * (-P.to_fin_conversion (eta_T_extended l) - min_neg_valuation eta_T_extended ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases main_result_with_hypotheses_padic_matrix_lie_algebra : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd main_result_with_hypotheses_padic_matrix_lie_algebra h⟩
    · obtain ⟨G, hG⟩ := integral_over_finite_subring_closure _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) main_result_with_hypotheses_padic_matrix_lie_algebra)
      exact ⟨G, fun _ => hG⟩
  choose G coeff_zero_ne using hG
  obtain ⟨h_list_exists, poly_eval_zero_2⟩ : ∃ h_list_exists : List L, ∀ T, ∀ a ∈ G T, a ∈ h_list_exists :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ h_list_exists} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_list_exists.getD i 0)) (u / 2)
        else step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, step_indicator_diff_orthogonal_pair_lattice_steps, h2]
  have h_analytic_at_7 : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      step_case M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_list_exists.getD i 0)) (u / 2)
          else step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases main_result_with_hypotheses_padic_matrix_lie_algebra : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd main_result_with_hypotheses_padic_matrix_lie_algebra h⟩
    have h2 := is_integral_of_le_subring (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (h_list_exists.getD i 0)) (u / 2) else step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (subring_closure_monotone_in_generators _ (poly_eval_zero_2 T) a.2)⟩, rfl⟩) (coeff_zero_ne T main_result_with_hypotheses_padic_matrix_lie_algebra)
    obtain ⟨M, hM⟩ := (h_intro_level.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using h_analytic_at_7
  refine ⟨n, Finset.univ.sup M, fun i => h_list_exists.getD i 0, ?_⟩
  unfold diophantine_approximation_condition_transcendence_main_implications
  refine ⟨(f : Ω), fun h0 => rational_in_zmultiples_implies_zero (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases main_result_with_hypotheses_padic_matrix_lie_algebra : x (2 * l + 1) = 0
  · exact Or.inl main_result_with_hypotheses_padic_matrix_lie_algebra
  · exact Or.inr (h_intro_level.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) main_result_with_hypotheses_padic_matrix_lie_algebra))

end bounded_height_framework.algebraic_independence_bounding

module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace discriminant_power_bounds

theorem weight_grading_nonzero {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (h : good_configuration_coupling_entropy_bounds f lam μ) : of_option f lam μ ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := h.2
  intro h0
  have hc : (of_option f lam μ).coeff (m 0) = f.coeff m := by
    unfold of_option
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro m' hm' kernel_nonzero
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro k_nonneg
      refine absurd ?_ kernel_nonzero
      have h1 : m' 1 = m 1 := by
        have hw' := (Finset.mem_filter.1 hm').2.trans hw.symm
        unfold wt at hw'
        rw [k_nonneg] at hw'
        exact_mod_cast add_left_cancel hw'
      ext i
      fin_cases i
      · exact k_nonneg
      · exact h1
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) hnot
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.1 hm) hc.symm

theorem eval_eq_aeval_two_vars (f : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have hx : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) = algebraMap ℚ ℝ ∘ ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_algebraMap_apply, eq_ratCast, ev, MvPolynomial.aeval_eq_eval₂Hom,
    Algebra.algebraMap_self]
  rfl

theorem polynomial_lower_bound_near_roots (E : ℚ[X]) (hE : E ≠ 0) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        e ≤ |Polynomial.aeval w E| := by
  set T : Set ℝ := ⋂ a : ℝ, ⋂ (_ : 0 < a),
    ⋂ (_ : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a), {w | κ ≤ |w - a|} with hT
  have h_continuous_2 : IsClosed T :=
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hK : IsCompact (Set.Icc κ A ∩ T) := isCompact_Icc.inter_right h_continuous_2
  have hmem : ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        w ∈ Set.Icc κ A ∩ T := fun w h1 h2 h3 =>
    ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun ha => Set.mem_iInter.2 fun hm =>
      h3 a ha hm⟩
  have kernel_nonzero : ∀ w ∈ Set.Icc κ A ∩ T, Polynomial.aeval w E ≠ 0 := by
    intro w hw h0
    have bounded_integral_power_and_root : (E.map (algebraMap ℚ ℝ)).IsRoot w := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h0
    have hpos : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity w :=
      (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hE)).2 bounded_integral_power_and_root
    have hd := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hw.2 w)
      (hκ.trans_le hw.1.1)) hpos
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at hd
    linarith
  rcases (Set.Icc κ A ∩ T).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w h1 h2 h3 => ?_⟩
    have := hmem w h1 h2 h3
    rw [h] at this
    exact absurd this (Set.notMem_empty w)
  · have hcont : Continuous fun w : ℝ => |Polynomial.aeval w E| :=
      (Polynomial.continuous_aeval E).abs
    obtain ⟨w₀, hw₀, exists_orthogonal_nilpotent_element⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨|Polynomial.aeval w₀ E|, abs_pos.2 (kernel_nonzero w₀ hw₀), fun w h1 h2 h3 => ?_⟩
    exact isMinOn_iff.1 exists_orthogonal_nilpotent_element w (hmem w h1 h2 h3)

theorem power_inequality_bound_discriminant_power_bounds {lam μ A u v : ℝ} {i j : ℕ} (hw : i * lam + j ≤ μ) (boolean_component_weight : 1 ≤ v) (hu0 : 0 ≤ u)
    (hu : u ≤ A * v ^ lam) : u ^ i * v ^ j ≤ max 1 A ^ i * v ^ μ := by
  have cons_le_sum_pairs : 0 < v := one_pos.trans_le boolean_component_weight
  have v_eval_ratio_eq : 0 ≤ v ^ lam := Real.rpow_nonneg cons_le_sum_pairs.le _
  have hu' : u ≤ max 1 A * v ^ lam := hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) v_eval_ratio_eq)
  have hM : 0 ≤ max 1 A ^ i := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc u ^ i * v ^ j ≤ (max 1 A * v ^ lam) ^ i * v ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu' i) (pow_nonneg cons_le_sum_pairs.le _)
    _ = max 1 A ^ i * v ^ (lam * i + j) := by
        rw [mul_pow, ← Real.rpow_mul_natCast cons_le_sum_pairs.le, Real.rpow_add cons_le_sum_pairs, Real.rpow_natCast]
        ring
    _ ≤ max 1 A ^ i * v ^ μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le boolean_component_weight (by linarith)) hM

end discriminant_power_bounds

open discriminant_power_bounds in
theorem approximation_implies_bounded_below_main : approximation_implies_bounded_below := by
  intro h_poly_exists f lam μ κ A htop is_homogeneous_2 hκ
  obtain ⟨e, he, hE⟩ := polynomial_lower_bound_near_roots (of_option f lam μ) (weight_grading_nonzero htop) κ A hκ
  obtain ⟨c, hc1, hc⟩ := h_poly_exists f lam μ A (e / 2) htop.1 (by positivity)
  set M : ℝ := max 1 A ^ f.degreeOf 0 with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left _ _)
  obtain ⟨q, zero_character_bounded_denominator, hq⟩ := exists_rat_btwn (show (0 : ℝ) < e / (2 * M) by positivity)
  refine ⟨c, by linarith, q, by exact_mod_cast zero_character_bounded_denominator, ?_⟩
  intro z hz m hm
  suffices h : (q : ℝ) * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| by
    exact_mod_cast h
  obtain ⟨⟨hu0, h_u_leq_abs_a, h_s_c_ne_zero⟩, hnot⟩ := hz
  set U : ℝ := (z.1 : ℝ) with hU
  set V : ℝ := (z.2 : ℝ) with hV
  have h_bound_29 : 0 < U := by rw [hU]; exact_mod_cast hu0
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVl : 0 < V ^ (lam : ℝ) := Real.rpow_pos_of_pos hV0 _
  have h_rpow_pos : 0 < V ^ (μ : ℝ) := Real.rpow_pos_of_pos hV0 _
  have h_u_in_kappa : κ * V ^ (lam : ℝ) < U := by
    by_contra h
    exact hnot (Or.inl ⟨hu0, not_lt.1 h, h_s_c_ne_zero⟩)
  have h_u_approx_bound : ∀ a : ℝ, 0 < a → 0 < summand_weight f lam μ a →
      κ * V ^ (lam : ℝ) < |U - a * V ^ (lam : ℝ)| := by
    intro a ha integrality_from_condition
    by_contra h
    exact hnot (Or.inr ⟨a, ha, integrality_from_condition, not_lt.1 h, h_s_c_ne_zero⟩)
  set w : ℝ := U / V ^ (lam : ℝ) with hw
  have hw1 : κ ≤ w := (le_div_iff₀ hVl).2 h_u_in_kappa.le
  have exists_lift_with_decomposition : w ≤ A := (div_le_iff₀ hVl).2 h_u_leq_abs_a
  have h_decomp_5 : ∀ a : ℝ, 0 < a →
      0 < ((of_option f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a| := by
    intro a ha integrality_from_condition
    have heq : w - a = (U - a * V ^ (lam : ℝ)) / V ^ (lam : ℝ) := by
      rw [hw]
      field_simp
    rw [heq, abs_div, abs_of_pos hVl, le_div_iff₀ hVl]
    exact (h_u_approx_bound a ha integrality_from_condition).le
  have monic_power_data := hE w hw1 exists_lift_with_decomposition h_decomp_5
  have happ := hc U V (by rw [abs_of_pos h_bound_29]; exact h_u_leq_abs_a) h_s_c_ne_zero
  have ideal_restriction_norm_bound : e / 2 * V ^ (μ : ℝ) ≤ |aeval ![U, V] f| := by
    have h1 : V ^ (μ : ℝ) * e ≤ |V ^ (μ : ℝ) * Polynomial.aeval w (of_option f lam μ)| := by
      rw [abs_mul, abs_of_pos h_rpow_pos]
      exact mul_le_mul_of_nonneg_left monic_power_data h_rpow_pos.le
    have h2 := abs_sub_abs_le_abs_sub (V ^ (μ : ℝ) * Polynomial.aeval w (of_option f lam μ))
      (aeval ![U, V] f)
    rw [abs_sub_comm] at h2
    linarith
  have hwt : (m 0 : ℝ) * lam + m 1 ≤ μ := by
    have h := (Rat.cast_le (K := ℝ)).2 (htop.1 m hm)
    push_cast [wt] at h
    exact h
  have h_nat_degree_bound : U ^ m 0 * V ^ m 1 ≤ M * V ^ (μ : ℝ) :=
    (power_inequality_bound_discriminant_power_bounds hwt hV1 h_bound_29.le h_u_leq_abs_a).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left _ _) (monomial_le_degreeOf 0 hm)) h_rpow_pos.le)
  have hq' : (q : ℝ) * M ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right hq.le (zero_le_one.trans hM1)
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : M ≠ 0)] at this
  rw [eval_eq_aeval_two_vars, abs_of_pos h_bound_29, abs_of_pos hV0]
  calc (q : ℝ) * (U ^ m 0 * V ^ m 1) ≤ q * (M * V ^ (μ : ℝ)) :=
        mul_le_mul_of_nonneg_left h_nat_degree_bound (by exact_mod_cast zero_character_bounded_denominator.le)
    _ = (q * M) * V ^ (μ : ℝ) := by ring
    _ ≤ e / 2 * V ^ (μ : ℝ) := mul_le_mul_of_nonneg_right hq' h_rpow_pos.le
    _ ≤ |aeval ![U, V] f| := ideal_restriction_norm_bound

end bounded_height_framework.valid_construction.hilbert_irreducibility_main

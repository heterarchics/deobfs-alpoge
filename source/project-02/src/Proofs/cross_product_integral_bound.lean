import Proofs.hensel_dvr_implications
import Proofs.homogeneous_vanishing
import Proofs.holomorphic_area_formula_2

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open MvPolynomial MeasureTheory Matrix smooth_approximation_tools_2.holomorphic_polynomial_eval.holomorphic_area_formula smooth_approximation_tools_2.holomorphic_polynomial_eval.polynomial_eval_vanishing

private theorem homogeneous_form_scaling {δ : ℕ} {G : quotient_etale_pderiv_vanishing ℂ} (hG : G.IsHomogeneous δ) (c : ℂ)
    (x : Fin 3 → ℂ) : eval (c • x) G = c ^ δ * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ l ∈ d.support, d l = δ := by
    have := hG (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [total_coeff_degree]
  ring

private theorem cross_product_component_formulas (x y : Fin 3 → ℂ) (i : Fin 3) :
    (x ⨯₃ y) (i + 2) = x i * y (i + 1) - x (i + 1) * y i ∧
    (x ⨯₃ y) (i + 1) = x (i + 2) * y i - x i * y (i + 2) ∧
    x i * (x ⨯₃ y) i + x (i + 1) * (x ⨯₃ y) (i + 1) + x (i + 2) * (x ⨯₃ y) (i + 2) = 0 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [cross_apply] <;> ring

private theorem fin_three_exhaustion (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

private theorem cross_product_norm_bound (x y : Fin 3 → ℂ) (i : Fin 3) (hi : x i ≠ 0)
    (hmax : ∀ l, ‖x l‖ ≤ ‖x i‖) :
    ‖x ⨯₃ y‖ ^ 2 / ‖x‖ ^ 4 ≤
      2 * ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ ^ 2 +
      2 * ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ ^ 2 := by
  obtain ⟨h2, h1, h0⟩ := cross_product_component_formulas x y i
  set c := x ⨯₃ y
  have hxn : ‖x‖ = ‖x i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hmax) (norm_le_pi_norm x i)
  have hpos : 0 < ‖x i‖ := norm_pos_iff.2 hi
  have hci : ‖c i‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    have e : x i * c i = -(x (i + 1) * c (i + 1) + x (i + 2) * c (i + 2)) := by
      linear_combination h0
    have h := congrArg norm e
    rw [norm_mul, norm_neg] at h
    have : ‖x i‖ * ‖c i‖ ≤ ‖x i‖ * (‖c (i + 1)‖ + ‖c (i + 2)‖) := by
      rw [h]
      calc _ ≤ ‖x (i + 1) * c (i + 1)‖ + ‖x (i + 2) * c (i + 2)‖ := norm_add_le _ _
        _ ≤ ‖x i‖ * ‖c (i + 1)‖ + ‖x i‖ * ‖c (i + 2)‖ := by
          rw [norm_mul, norm_mul]; gcongr <;> exact hmax _
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  have hc : ‖c‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rcases fin_three_exhaustion i l with rfl | rfl | rfl
    · exact hci
    · linarith [norm_nonneg (c (i + 2))]
    · linarith [norm_nonneg (c (i + 1))]
  have e1 : ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ = ‖c (i + 2)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h2]; congr 2; ring
  have e2 : ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ = ‖c (i + 1)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h1, ← norm_neg (x (i + 2) * y i - x i * y (i + 2))]; congr 2; ring
  rw [e1, e2, hxn]
  have key : 2 * (‖c (i + 2)‖ / ‖x i‖ ^ 2) ^ 2 + 2 * (‖c (i + 1)‖ / ‖x i‖ ^ 2) ^ 2 =
      (2 * ‖c (i + 2)‖ ^ 2 + 2 * ‖c (i + 1)‖ ^ 2) / ‖x i‖ ^ 4 := by
    field_simp
  rw [key]
  gcongr
  have h3 : ‖c‖ ^ 2 ≤ (‖c (i + 1)‖ + ‖c (i + 2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  nlinarith [sq_nonneg (‖c (i + 1)‖ - ‖c (i + 2)‖)]

private theorem cross_product_integral_bound (h_ideal_membership_3 : bounded_integral_presentation) {δ : ℕ} {G : quotient_etale_pderiv_vanishing ℂ} {U S : Set ℂ}
    {X : ℂ → Fin 3 → ℂ} (hδ : 2 ≤ δ) (hG : G.IsHomogeneous δ) (aeval_homogeneous_scaling_span_integrality_transcendence : nonzero_solution_implies_nonvanishing_jacobian G) (hU : IsOpen U)
    (hX : DifferentiableOn ℂ X U)
    (h_x_le_u : ∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') (i : Fin 3)
    (hS : MeasurableSet S) (s_in_sublattice : ∀ s ∈ S, s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖) :
    ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := by
  have hcont : ContinuousOn X U := hX.continuousOn
  have hderiv : ∀ s ∈ U, ∀ l, HasDerivAt (fun t => X t l) (deriv X s l) s := fun s hs l =>
    hasDerivAt_pi.1 ((hX s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt l
  let V : Set ℂ := U ∩ X ⁻¹' {x | x i ≠ 0}
  have hV : IsOpen V :=
    hcont.isOpen_inter_preimage hU (isOpen_ne_fun (continuous_apply i) continuous_const)
  have h_vars_subset : S ⊆ V := by
    intro s hs
    obtain ⟨hsU, hmax⟩ := s_in_sublattice s hs
    refine ⟨hsU, ?_⟩
    show X s i ≠ 0
    obtain ⟨l, hl⟩ : ∃ l, X s l ≠ 0 := by
      by_contra h
      push Not at h
      exact (h_x_le_u s hsU).2.1 (funext h)
    intro h0
    have := hmax l
    rw [h0, norm_zero] at this
    exact hl (norm_le_zero_iff.1 this)
  have hquot : ∀ m : Fin 3, ∀ s ∈ V, HasDerivAt (fun t => X t m / X t i)
      ((deriv X s m * X s i - X s m * deriv X s i) / X s i ^ 2) s := fun m s hs =>
    (hderiv s hs.1 m).div (hderiv s hs.1 i) hs.2
  have diff_on_ratio : ∀ m : Fin 3, DifferentiableOn ℂ (fun t => X t m / X t i) V := fun m s hs =>
    (hquot m s hs).differentiableAt.differentiableWithinAt
  have h_separation_3 : ∀ s ∈ S, eval (fun l => X s l / X s i) G = 0 := by
    intro s hs
    have : (fun l => X s l / X s i) = (X s i)⁻¹ • X s := by
      funext l; simp [div_eq_inv_mul]
    rw [this, homogeneous_form_scaling hG, ((h_x_le_u s (s_in_sublattice s hs).1).1), mul_zero]
  have log_height_div : ∀ s ∈ S, ∀ t ∈ S, X s (i + 1) / X s i = X t (i + 1) / X t i →
      X s (i + 2) / X s i = X t (i + 2) / X t i → s = t := by
    intro s hs t ht ha hb
    have hsi : X s i ≠ 0 := (h_vars_subset hs).2
    have hti : X t i ≠ 0 := (h_vars_subset ht).2
    have frame_derivative_formula : X s = (X s i / X t i) • X t := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases fin_three_exhaustion i l with rfl | rfl | rfl
      · field_simp
      · calc X s (i + 1) = X s i * (X s (i + 1) / X s i) := by field_simp
          _ = X s i * (X t (i + 1) / X t i) := by rw [ha]
          _ = X s i / X t i * X t (i + 1) := by ring
      · calc X s (i + 2) = X s i * (X s (i + 2) / X s i) := by field_simp
          _ = X s i * (X t (i + 2) / X t i) := by rw [hb]
          _ = X s i / X t i * X t (i + 2) := by ring
    refine ((h_x_le_u s (s_in_sublattice s hs).1).2.2 t (s_in_sublattice t ht).1 ?_)
    rw [frame_derivative_formula, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have h_pairwise_distinct : ∀ (p q : Fin 3), p ≠ q → p ≠ i → q ≠ i →
      ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i) →
        (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i → X s q / X s i = X t q / X t i →
          s = t) → T.card ≤ δ := by
    intro p q hpq hpi h_inv_ge_one T hT hconst hinj
    rcases T.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    rw [← Finset.card_image_of_injOn (f := fun s => X s q / X s i)
      (fun s hs t ht h => hinj s hs t ht (hconst s hs t ht) h)]
    refine homogeneous_vanishing_card_bound h_ideal_membership_3 hδ hG aeval_homogeneous_scaling_span_integrality_transcendence hpi.symm h_inv_ge_one.symm hpq (X s0 p / X s0 i) _ ?_
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    have hsi : X s i ≠ 0 := (h_vars_subset (hT hs)).2
    refine Eq.trans (congrArg (fun x => eval x G) ?_) (h_separation_3 s (hT hs))
    funext l
    by_cases hli : l = i
    · subst hli; simp [hsi]
    by_cases ring_equiv_mul_div_identity : l = p
    · subst ring_equiv_mul_div_identity; simp [hli, hconst s0 hs0 s hs]
    have hlq : l = q := by
      have h1 : l.val ≠ i.val := fun h => hli (Fin.ext h)
      have h2 : l.val ≠ p.val := fun h => ring_equiv_mul_div_identity (Fin.ext h)
      have h3 : q.val ≠ i.val := fun h => h_inv_ge_one (Fin.ext h)
      have h4 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have h5 : p.val ≠ i.val := fun h => hpi (Fin.ext h)
      have := l.isLt; have := q.isLt; have := p.isLt; have := i.isLt
      exact Fin.ext (by omega)
    subst hlq; simp [hli, ring_equiv_mul_div_identity]
  have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h_sum_solution : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hbound : ∀ m : Fin 3, ∀ s ∈ S, ‖X s m / X s i‖ ≤ 1 := fun m s hs => by
    rw [norm_div]
    exact div_le_one_of_le₀ ((s_in_sublattice s hs).2 m) (norm_nonneg _)
  have hA := area_bound_pi hV (diff_on_ratio (i + 1)) (hS) h_vars_subset (hbound (i + 1))
    (fun T hT hc => h_pairwise_distinct (i + 1) (i + 2) h_sum_solution hne1 hne2 T hT hc
      (fun s hs t ht ha hb => log_height_div s (hT hs) t (hT ht) ha hb))
  have hB := area_bound_pi hV (diff_on_ratio (i + 2)) (hS) h_vars_subset (hbound (i + 2))
    (fun T hT hc => h_pairwise_distinct (i + 2) (i + 1) h_sum_solution.symm hne2 hne1 T hT hc
      (fun s hs t ht hb ha => log_height_div s (hT hs) t (hT ht) ha hb))
  have existence_special_eigenvector : ∀ s ∈ S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
    intro s hs
    rw [(hquot (i + 1) s (h_vars_subset hs)).deriv, (hquot (i + 2) s (h_vars_subset hs)).deriv,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (cross_product_norm_bound _ _ i (h_vars_subset hs).2 (s_in_sublattice s hs).2)
  have hmeas : ∀ m : Fin 3, Measurable fun s =>
      ENNReal.ofReal (‖deriv (fun t => X t m / X t i) s‖ ^ 2) := fun m =>
    ((measurable_deriv _).norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in S, (2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
          2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2)) :=
        lintegral_mono_ae ((ae_restrict_iff' (hS)).2 (Filter.Eventually.of_forall existence_special_eigenvector))
    _ = 2 * (∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2)) +
          2 * ∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
        rw [lintegral_add_left ((hmeas (i + 1)).const_mul 2), lintegral_const_mul _ (hmeas _),
          lintegral_const_mul _ (hmeas _)]
    _ ≤ 2 * (δ * ENNReal.ofReal Real.pi) + 2 * (δ * ENNReal.ofReal Real.pi) := by
        gcongr
    _ = 4 * (δ * ENNReal.ofReal Real.pi) := by ring

theorem area_formula_main_result : alg_closed_implies_area_formula := by
  intro h_ideal_membership_3 δ G U X hδ hG aeval_homogeneous_scaling_span_integrality_transcendence hU hX h_x_le_u
  have hcont : ContinuousOn X U := hX.continuousOn
  let R : Fin 3 → Set ℂ := fun i => U \ (U ∩ X ⁻¹' {x | ∃ l, ‖x i‖ < ‖x l‖})
  have r_measurable : ∀ i, MeasurableSet (R i) := fun i =>
    hU.measurableSet.diff (hcont.isOpen_inter_preimage hU (by
      simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun l => isOpen_lt (continuous_apply i).norm
        (continuous_apply l).norm)).measurableSet
  have aeval_in_ring : ∀ i s, s ∈ R i ↔ s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖ := by
    intro i s
    simp only [R, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_and,
      not_exists, not_lt]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  have hcover : U ⊆ ⋃ i, R i := fun s hs => by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun l => ‖X s l‖)
    exact Set.mem_iUnion.2 ⟨i, (aeval_in_ring i s).2 ⟨hs, hi⟩⟩
  have h_integral_bound_2 : ∀ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := fun i =>
    cross_product_integral_bound h_ideal_membership_3 hδ hG aeval_homogeneous_scaling_span_integrality_transcendence hU hX h_x_le_u i (r_measurable i) fun s hs => (aeval_in_ring i s).1 hs
  have hpi : ENNReal.ofReal Real.pi ≤ 4 := by
    rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal Real.pi_le_four
  calc ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in ⋃ i, R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_mono_set hcover
    _ ≤ ∑' i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_iUnion_le _ _
    _ = ∑ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) := tsum_fintype _
    _ ≤ ∑ _i : Fin 3, 4 * (δ * ENNReal.ofReal Real.pi) := Finset.sum_le_sum fun i _ => h_integral_bound_2 i
    _ ≤ 3 * (4 * (δ * 4)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        norm_num
    _ ≤ 100 * δ := by
        rw [show (3 : ENNReal) * (4 * (δ * 4)) = 48 * δ by ring]
        gcongr
        norm_num

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

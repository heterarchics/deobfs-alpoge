module
public import Proofs.fourier_transform_linear

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open MeasureTheory Set

private lemma integral_exp_periodic {P : ℝ} (hP : 0 < P) (k : ℤ) {c : ℂ}
    (hc : c * P = 2 * Real.pi * I * k) :
    ∫ x in Icc (0 : ℝ) P, exp (c * x) = if k = 0 then (P : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  split_ifs with hk
  · subst hk
    have hc0 : c = 0 := by simpa [hP'] using hc
    simp [hc0]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
        have := Real.pi_pos.ne'
        simp [hk, I_ne_zero, this]
      exact this (by simpa using hc.symm)
    rw [integral_exp_mul_complex hc0, hc]
    have h1 : exp (2 * Real.pi * I * k) = 1 := by
      rw [show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    simp [h1]

private def character_function (M : ℕ) (k : ℤ) (n : upper_triangle_indices g → ℤ) (v : ℝ × (upper_triangle_indices g → ℝ)) : ℂ :=
  exp (k * I * v.1) * ∏ p, exp (2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p)

private def normalization_factor (M : ℕ) (n : upper_triangle_indices g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (n p : ℂ) * (half_indicator_diag g p * I) / (M : ℂ) ^ 2)

private lemma character_continuous (M : ℕ) (k : ℤ) (n : upper_triangle_indices g → ℤ) :
    Continuous (character_function M k n) := by
  unfold character_function
  fun_prop

private lemma character_unit_norm_gaussian_theta_transformations (M : ℕ) (k : ℤ) (n : upper_triangle_indices g → ℤ) (v : ℝ × (upper_triangle_indices g → ℝ)) :
    ‖character_function M k n v‖ = 1 := by
  simp only [character_function, norm_mul, norm_prod]
  have h1 : ‖exp (k * I * v.1)‖ = 1 := by
    rw [show (k : ℂ) * I * v.1 = ((k * v.1 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [show 2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p = ((2 * Real.pi * n p / M ^ 2 * v.2 p : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private lemma character_at_zero_gaussian_theta_transformations (M : ℕ) (k : ℤ) (n : upper_triangle_indices g → ℤ) : character_function M k n 0 = 1 := by
  simp [character_function]

private lemma fourier_exponent_map_continuity : Continuous (fourier_exponent_map (g := g)) := by
  refine continuous_pi fun t => ?_
  cases t with
  | none => simp only [fourier_exponent_map, Option.elim]; fun_prop
  | some p => simp only [fourier_exponent_map, Option.elim]; fun_prop

private lemma character_shift_identity (M d d₀ : ℕ) (m m₀ : upper_triangle_indices g → ℤ)
    (v : ℝ × (upper_triangle_indices g → ℝ)) :
    theta_exponential_factor M d m (fourier_exponent_map v) * exp (-(d₀ * v.1 * I)) *
        exp (-(2 * Real.pi * I * ∑ p, (m₀ p : ℂ) * (v.2 p + half_indicator_diag g p * I) / (M : ℂ) ^ 2)) =
      normalization_factor M (m - m₀) * character_function M ((d : ℤ) - d₀) (m - m₀) v := by
  simp only [theta_exponential_factor, fourier_exponent_map, normalization_factor, character_function, Option.elim, ← exp_nat_mul, ← exp_sum,
    ← exp_add]
  congr 1
  have hs : ∑ p, (m p : ℂ) * (v.2 p + half_indicator_diag g p * I) / (M : ℂ) ^ 2 -
      ∑ p, (m₀ p : ℂ) * (v.2 p + half_indicator_diag g p * I) / (M : ℂ) ^ 2 =
      ∑ p, ((m - m₀) p : ℂ) * (half_indicator_diag g p * I) / (M : ℂ) ^ 2 +
        ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ∑ p, 2 * Real.pi * I * ((m - m₀) p : ℂ) / (M : ℂ) ^ 2 * v.2 p =
      2 * Real.pi * I * ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht]
  push_cast
  linear_combination (2 * Real.pi * I) * hs

private lemma character_orthogonality_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (d d₀ : ℕ) (m m₀ : upper_triangle_indices g → ℤ) :
    ∫ v in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : upper_triangle_indices g → ℝ) (fun _ => (M : ℝ) ^ 2),
        character_function M ((d : ℤ) - d₀) (m - m₀) v =
      if d = d₀ ∧ m = m₀ then ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangle_indices g)) : ℝ) : ℂ)
      else 0 := by
  simp only [character_function]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun θ : ℝ => exp ((((d : ℤ) - d₀ : ℤ) : ℂ) * I * θ))
    (fun X : upper_triangle_indices g → ℝ => ∏ p, exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * X p)),
    ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun p (x : ℝ) => exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x))]
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := integral_exp_periodic (P := 2 * Real.pi) (by positivity) ((d : ℤ) - d₀)
    (c := (((d : ℤ) - d₀ : ℤ) : ℂ) * I) (by push_cast; ring)
  have h2 : ∀ p, ∫ x in Icc (0 : ℝ) ((M : ℝ) ^ 2), exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x) =
      if (m - m₀) p = 0 then (((M : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun p =>
    integral_exp_periodic hP _ (by push_cast; field_simp)
  simp only [Pi.zero_apply]
  rw [h1]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  by_cases hd : d = d₀
  · by_cases hm : m = m₀
    · subst hd hm
      simp [Finset.prod_const, pow_mul]
    · have : ¬ ∀ i, (m - m₀) i = 0 := fun h => hm (funext fun i => sub_eq_zero.mp (h i))
      simp only [this, hm, and_false, ↓reduceIte, mul_zero]
  · have : ¬ ((d : ℤ) - d₀ = 0) := by omega
    simp [this, hd]

private lemma basis_eval_zero_eq_one (M : ℕ) : normalization_factor (g := g) M 0 = 1 := by
  simp [normalization_factor]

theorem fourier_coefficient_extraction {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g} {I : Type} {d : I → ℕ}
    {m : I → upper_triangle_indices g → ℤ} {a : I → ℂ} (hm : ∀ i, subadditivity_condition_gaussian_theta_transformations (m i))
    (hfin : ∀ D B : ℕ, {i | d i ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (m i) ≤ B}.Finite)
    (hF : ∀ x : invertible_matrix_opens g, HasSum (fun i => a i * theta_exponential_factor M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * theta_exponential_factor M (d i) (m i) x.1‖) (d₀ : ℕ) (m₀ : upper_triangle_indices g → ℤ) :
    fourier_transform_linear_map M d₀ m₀ F = ∑' i, if d i = d₀ ∧ m i = m₀ then a i else 0 := by
  classical
  set B : Set (ℝ × (upper_triangle_indices g → ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : upper_triangle_indices g → ℝ) (fun _ => (M : ℝ) ^ 2) with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set w : I → ℂ := fun i => a i * normalization_factor M (m i - m₀) with hw
  set φ : I → ℝ × (upper_triangle_indices g → ℝ) → ℂ := fun i => character_function M ((d i : ℤ) - d₀) (m i - m₀) with hφ
  have hint : ∀ v, fourier_integrand M d₀ m₀ F v = ∑' i, w i * φ i v := by
    intro v
    have ratio_le_sum_cross := (hF ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩).1.tsum_eq
    simp only [fourier_integrand]
    rw [show smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F (fourier_exponent_map v) = F.1 ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩ from
      smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨_, fourier_exponent_in_space v⟩, ← ratio_le_sum_cross, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    simp only [hw, hφ]
    rw [mul_assoc (a i) (normalization_factor M (m i - m₀)), ← character_shift_identity]
    ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℂ, ∀ i, w i = a i * theta_exponential_factor M (d i) (m i) (fourier_exponent_map 0) * K0 := by
    refine ⟨exp (-(d₀ * ((0 : ℝ × (upper_triangle_indices g → ℝ)).1 : ℂ) * Complex.I)) *
      exp (-(2 * Real.pi * Complex.I * ∑ p, (m₀ p : ℂ) *
        (((0 : ℝ × (upper_triangle_indices g → ℝ)).2 p : ℂ) + half_indicator_diag g p * Complex.I) / (M : ℂ) ^ 2)), fun i => ?_⟩
    have := character_shift_identity M (d i) d₀ (m i) m₀ 0
    rw [character_at_zero_gaussian_theta_transformations, mul_one] at this
    simp only [hw]
    rw [← this]
    ring
  have hws : Summable fun i => ‖w i‖ := by
    refine ((hF ⟨fourier_exponent_map 0, fourier_exponent_in_space 0⟩).2.mul_right ‖K0‖).congr fun i => ?_
    rw [hK0 i, norm_mul (a i * _)]
  set s := Function.support w with hs
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : s.Countable := hws.of_norm.countable_support
  have : Countable s := aeval_homogeneous_scalar_mul_polynomial_kernel_quotient.to_subtype
  have hsub : ∀ v, ∑' j : s, w j * φ j v = ∑' i, w i * φ i v := fun v =>
    tsum_subtype_eq_of_support_subset (f := fun i => w i * φ i v) (Function.support_mul_subset_left _ _)
  have hInt : ∀ j : s, Integrable (fun v => w j * φ j v) (volume.restrict B) := fun j =>
    (continuous_const.mul (character_continuous _ _ _)).continuousOn.integrableOn_compact hBc
  have h_intro_19 : Summable fun j : s => ∫ v in B, ‖w j * φ j v‖ := by
    refine ((hws.subtype s).mul_left (volume.real B)).congr fun j => ?_
    simp [hφ, character_unit_norm_gaussian_theta_transformations, integral_const]
  have hN : ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangle_indices g)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangle_indices g)) := by positivity
    exact_mod_cast this.ne'
  have hS : (fun i => if d i = d₀ ∧ m i = m₀ then a i else 0).support ⊆ s := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hs, hw, hi.1.2, basis_eval_zero_eq_one, hi.2]
  rw [show fourier_transform_linear_map M d₀ m₀ F = ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangle_indices g)) : ℝ) : ℂ)⁻¹ *
      ∫ v in B, fourier_integrand M d₀ m₀ F v from rfl]
  simp_rw [hint, ← hsub]
  rw [← integral_tsum_of_summable_integral_norm hInt h_intro_19, ← tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset hS]
  refine tsum_congr fun j => ?_
  have hj := character_orthogonality_gaussian_theta_transformations hM (d j) d₀ (m j) m₀
  rw [← hB] at hj
  rw [integral_const_mul, hφ]
  simp only
  rw [hj]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    simp only [hw, h2, sub_self, basis_eval_zero_eq_one]
    field_simp
  · simp

theorem admissible_series_representability.fourier_coefficient_in_subfield {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : admissible_series_representability L M F) (d : ℕ) (m : upper_triangle_indices g → ℤ) : fourier_transform_linear_map M d m F ∈ L := by
  classical
  obtain ⟨J, d', m', a, h_a_le_l, hm, hfin, hF'⟩ := hF
  rw [fourier_coefficient_extraction hM hm hfin hF' d m]
  have bilinear_form_sub_left := hfin d (diagonal_sum_gaussian_theta_transformations_3 m).toNat
  rw [tsum_eq_sum (s := bilinear_form_sub_left.toFinset) fun i hi => ?_]
  · exact Subfield.sum_mem _ fun i _ => by
      split_ifs
      exacts [h_a_le_l i, L.zero_mem]
  · simp only [Set.Finite.mem_toFinset] at hi
    simp only [ite_eq_right_iff, and_imp]
    rintro h1 rfl
    exact absurd ⟨h1.le, Int.self_le_toNat _⟩ hi

theorem admissible_series_representability.fourier_coefficient_vanishes_for_non_admissible {L : Subfield ℂ} {M : ℕ} (hM : 0 < M)
    {F : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability L M F) (d : ℕ) {m : upper_triangle_indices g → ℤ} (hm : ¬ subadditivity_condition_gaussian_theta_transformations m) :
    fourier_transform_linear_map M d m F = 0 := by
  obtain ⟨J, d', m', a, -, hm', hfin, hF'⟩ := hF
  rw [fourier_coefficient_extraction hM hm' hfin hF' d m]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp only [ite_eq_right_iff, and_imp]
  rintro - rfl
  exact absurd (hm' i) hm

theorem admissible_series_representability.fourier_series_converges_to_F {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : admissible_series_representability L M F) (x : invertible_matrix_opens g) :
    HasSum (fun q : ℕ × (upper_triangle_indices g → ℤ) => fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1) (F.1 x) ∧
      Summable fun q : ℕ × (upper_triangle_indices g → ℤ) => ‖fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1‖ := by
  classical
  obtain ⟨J, d, m, a, -, hm, hfin, hF'⟩ := hF
  set φ : J → ℕ × (upper_triangle_indices g → ℤ) := fun i => (d i, m i) with hφ
  set f : J → ℂ := fun i => a i * theta_exponential_factor M (d i) (m i) x.1 with hf
  have hsum : Summable fun i => ‖f i‖ := (hF' x).2
  have last_component_3 : ∀ q : ℕ × (upper_triangle_indices g → ℤ),
      ∑' b : φ ⁻¹' {q}, f b = fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1 := by
    intro q
    have hq : ∀ b : φ ⁻¹' {q}, d b = q.1 ∧ m b = q.2 := fun b => Prod.ext_iff.mp b.2
    calc ∑' b : φ ⁻¹' {q}, f b = ∑' b : φ ⁻¹' {q}, a b * theta_exponential_factor M q.1 q.2 x.1 :=
          tsum_congr fun b => by
            show a b * theta_exponential_factor M (d b) (m b) x.1 = _
            rw [(hq b).1, (hq b).2]
      _ = ∑' i, (φ ⁻¹' {q}).indicator (fun i => a i * theta_exponential_factor M q.1 q.2 x.1) i :=
          tsum_subtype (φ ⁻¹' {q}) (fun i => a i * theta_exponential_factor M q.1 q.2 x.1)
      _ = ∑' i, (if d i = q.1 ∧ m i = q.2 then a i else 0) * theta_exponential_factor M q.1 q.2 x.1 := by
          refine tsum_congr fun i => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hφ, Prod.ext_iff]
          split_ifs <;> simp
      _ = _ := by rw [fourier_coefficient_extraction hM hm hfin hF' q.1 q.2, tsum_mul_right]
  have h1 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, f b) (F.1 x) := (hF' x).1.tsum_fiberwise φ
  have h2 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, ‖f b‖) (∑' i, ‖f i‖) := hsum.hasSum.tsum_fiberwise φ
  refine ⟨by simpa only [last_component_3] using h1, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h2.summable
  rw [← last_component_3 q]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

theorem admissible_series_representability.fourier_coefficients_determine_F {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability ⊤ M F)
    (h : ∀ d m, fourier_transform_linear_map M d m F = 0) : F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (hF.fourier_series_converges_to_F hM x).1
  simp only [h, zero_mul] at hx
  rw [hx.unique hasSum_zero]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.sieve_weight_constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.triangle_wave_identity

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

def fract_product_half (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma fract_product_half_equals_triangle_wave : fract_product_half = triangle_wave_identity.swap_flag := rfl

private lemma coefficients_A_values : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma coefficients_A_positive_bounded (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := coefficients_A_values
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma ev_formula_via_floors (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma ev_explicit_floor_values (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := coefficients_A_values
  refine ⟨?_, ?_, ?_⟩ <;> rw [ev_formula_via_floors, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem sum_ev_equals_twice_floor_sum_plus_three (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [ev_formula_via_floors, Fin.sum_univ_three]
  ring

theorem sum_ev_is_odd (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [sum_ev_equals_twice_floor_sum_plus_three]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem ev_pairwise_lower_bound {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (coefficients_A_positive_bounded u).1.le hx.le)
  have h_lift_preserves_pair : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [ev_formula_via_floors, ev_formula_via_floors]
  linarith

theorem nonneg_sieve_constructions (x : ℝ) : 0 ≤ residual_half_max x := by
  unfold residual_half_max
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem upper_bound_sieve_constructions {x : ℝ} (hx : 0 ≤ x) : residual_half_max x ≤ x / 2 := by
  unfold residual_half_max
  have hs : 0 ≤ ∑ v, |complement_weight v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |complement_weight v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma floor_A_over_x_zero_for_large_x {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := coefficients_A_positive_bounded u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem ev_equals_one_for_large_x {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [ev_formula_via_floors]
  simp [floor_A_over_x_zero_for_large_x hx]

private lemma formula_above_two_fifths {x : ℝ} (hx : 2 / 5 < x) :
    residual_half_max x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := coefficients_A_values
  unfold residual_half_max
  simp only [Fin.sum_univ_three, ev_equals_one_for_large_x hx, complement_weight, h0, h1, h2]
  norm_num
  ring_nf

theorem eq_zero_above_one {x : ℝ} (hx : 1 ≤ x) : residual_half_max x = 0 := by
  rw [formula_above_two_fifths (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem eq_zero_in_interval {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : residual_half_max x = 0 := by
  rw [formula_above_two_fifths h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem pos_implies_bounds {x : ℝ} (hx : 2 / 5 < x) (h : 0 < residual_half_max x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [eq_zero_in_interval hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [eq_zero_above_one (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma floor_double_eq_half_floor_double (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have q_bracket_bound : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have pm_identity : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast q_bracket_bound
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast pm_identity
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem ev_image_finite_and_bounded {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := ev_explicit_floor_values x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [floor_double_eq_half_floor_double ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have omega1_relation : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have place_log_norm_bound : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have eval_sum_result : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem scaling_identity_sieve_constructions {x : ℝ} (hx : 0 < x) :
    residual_half_max x = x * (2 * fract_product_half (2 * (1 / (5 * x))) + fract_product_half (1 / (5 * x)) + fract_product_half (5 * (1 / (5 * x))) -
      2 * fract_product_half (3 * (1 / (5 * x))) - fract_product_half (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := ev_explicit_floor_values x
  obtain ⟨h0, h1, h2⟩ := coefficients_A_values
  rw [fract_product_half_equals_triangle_wave, ← triangle_wave_identity.identity_all_reals y]
  unfold residual_half_max
  simp only [Fin.sum_univ_three, e0, e1, e2, complement_weight, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def def_sieve_constructions (x : ℝ) : ℝ :=
  2 * fract_product_half (2 * (1 / (5 * x))) + fract_product_half (1 / (5 * x)) + fract_product_half (5 * (1 / (5 * x))) -
    2 * fract_product_half (3 * (1 / (5 * x))) - fract_product_half (4 * (1 / (5 * x)))

private lemma fract_product_half_at_zero_is_zero : fract_product_half 0 = 0 := by
  simp [fract_product_half]

private lemma div_x_eq {x : ℝ} (hx : 0 ≤ x) : residual_half_max x / x = def_sieve_constructions x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [def_sieve_constructions, fract_product_half_at_zero_is_zero]
  · rw [scaling_identity_sieve_constructions h, def_sieve_constructions]
    field_simp

private lemma as_combination : def_sieve_constructions = fun x => 2 * triangle_wave_identity.swap_flag (2 / 5 / x) + triangle_wave_identity.swap_flag (1 / 5 / x) +
    triangle_wave_identity.swap_flag (1 / x) - 2 * triangle_wave_identity.swap_flag (3 / 5 / x) - triangle_wave_identity.swap_flag (4 / 5 / x) := by
  funext x
  unfold def_sieve_constructions
  rw [fract_product_half_equals_triangle_wave, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma interval_integrable_sieve_constructions (a b : ℝ) : IntervalIntegrable def_sieve_constructions volume a b := by
  rw [as_combination]
  exact (((((triangle_wave_identity.triangle_wave_composition_interval_integrable _ a b).const_mul 2).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ a b)).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ a b)).sub
    ((triangle_wave_identity.triangle_wave_composition_interval_integrable _ a b).const_mul 2)).sub (triangle_wave_identity.triangle_wave_composition_interval_integrable _ a b)

private lemma integral_zero_one : ∫ x in (0 : ℝ)..1, def_sieve_constructions x = combined_subspace := by
  rw [as_combination]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [triangle_wave_identity.integral_zero_to_one_decomposition (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      triangle_wave_identity.integral_zero_to_one_decomposition (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      triangle_wave_identity.integral_zero_to_one_decomposition (by norm_num : (0 : ℝ) < 1) le_rfl,
      triangle_wave_identity.integral_zero_to_one_decomposition (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      triangle_wave_identity.integral_zero_to_one_decomposition (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := coefficients_A_values
    simp only [combined_subspace, complement_weight, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _
    | exact (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _).const_mul 2
    | exact (((triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _).const_mul 2).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _)).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _)
    | exact ((((triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _).const_mul 2).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _)).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _)).sub
        ((triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _).const_mul 2)
    | exact ((triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _).const_mul 2).add (triangle_wave_identity.triangle_wave_composition_interval_integrable _ _ _)

theorem integral_over_x_lower_bound {ε : ℝ} (hε : 0 < ε) : combined_subspace - ε ≤ ∫ x in Set.Ioc ε 1, residual_half_max x / x := by
  have height_zero_one_bound_2 : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => residual_half_max x / x) def_sieve_constructions (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le height_zero_one_bound_2] at hx
    exact div_x_eq hx.1
  have hI : ∫ x in (0 : ℝ)..1, residual_half_max x / x = combined_subspace := by
    rw [intervalIntegral.integral_congr hfe, integral_zero_one]
  have hint : IntervalIntegrable (fun x => residual_half_max x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le height_zero_one_bound_2]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le height_zero_one_bound_2).mp (interval_integrable_sieve_constructions 0 1)).congr_fun
      (fun x hx => (div_x_eq hx.1.le).symm) measurableSet_Ioc
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x : ℝ, 0 ≤ x → residual_half_max x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [upper_bound_sieve_constructions h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ residual_half_max x / x := fun x hx => div_nonneg (nonneg_sieve_constructions x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have h_eps_def : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le height_zero_one_bound_2]
      exact ⟨hε.le, h1.le⟩
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h_eps_def)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc h_eps_def Set.right_mem_uIcc)
    have bound_add_diophantine_approximation_bounds_7 := intervalIntegral.integral_add_adjacent_intervals kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi1
    have htail : ∫ x in (0 : ℝ)..ε, residual_half_max x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le kernel_preservation_bounded_height_polynomials_and_eigenform_exi intervalIntegrable_const
        (fun x hx => homogeneous_poly_eval_bound_galois_valuation_analytic_structure x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, residual_half_max x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : combined_subspace ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on height_zero_one_bound_2 hint intervalIntegrable_const
        (fun x hx => homogeneous_poly_eval_bound_galois_valuation_analytic_structure x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end spectral_character_approximation.Filter

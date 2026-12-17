module
public import Proofs.canonical_height_lower_bound
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace valuation_height_bounds_4

open Real Filter Topology WeierstrassCurve

private lemma log_height_bound_nonneg (A B : ℤ) : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma canonical_height_nonneg (hL : canonical_height_convergence) {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0)
    (P : elliptic_curve_points_type A B) : 0 ≤ canonical_height_valuation_height_bounds_5_3 P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma bounded_set_finite_valuation_height_bounds_5 (J₀ : ℝ) : {p : ℤ × ℤ | log_height_bound_valuation_height_bounds_5_3 p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : log_height_bound_valuation_height_bounds_5_3 a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma height_lower_bound_near_zero (hL : canonical_height_convergence) (hC : height_naive_approximation_bound)
    (morphism_evaluation_at_points : height_torsion_characterization) {A B : ℤ} (hΔ : elliptic_curve_discriminant A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → ε ≤ canonical_height_valuation_height_bounds_5_3 P := by
  obtain ⟨C, h_span_ideal⟩ := hC
  let S : Set (elliptic_curve_points_type A B) := {P | ¬ IsOfFinAddOrder P ∧ canonical_height_valuation_height_bounds_5_3 P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (weierstrass_curve_from_int A B).toAffine (1 + C * log_height_bound_valuation_height_bounds_5_3 A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (h_span_ideal A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * log_height_bound_valuation_height_bounds_5_3 A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < canonical_height_valuation_height_bounds_5_3 P := fun P hP ↦
    (canonical_height_nonneg hL hΔ P).lt_of_ne fun h ↦ hP.1 ((morphism_evaluation_at_points A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ canonical_height_valuation_height_bounds_5_3 P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε epsilon_minus_one_mem hε2 P hP
  by_cases h : canonical_height_valuation_height_bounds_5_3 P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem main_result_44 : composite_prop_definition_valuation_height_bounds_5 := by
  intro hL hC morphism_evaluation_at_points h_intro_vars
  obtain ⟨c₁, J₀, hc₁, h_vanishing_graded⟩ := h_intro_vars
  let I : Set (ℤ × ℤ) := {p | elliptic_curve_discriminant p.1 p.2 ≠ 0 ∧ log_height_bound_valuation_height_bounds_5_3 p.1 p.2 < J₀}
  have hI : I.Finite := (bounded_set_finite_valuation_height_bounds_5 J₀).subset fun p hp ↦ hp.2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : elliptic_curve_points_type p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ canonical_height_valuation_height_bounds_5_3 P :=
    hI.eventually_all.2 fun p hp ↦ height_lower_bound_near_zero hL hC morphism_evaluation_at_points hp.1
  obtain ⟨m, hm, floor_log_pos⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and self_mem_nhdsWithin).exists
  have h_m_pos : 0 < m := floor_log_pos
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos h_m_pos hK), fun A B hΔ h_main_bound_2 P hP ↦ ?_⟩
  have left_kernel_of_one_minus_eps := log_height_bound_nonneg A B
  by_cases h_det_norm_lower_bound : J₀ ≤ log_height_bound_valuation_height_bounds_5_3 A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) left_kernel_of_one_minus_eps).trans (h_vanishing_graded A B hΔ h_main_bound_2 h_det_norm_lower_bound P hP)
  · rw [not_le] at h_det_norm_lower_bound
    calc min c₁ (m / max J₀ 1) * log_height_bound_valuation_height_bounds_5_3 A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (h_det_norm_lower_bound.le.trans (le_max_left _ _)) left_kernel_of_one_minus_eps
            (div_pos h_m_pos hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ canonical_height_valuation_height_bounds_5_3 P := hm (A, B) ⟨hΔ, h_det_norm_lower_bound⟩ P hP

end valuation_height_bounds_4

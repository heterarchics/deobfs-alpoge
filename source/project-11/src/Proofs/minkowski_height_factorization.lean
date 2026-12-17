import Proofs.weil_height_norm_bounds
import Proofs.valuation_height_bounds_2
import Proofs.ideal_archimedean_bound
import Proofs.index_type_convenience

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open _root_.NumberField Module

private theorem regulator_nonneg_weil_height_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem algebraic_integer_factorization_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
        F ∧
      bounded_height_framework.height_bound_monomial_system.log_house (y * ζ ^ r) ≤ log_abs_norm_weil_height_bounds y / finrank ℚ F + r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      bounded_height_framework.height_bound_monomial_system.log_house α ≤ bounded_height_framework.height_bound_monomial_system.log_house y / r + finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h_log_d_le_e := regulator_nonneg_weil_height_bounds F
  have hN := (weil_height_bounds y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (log_abs_norm_weil_height_bounds y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have place_log_norm_eq : ∀ w, (r : ℝ) * g w = log_abs_norm_weil_height_bounds y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have h_weighted_sum_zero : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (log_abs_norm_weil_height_bounds y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, sum_mult_log_eq_weil_height y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, zeta_nonneg, hζ⟩ := ideal_element_archimedean_bound (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, h_weighted_sum_zero, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast zeta_nonneg
  have zeta_pos_x : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have log_zeta_bound : ∀ w, Real.log (w (ζ : F)) ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (zeta_pos_x w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, norm_rho_w_lt⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + g w) := ⟨_, fun _ ↦ rfl⟩
  have h_delta_bound_2 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [norm_rho_w_lt]
    exact sub_nonpos.2 (log_zeta_bound w)
  have h_threshold : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h_delta_bound_2 w)
  have h_zeta_pow : log_abs_norm_weil_height_bounds ζ = finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [norm_rho_w_lt]; ring
    rw [← sum_mult_log_eq_weil_height ζ zeta_nonneg, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h_weighted_sum_zero, ← Finset.sum_mul, hm, add_zero]
  have h_weighted_sum_bound_2 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ h_threshold w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (h_delta_bound_2 w)).trans_eq (one_mul _)
  have h_log_card_bound_2 : log_abs_norm_weil_height_bounds ζ ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    rw [h_zeta_pow]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ h_threshold w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have h_zeta_eq : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 zeta_nonneg)
  have h_log_norm_height : Real.log |(s : ℝ)| = log_abs_norm_weil_height_bounds ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, h_zeta_eq, h_log_norm_height ▸ h_log_card_bound_2, ?_, ?_⟩
  · refine height_bound_from_places_weil_height_bounds _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le h_log_d_le_e)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (zeta_pos_x w) r)),
      Real.log_mul hwy.ne' (pow_pos (zeta_pos_x w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (log_zeta_bound w) hr'.le
    rw [mul_add, place_log_norm_eq] at h
    linear_combination h
  · refine height_bound_from_places_weil_height_bounds _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le h_log_d_le_e)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← h_zeta_eq, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have h_pos_infinite_place : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have h_log_norm_split : Real.log (w (α : F)) = log_abs_norm_weil_height_bounds ζ - Real.log (w (ζ : F)) := by
      rw [← h_log_norm_height, ← hw, Real.log_mul (zeta_pos_x w).ne' h_pos_infinite_place.ne']
      ring
    have h_approx_bound_5 : -g w ≤ bounded_height_framework.height_bound_monomial_system.log_house y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - log_abs_norm_weil_height_bounds y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_place_le_height y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp h_pos_infinite_place, h_log_norm_split, h_zeta_pow]
    linear_combination h_weighted_sum_bound_2 w + h_approx_bound_5 + h_log_d_le_e + norm_rho_w_lt w

end multivariate_polynomial_homogeneous.weil_height_bounds_2

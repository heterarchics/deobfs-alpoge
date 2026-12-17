module
public import Proofs.hecke_period_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace chain_implies_subconvexity

theorem log_sq_bound_by_power_valuation_height_bounds_5_3 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have h_d2_x_zero : 0 < 2 * x := by linarith
  have nonvanishing_log_representation : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_d2_x_zero.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_d2_x_zero, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ nonvanishing_log_representation h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem period_lattice_positive_discriminant {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  unfold curve_invariant_max_norm
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h_a4_ne_zero : W.c₄ = 0 := by
    by_contra kernel_nonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using kernel_nonzero)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have a6_ne_zero : W.c₆ = 0 := by
    by_contra kernel_nonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using kernel_nonzero)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h_a4_ne_zero, a6_ne_zero] at hrel
  apply hΔ
  omega

theorem mapped_curve_height_upper_bound (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold curve_invariant_max_norm
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end chain_implies_subconvexity

open chain_implies_subconvexity

theorem chain_implies_subconvexity_main_theorem : chain_implies_subconvexity := by
  intro hLE hCB h_le_3 hML h_mem_ideal_2 theta_in_nonunits h_extra_bound_2 h_log_height_5 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := theta_in_nonunits (δ / 3) (by positivity)
  obtain ⟨C₃, nd_coeff_result⟩ := h_log_height_5 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := log_sq_bound_by_power_valuation_height_bounds_5_3 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, exists_orthogonal_nilpotent_element, hper, hM, hcoeff⟩
  have hE := hLE W hΔ exists_orthogonal_nilpotent_element
  have hN := h_le_3 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, h_witness_41, next_witness⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_obtain_mid⟩ := h_mem_ideal_2 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff next_witness
  refine ⟨c, D, hc1, next_witness, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have omega1_relation : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h_witness_41 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : peterson_norm_squared f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := period_lattice_positive_discriminant hΔ
  have hNM : (curve_radical_bound W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_s_le_bound : S ≤ max C₃ 1 * (curve_radical_bound W : ℝ) ^ (6 + 2 * δ) :=
    (mapped_curve_height_upper_bound W).trans ((nd_coeff_result W hΔ exists_orthogonal_nilpotent_element).trans (by gcongr; exact le_max_left _ _))
  have c6_norm_bound : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (curve_radical_bound W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (curve_radical_bound W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := h_extra_bound_2 _ L hper
  have h_u_pos : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have rpow_neg_pos : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_num_ne_zero : 0 < period_lattice_covolume L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * period_lattice_covolume L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * period_lattice_covolume L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * period_lattice_covolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f := h_obtain_mid
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have house_pow_le_pow_house : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add omega1_relation, ← Real.rpow_add omega1_relation]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * period_lattice_covolume L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * period_lattice_covolume L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← house_pow_le_pow_house]
      ring

end valuation_height_bounds_4

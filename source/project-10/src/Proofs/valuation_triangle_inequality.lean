module
public import Proofs.local_embedding_valuation_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L]

theorem valuation_one_near_one.valuation_strict_triangle_inequality {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {x y : L} {s : Γ} (hx : v x ≤ s) (hy : ¬ v y ≤ s) : ¬ v (x + y) ≤ s := by
  intro h
  apply hy
  have hxy : x + y - x = y := by ring
  calc v y = v (x + y - x) := by rw [hxy]
    _ ≤ max (v (x + y)) (v x) := v.map_sub _ _
    _ ≤ s := max_le h hx

theorem mul_le_mul_left_ordered_group {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (a : Γ) {b c : Γ}
    (h : b ≤ c) : a * b ≤ a * c := by
  gcongr

theorem valuation_power_characterization_local_embedding_approximation (w : well_typed_assignment L) (q n : ℕ) (y : L) :
    valuation_le_power_local_embedding_approximation w q (n : ℤ) y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ n := by
  unfold valuation_le_power_local_embedding_approximation
  rw [zpow_natCast, map_pow]

theorem g_interpolation_def : step_approximation_condition := by
  intro L _ _ G _ w q C r f g₀ C₀ hq hint hC
  set v := w.valuation L
  set t := v (q : L) with ht
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rw [ht, Valuation.ne_zero_iff]
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero
  have height_eq_one_when_in_ring : t ≤ 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    simpa using h
  have h0 : ∀ j g, v (f j g) ≤ 1 := fun j g => by
    have h := hint j g
    unfold valuation_le_power_local_embedding_approximation at h
    simpa using h
  have hC' : ∀ j, ∃ g, ¬ v (f j g) ≤ t ^ C := fun j => by
    obtain ⟨g, hg⟩ := hC j
    exact ⟨g, fun h => hg ((valuation_power_characterization_local_embedding_approximation w q C _).mpr h)⟩
  have complex_sign_to_zmod2 : ∀ j h (n : ℕ) (g : G), f j (g₀ + q ^ C₀ • (h + q ^ n • g)) =
      f j (g₀ + q ^ C₀ • h) + (q : L) ^ (C₀ + n) * f j g := by
    intro j h n g
    rw [smul_add, smul_smul, ← pow_add, ← add_assoc, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  have step : ∀ m, m ≤ r → ∃ h : G, ∀ j : Fin r, j.val < m →
      ¬ v (f j (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + m * C) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hm)
      have exp_nilpotent_intertiner : C₀ + (m + 1) * C = C₀ + m * C + C := by ring
      have hmono : t ^ (C₀ + (m + 1) * C) ≤ t ^ (C₀ + m * C) :=
        pow_le_pow_right_of_le_one' height_eq_one_when_in_ring (by rw [exp_nilpotent_intertiner]; exact Nat.le_add_right _ _)
      let valuation_ratio_of_bases : Fin r := ⟨m, hm⟩
      by_cases h_hom_bound : v (f valuation_ratio_of_bases (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + (m + 1) * C)
      · obtain ⟨g, hg⟩ := hC' valuation_ratio_of_bases
        refine ⟨h + q ^ (m * C) • g, fun j hj => ?_⟩
        rw [complex_sign_to_zmod2]
        have log_height_bound : v ((q : L) ^ (C₀ + m * C) * f j g) = t ^ (C₀ + m * C) * v (f j g) := by
          rw [map_mul, map_pow]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · intro hle
          have h_j_bound_2 : v ((q : L) ^ (C₀ + m * C) * f j g) ≤ t ^ (C₀ + m * C) := by
            rw [log_height_bound]
            calc t ^ (C₀ + m * C) * v (f j g) ≤ t ^ (C₀ + m * C) * 1 := 
                mul_le_mul_left_ordered_group _ (h0 j g)
              _ = t ^ (C₀ + m * C) := mul_one _
          have h1 := valuation_one_near_one.valuation_strict_triangle_inequality v h_j_bound_2 (hh j hlt)
          rw [add_comm] at h1
          exact h1 (hle.trans hmono)
        · have hj' : j = valuation_ratio_of_bases := Fin.ext heq
          subst hj'
          have h_det_norm_lower_bound : ¬ v ((q : L) ^ (C₀ + m * C) * f valuation_ratio_of_bases g) ≤ t ^ (C₀ + (m + 1) * C) := by
            rw [log_height_bound, exp_nilpotent_intertiner, pow_add t (C₀ + m * C) C]
            intro hle
            apply hg
            have hinv : (t ^ (C₀ + m * C))⁻¹ * t ^ (C₀ + m * C) = 1 :=
              inv_mul_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg)
            calc v (f valuation_ratio_of_bases g) = (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * v (f valuation_ratio_of_bases g)) := by
                  rw [← mul_assoc, hinv, one_mul]
              _ ≤ (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * t ^ C) := 
                  mul_le_mul_left_ordered_group _ hle
              _ = t ^ C := by rw [← mul_assoc, hinv, one_mul]
          exact valuation_one_near_one.valuation_strict_triangle_inequality v h_hom_bound h_det_norm_lower_bound
      · refine ⟨h, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact fun hle => hh j hlt (hle.trans hmono)
        · have hj' : j = valuation_ratio_of_bases := Fin.ext heq
          subst hj'
          exact h_hom_bound
  obtain ⟨h, hh⟩ := step r le_rfl
  refine ⟨h, fun j => ?_⟩
  have hcast : ((C₀ : ℤ) + (r : ℤ) * (C : ℤ)) = ((C₀ + r * C : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, valuation_power_characterization_local_embedding_approximation]
  exact hh j j.isLt

end bounded_height_framework.height_bound_implications.Loc

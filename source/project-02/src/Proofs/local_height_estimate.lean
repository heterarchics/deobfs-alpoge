module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

namespace combinatorial_data_structure
variable {γ Φ B : Type} {s : ℕ} {F : Type} [Field F]

theorem log_of_construction_eq_linear_combination (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (κ : combinatorial_data_structure Φ B s) (l D : ℕ) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (frame_derivative_formula : ∀ g, v g * v (𝓜.inv g) = 1) :
    Real.log (w (κ.modified_energy_functional 𝓜 l D v u)) = l * Real.log (w (v (𝓜.lattice_elem_from_scalars κ.frame))) + D * Real.log (w (v κ.top)) +
      κ.N * -Real.log (w (u κ.side : F)) := by
  have kernel_nonzero : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using frame_derivative_formula g
  have ha : 0 < w (v (𝓜.lattice_elem_from_scalars κ.frame)) := w.pos_iff.2 (kernel_nonzero _)
  have hb : 0 < w (v κ.top) := w.pos_iff.2 (kernel_nonzero _)
  have hc : 0 < w (u κ.side : F) := w.pos_iff.2 (Units.ne_zero _)
  simp only [modified_energy_functional, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (mul_pos (pow_pos ha _) (pow_pos hb _)).ne' (pow_pos (inv_pos.2 hc) _).ne',
    Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]

theorem bounded_by_one_under_valuation_conditions (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (κ : combinatorial_data_structure Φ B s) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (frame_derivative_formula : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v κ.top))
    (hu : w (u κ.side : F) ≤ 1)
    (h₁ : ∀ i, w (v (𝓜.fr κ.frame i)) * w (u κ.side : F) ^ (-κ.e i) ≤ 1)
    (h₂ : ∀ i, w (u κ.side : F) ^ (κ.e i + κ.ε) ≤ w (v (𝓜.fr κ.frame i))) :
    ∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1 := by
  have kernel_nonzero : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using frame_derivative_formula g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (kernel_nonzero g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, frame_derivative_formula g, map_one])
  have hf1 : 1 ≤ w (v κ.top) := by
    have h := hf (𝓜.inv κ.top)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos κ.top).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos κ.top]
  rintro ((_ | g) | (_ | i) | i)
  · simp only [sub_fin_succ, Sum.elim_inl, Option.elim, one_mul, hinv]
    exact inv_le_one_of_one_le₀ hf1
  · simp only [sub_fin_succ, Sum.elim_inl, Option.elim, map_mul, hinv]
    rw [← div_eq_mul_inv, div_le_one (hpos _)]
    exact hf g
  · simpa only [sub_fin_succ, Sum.elim_inr, Sum.elim_inl, Option.elim] using hu
  · simp only [sub_fin_succ, Sum.elim_inr, Sum.elim_inl, Option.elim, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact h₁ i
  · simp only [sub_fin_succ, Sum.elim_inr, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hinv]
    rw [inv_mul_eq_div, div_le_one (hpos _)]
    exact h₂ i

end combinatorial_data_structure

theorem local_height_estimate_exists : local_height_estimate := by
  intro γ Φ B s 𝓜 l D c W A F _ w v u β f j frame_derivative_formula hf hu
  have kernel_nonzero : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using frame_derivative_formula g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (kernel_nonzero g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, frame_derivative_formula g, map_one])
  have hf1 : 1 ≤ w (v f) := by
    have h := hf (𝓜.inv f)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos f).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos f]
  have l_pos : 0 ≤ Real.log (w (v f)) := Real.log_nonneg hf1
  have habs : ∀ g, |Real.log (w (v g))| ≤ Real.log (w (v f)) := fun g => by
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos g) (hf g)⟩
    have h := Real.log_le_log (hpos _) (hf (𝓜.inv g))
    rw [hinv, Real.log_inv] at h
    linarith
  have hρ : 0 < w (u j : F) := w.pos_iff.2 (Units.ne_zero _)
  have valuation_to_value_group_unit : (∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : combinatorial_data_structure Φ B s, κ.pos_def_separated_adjoint_bounded l c W A ∧
      (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.modified_energy_functional 𝓜 l D v u)) = l * Real.log (w (v (𝓜.lattice_elem_from_scalars β))) + D * Real.log (w (v f)) := by
    intro hξ
    refine ⟨⟨β, f, j, 0, 0, 0⟩, ⟨fun i => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      combinatorial_data_structure.bounded_by_one_under_valuation_conditions 𝓜 _ w v u frame_derivative_formula hf hu (fun i => by simp [hξ]) (fun i => by simp [hξ]), ?_⟩
    rw [combinatorial_data_structure.log_of_construction_eq_linear_combination 𝓜 _ l D w v u frame_derivative_formula]
    simp
  refine ⟨fun rho_cont_diff hA => ?_, valuation_to_value_group_unit, fun rho_cont_diff hA he => ?_⟩
  ·
    have h_lam_nonneg : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ rho_cont_diff)
    set lam := -Real.log (w (u j : F))
    let e : Fin s → ℤ := fun i => ⌊-Real.log (w (v (𝓜.fr β i))) / lam⌋
    refine ⟨⟨β, f, j, e, 1, W⟩, ⟨fun i => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
      combinatorial_data_structure.bounded_by_one_under_valuation_conditions 𝓜 _ w v u frame_derivative_formula hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have hx := habs (𝓜.fr β i)
      have hlo : -(A : ℤ) ≤ e i := by
        refine Int.le_floor.2 ?_
        rw [le_div_iff₀ h_lam_nonneg]
        push_cast
        have := abs_le.1 hx
        linarith
      have hhi : e i ≤ A := by
        have h1 : (e i : ℝ) ≤ A := by
          refine (Int.floor_le _).trans ?_
          rw [div_le_iff₀ h_lam_nonneg]
          have := abs_le.1 hx
          linarith
        exact_mod_cast h1
      show (e i).natAbs ≤ A
      omega
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      have h1 := (le_div_iff₀ h_lam_nonneg).1 (Int.floor_le (-Real.log (w (v (𝓜.fr β i))) / lam))
      have hp : 0 < w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) := mul_pos (hpos _) (zpow_pos hρ _)
      rw [← Real.log_nonpos_iff hp.le, Real.log_mul (hpos _).ne' (zpow_pos hρ _).ne', Real.log_zpow]
      push_cast
      linarith
    · show w (u j : F) ^ (e i + 1) ≤ w (v (𝓜.fr β i))
      have h1 := (div_lt_iff₀ h_lam_nonneg).1 (Int.lt_floor_add_one (-Real.log (w (v (𝓜.fr β i))) / lam))
      rw [← Real.log_le_log_iff (zpow_pos hρ _) (hpos _), Real.log_zpow]
      push_cast
      linarith
    · rw [combinatorial_data_structure.log_of_construction_eq_linear_combination 𝓜 _ l D w v u frame_derivative_formula]
  ·
    have h_lam_nonneg : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ rho_cont_diff)
    choose e he using he
    by_cases h0 : e = 0
    · obtain ⟨κ, hadm, h_fiber_product, cl_plus_aj_bound⟩ := valuation_to_value_group_unit fun i => by rw [he, h0, Pi.zero_apply, zpow_zero]
      refine ⟨κ, hadm, h_fiber_product, ?_⟩
      rw [cl_plus_aj_bound]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) h_lam_nonneg.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c + s)) l_pos
      push_cast at this ⊢
      nlinarith
    have explicit_5x5_matrix : ∀ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := fun i => by
      have h := habs (𝓜.fr β i)
      rw [he, Real.log_zpow, abs_mul, abs_of_neg (Real.log_neg hρ rho_cont_diff)] at h
      rw [Nat.cast_natAbs]
      simpa using h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
    have h_log_bound_22 : -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := by
      have h1 : (1 : ℝ) ≤ (e i₀).natAbs := by exact_mod_cast Int.natAbs_pos.2 hi₀
      exact (le_mul_of_one_le_left h_lam_nonneg.le h1).trans (explicit_5x5_matrix i₀)
    refine ⟨⟨β, f, j, e, 0, min (l + c + ∑ i, (e i).natAbs) W⟩, ⟨fun i => ?_, Or.inr (Or.inl ⟨h0, rfl, rfl⟩)⟩,
      combinatorial_data_structure.bounded_by_one_under_valuation_conditions 𝓜 _ w v u frame_derivative_formula hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have h1 : ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ A * -Real.log (w (u j : F)) := (explicit_5x5_matrix i).trans hA
      exact_mod_cast le_of_mul_le_mul_right h1 h_lam_nonneg
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      rw [he, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero]
    · show w (u j : F) ^ (e i + 0) ≤ w (v (𝓜.fr β i))
      rw [he, add_zero]
    · rw [combinatorial_data_structure.log_of_construction_eq_linear_combination 𝓜 _ l D w v u frame_derivative_formula]
      show l * Real.log (w (v (𝓜.lattice_elem_from_scalars β))) + D * Real.log (w (v f)) +
          ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤ _
      have hN : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) ≤ l + c + ∑ i, ((e i).natAbs : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hsum : (∑ i, ((e i).natAbs : ℝ)) * -Real.log (w (u j : F)) ≤ s * Real.log (w (v f)) := by
        rw [Finset.sum_mul]
        calc ∑ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ ∑ _i : Fin s, Real.log (w (v f)) :=
              Finset.sum_le_sum fun i _ => explicit_5x5_matrix i
          _ = s * Real.log (w (v f)) := by simp
      have h1 := mul_le_mul_of_nonneg_right hN h_lam_nonneg.le
      have h2 := mul_le_mul_of_nonneg_left h_log_bound_22 (Nat.cast_nonneg (α := ℝ) c)
      have key : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤
          l * -Real.log (w (u j : F)) + c * Real.log (w (v f)) + s * Real.log (w (v f)) := by
        linarith
      push_cast at key ⊢
      linarith

end bounded_height_framework.V.height_bound_assembly

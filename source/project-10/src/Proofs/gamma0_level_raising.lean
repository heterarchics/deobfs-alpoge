module
public import Proofs.modular_independence

public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private lemma gamma0_membership_iff_lower_left_div (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma upper_unipotent_matrix_valuation_height_bounds_5_2 (N : ℕ) :
    ((lower_unipotent_matrix_valuation_height_bounds_5_3 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma upper_unipotent_power_valuation_height_bounds_5_2 (N n : ℕ) :
    ((lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * n, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ]
    change ((lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((lower_unipotent_matrix_valuation_height_bounds_5_3 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ih, upper_unipotent_matrix_valuation_height_bounds_5_2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma unipotent_left_mult_entry (N n : ℕ) (g : SL(2, ℤ)) :
    (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n * g) 1 0 = (N : ℤ) * n * g 0 0 + g 1 0 := by
  change (((lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [upper_unipotent_power_valuation_height_bounds_5_2]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gamma0_level_raising (N p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N)
    (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) : ∃ n : ℕ, lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n * g ∈ Gamma0 (p * N) := by
  obtain ⟨c, hc⟩ := (gamma0_membership_iff_lower_left_div N g).1 hg
  set n : ℕ := (-(c : ZMod p) * ((g 0 0 : ℤ) : ZMod p)⁻¹).val with hn
  have hk : (p : ℤ) ∣ (n : ℤ) * g 0 0 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha, neg_add_cancel]
  refine ⟨n, ?_⟩
  rw [gamma0_membership_iff_lower_left_div, unipotent_left_mult_entry, hc]
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by push_cast; linear_combination (N : ℤ) * hm⟩

private lemma T_in_gamma0 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [gamma0_membership_iff_lower_left_div, ModularGroup.coe_T]
  simp

private lemma T_shift_nonzero_mod_p (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (ha : ((g 0 0 : ℤ) : ZMod p) = 0) : (((ModularGroup.T * g) 0 0 : ℤ) : ZMod p) ≠ 0 := by
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hcast := congrArg (Int.cast : ℤ → ZMod p) det_bound_divisibility
  change (((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod p) ≠ 0
  rw [ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  intro h
  push_cast at h hcast
  rw [ha, zero_add] at h
  rw [ha, h] at hcast
  simp at hcast

theorem main_result_3 : gamma0_normal_subgroup_property := by
  intro N p hp
  have := Fact.mk hp
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro g hg
      rw [gamma0_membership_iff_lower_left_div] at hg ⊢
      exact dvd_trans ⟨p, by push_cast; ring⟩ hg
    · rw [Subgroup.zpowers_le, gamma0_membership_iff_lower_left_div, upper_unipotent_matrix_valuation_height_bounds_5_2]
      simp
  · intro g hg
    set H := Gamma0 (p * N) ⊔ Subgroup.zpowers (lower_unipotent_matrix_valuation_height_bounds_5_3 N)
    have boolean_component_weight : ∀ n : ℕ, lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n ∈ H := fun n =>
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ n)
    have hG : ∀ x ∈ Gamma0 (p * N), x ∈ H := fun x hx => Subgroup.mem_sup_left hx
    by_cases ha : ((g 0 0 : ℤ) : ZMod p) = 0
    · have h_threshold_le_t : ModularGroup.T * g ∈ Gamma0 N :=
        (Gamma0 N).mul_mem (T_in_gamma0 N) hg
      obtain ⟨n, hn⟩ := gamma0_level_raising N p _ h_threshold_le_t (T_shift_nonzero_mod_p p g ha)
      have hg' : g = ModularGroup.T⁻¹ *
          ((lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n)⁻¹ * (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n * (ModularGroup.T * g))) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hG _ (T_in_gamma0 _)))
        (H.mul_mem (H.inv_mem (boolean_component_weight n)) (hG _ hn))
    · obtain ⟨n, hn⟩ := gamma0_level_raising N p g hg ha
      have hg' : g = (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n)⁻¹ * (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n * g) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (boolean_component_weight n)) (hG _ hn)

end valuation_height_bounds_4

import Mathlib
import Proofs.hecke_character_lseries

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem every_element_has_inverse (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem every_element_is_unit (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := every_element_has_inverse x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def divisor_group_equiv_additive (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(every_element_is_unit x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem Q_units_is_finite : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem complex_has_enough_roots_of_unity_sign_maps_zeta_bounds : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := Q_units_is_finite (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem card_units_eq_card_Q : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (divisor_group_equiv_additive Q).toEquiv

theorem characters_finite : Finite (Q →* ℂˣ) := by
  have := Q_units_is_finite (Q := Q)
  have := complex_has_enough_roots_of_unity_sign_maps_zeta_bounds (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((divisor_group_equiv_additive Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card_Q]
  exact Nat.card_pos.ne'

theorem card_characters_eq_card_Q : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := Q_units_is_finite (Q := Q)
  have := complex_has_enough_roots_of_unity_sign_maps_zeta_bounds (Q := Q)
  rw [Nat.card_congr ((divisor_group_equiv_additive Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card_Q]

theorem character_values_have_unit_norm (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := Q_units_is_finite (Q := Q)
  have hu : (every_element_is_unit x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← card_units_eq_card_Q (Q := Q), ← (every_element_is_unit x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem sum_characters_orthogonality (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := Q_units_is_finite (Q := Q)
  have := complex_has_enough_roots_of_unity_sign_maps_zeta_bounds (Q := Q)
  have := characters_finite (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_characters_eq_card_Q]
  · set u := (every_element_is_unit x).unit with h_u_exists_2
    have h_tendsto_sum_2 : (u : Q) = x := (every_element_is_unit x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← h_tendsto_sum_2, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (divisor_group_equiv_additive Q).symm.toMonoidHom with def_psi_2
    have hsymm : (divisor_group_equiv_additive Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact h_tendsto_sum_2.symm
    have hψ : ψ x ≠ 1 := by
      simp only [def_psi_2, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure

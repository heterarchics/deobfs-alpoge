module

public import Proofs.zeta_approximation_sieve

@[expose] public section

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.modular_arithmetic_extractions

open spectral_character_approximation.canonical_submodule_pair

theorem nat_div_add_quotient (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem nat_mod_add_carry (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem nat_div_mod_unique {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem box_addition_val_eq {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (zmod_shift_add X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [zmod_shift_add]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem at_up_equals_a_times_q (a : ℕ) (q : σ → ℕ) (π : Pl) : e.rescale_modulus a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [root_continuity_and_factorization.rescale_modulus, h] <;> rfl

theorem scaled_modulus_lower (a : ℕ) (q : σ → ℕ) (π : Pl) : e.rescale_modulus a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [root_continuity_and_factorization.rescale_modulus, h] <;> rfl

theorem at_inr_equals_q (a : ℕ) (q : σ → ℕ) (i : h_pl_type) : e.rescale_modulus a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [root_continuity_and_factorization.rescale_modulus, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem ex_upper_equals_lift (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.lifted_offset a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [root_continuity_and_factorization.ex, h] <;> rfl

theorem ex_lower_equals_lift (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.lifted_coordinate a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [root_continuity_and_factorization.ex, h] <;> rfl

theorem extraction_inner_cast (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (i : h_pl_type) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [root_continuity_and_factorization.ex, Equiv.symm_apply_apply]

theorem lt_modulus {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (X : Box (e.rescale_modulus a q)) (π : Pl) :
    e.lifted_coordinate a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (scaled_modulus_lower e a q π)
  have log_height_division_bound : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, log_height_division_bound] at hm
  unfold root_continuity_and_factorization.lifted_coordinate
  omega

theorem extraction_lower_additivity {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (X' : Box (e.rescale_modulus a Q))
    (D : Box (e.rescale_modulus a q)) (π : Pl) (bound_monotone_exponent : (X' (e.up π)).val + (D (e.up π)).val < e.rescale_modulus a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.rescale_modulus a Q (e.lo π)) :
    ((e.lifted_coordinate a (zmod_shift_add X' D) π : ℕ) : ℤ) = e.lifted_coordinate a X' π +
      ((e.lifted_coordinate a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (nat_mod_add_carry (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [root_continuity_and_factorization.lifted_coordinate, box_addition_val_eq X' D _ bound_monotone_exponent, box_addition_val_eq X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem extraction_injective {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have bound_monotone_exponent := congrFun hXY (e.up π)
    rw [ex_lower_equals_lift, ex_lower_equals_lift] at hlo
    rw [ex_upper_equals_lift, ex_upper_equals_lift] at bound_monotone_exponent
    have ideal_restriction_norm_bound : e.lifted_coordinate a X π = e.lifted_coordinate a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (lt_modulus e ha X π), ZMod.val_natCast_of_lt (lt_modulus e ha Y π)] at h
    have low_bound_apply : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := ideal_restriction_norm_bound
    obtain ⟨hxy, infimum_related_value⟩ := nat_div_mod_unique ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) low_bound_apply
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.lifted_offset a w X π + (X (e.lo π)).val + w * (e.lifted_coordinate a X π : ℤ) := by
      unfold root_continuity_and_factorization.lifted_offset; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.lifted_offset a w Y π + (Y (e.lo π)).val + w * (e.lifted_coordinate a Y π : ℤ) := by
      unfold root_continuity_and_factorization.lifted_offset; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, ideal_restriction_norm_bound]
      push_cast
      rw [bound_monotone_exponent]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have h_det_unit : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (at_up_equals_a_times_q e a q π)
    have h_det_is_unit_2 : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (at_up_equals_a_times_q e a q π)
    have log_height_division_bound := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_det_unit),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_det_is_unit_2)] at log_height_division_bound
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [log_height_division_bound, infimum_related_value]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have fiber_product_construction := congrFun hXY (e (Sum.inr j))
    rw [extraction_inner_cast, extraction_inner_cast] at fiber_product_construction
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (at_inr_equals_q e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (at_inr_equals_q e a q j)
    have h := congrArg ZMod.val fiber_product_construction
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem card_box_eq_card_box_of_equiv {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) :
    Fintype.card (Box (e.rescale_modulus a q)) = Fintype.card (Box q) := by
  letI : Fintype h_pl_type :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.rescale_modulus a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.rescale_modulus a q (e.up π) * e.rescale_modulus a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [at_up_equals_a_times_q, scaled_modulus_lower, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => at_inr_equals_q e a q j

end spectral_character_approximation.canonical_submodule_pair.modular_arithmetic_extractions

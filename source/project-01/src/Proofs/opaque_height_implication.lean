import Proofs.equiv_polynomial_axioms
import Proofs.valuation_bound_estimates
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open base_case_prop

theorem opaque_implication_chain_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → height_bound_main_main_implication_chain_5 := fun _ e => by
  have ad := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).1
  have mu := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).2.1
  have weight_sum_equals_fderiv_ratio := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.closure_under_arithmetic_2 _ _).2 i i).2.2.2
    (mu (weight_sum_equals_fderiv_ratio (ad i (.const 1)) i) (ad (mu (mu i i) (weight_sum_equals_fderiv_ratio (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v r_log_bound o s _ ratio_le_sum_cross
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := le_of_le_default s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have kronecker_delta_index : w 0 ≤ 1 := by simp
  refine ⟨fun embed_real_vector Λ h_lambda_2 hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun embed_real_vector hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w embed_real_vector fun _ => kronecker_delta_index).2 hw
    refine (galois_sum_norm_bound (ratio_le_sum_cross j) (fun L => (one_mul _).symm.trans_le (inv_2 (Nat.cast_nonneg _) (hj (o, L) kronecker_delta_index))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h_lambda_2) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w embed_real_vector fun _ => kronecker_delta_index).1 hw
    rw [← mul_assoc]
    refine valuation_bound_unit hw (ratio_le_sum_cross j) (zero_le_one.trans h_lambda_2) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact inv_2 zero_le_one (((adjugate_times_eval hw d).trans (hj (o, L) kronecker_delta_index)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w embed_real_vector hy).1 hw
    have one := fun u => (c1.ge.trans (adjugate_times_eval hw d)).trans (hj u kronecker_delta_index)
    refine (valuation_bound_unit hw (ratio_le_sum_cross j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (inv_2 zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (cond_one_or_id (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (cond_one_or_id (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [cond_one_or_id, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end ideal_saturation_main_theorems.E

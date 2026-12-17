import Proofs.nonvanishing_factorization_chain

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness

namespace complexity_chain_implication

theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem rational_sqrt_t_bound {X Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc h
    gcongr
  have h0 : (0 : ℝ) ≤ d * (1 + Real.log d) ^ X + L := by positivity
  have h2 : (X : ℝ) ≤ Y := by exact_mod_cast h
  exact mul_le_mul h2 h1 h0 (Nat.cast_nonneg Y)

theorem bound_monotonicity_transfer {X Y : ℕ → ℕ → ℕ} (hXY : ∀ g j, X g j ≤ Y g j)
    (h : diophantine_approximation_bound_height_bound_roth_theorem (fun g j _ => X g j) fun g j d L => X g j * (d * (1 + Real.log d) ^ X g j + L)) :
    diophantine_approximation_bound_height_bound_roth_theorem (fun g j _ => Y g j) fun g j d L => Y g j * (d * (1 + Real.log d) ^ Y g j + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T D hh hc hD =>
    (hb c T D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    exact ⟨H, hH, ⟨hd.trans (hXY g j), hc.trans (Nat.pow_le_pow_right two_pos (hXY g j))⟩, hz⟩
  · exact rational_sqrt_t_bound Module.finrank_pos (log_discriminant_nonneg_lift_growth_bounds F) (hXY g j)

end complexity_chain_implication

theorem number_field_section_main_result : complexity_chain_implication := fun hle h =>
  complexity_chain_implication.bound_monotonicity_transfer (X := final_bound_with_factorial) (Y := tower_degree_parameter) hle h

end bounded_height_framework.transcendence_height_bound_framework

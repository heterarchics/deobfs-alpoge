import Proofs.discriminant_bound_number_field

namespace number_field_discriminant_height_bounds

open NumberField IsDedekindDomain Module Real

noncomputable def safe_pair_index (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def s_eq_lam {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem successor_injective_up_to_two : safe_pair_index F = log (discr F).natAbs := by rw [safe_pair_index, Nat.cast_natAbs, Int.cast_abs]

theorem discriminant_nat_abs_ge_one : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem state_value_nonneg : 0 ≤ safe_pair_index F := successor_injective_up_to_two (F := F) ▸ log_natCast_nonneg _

theorem ideal_log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ s_eq_lam v := log_natCast_nonneg _

end number_field_discriminant_height_bounds

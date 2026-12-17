module

public import Proofs.submodule_transfer_iso
public import Proofs.step_function_energy
public import Proofs.ball_truncation_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.finite_step_phi_existence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem existence_of_phi_for_finite_step {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → step_function_threshold_probabilistic_independence_bounds z a →
      B.T.main_estimates_and_descent ((B.make_from_power Λ h).pair_equiv_fin_mul.base_point z).pt.1 φ := by
  set v := (B.make_from_power Λ h).pair_equiv_fin_mul with boolean_component_weight
  refine ⟨2 * a + norm_cone_card_bound h, fun z hfin hz => ?_⟩
  have h_valuation_eq : Λ ∈ B.T.C Unit := B.T.pointwise_bound _ h.1
  have h_pow_in_class : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using h0
  have h_shift_translation := v.range_finite_x z hfin
  have h_uniform_avg_in : ∀ S, v.stab_preserved_under S ∈ B.T.C Unit := fun S => (v.pure S).1
  have uniform_avg_bound : ∀ S, v.stab_preserved_under S ≤ v.T.o := fun S => by
    simpa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] using (v.pure S).2.1
  have deriv_integrable : (v.step_function_map z).pt.1 ∈ B.T.L Unit := (v.step_function_map z).pt.2
  have hXC : (v.step_function_map z).pt.1 ∈ B.T.C Unit := B.T.pointwise_bound _ deriv_integrable
  have ideal_restriction_norm_bound : B.T.power_2 a Λ ≤ (v.step_function_map z).pt.1 := by
    apply h_shift_translation.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.top_equals_T_o, neg_neg]
    rfl
  have bound_monotone_exponent : (v.step_function_map z).pt.1 ≤ B.T.power_2 (-a) Λ := by
    apply h_shift_translation.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.bot_eq_bot]
      change B.T.power_2 (-β) ⊥ ≤ B.T.power_2 (-a) Λ
      rw [entropy_decomposition_determinant.ring_like_structure_on_relation.shift_preserves_bot]
      exact bot_le
    · push_neg at hβ
      change B.T.power_2 (-β) (v.stab_preserved_under (z.step β)) ≤ B.T.power_2 (-a) Λ
      exact ((entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff (-β) (h_uniform_avg_in _) h_valuation_eq).2 (uniform_avg_bound _)).trans
        (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)
  have hY : (v.base_point z).pt.1 = B.T.power_2 z.step_mean (v.step_function_map z).pt.1 := v.g_first_coord_via_T z
  have hm := abs_le.1 (entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.ball_bounds hz v.sub_unit_trivial).2
  have hΛ := nonneg_bound_satisfies_condition h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.power_2 (2 * a + norm_cone_card_bound h) B.T.o ≤ B.T.power_2 (z.step_mean + a + norm_cone_card_bound h) B.T.o :=
          entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_pow_in_class
      _ = B.T.power_2 z.step_mean (B.T.power_2 a (B.T.power_2 (norm_cone_card_bound h) B.T.o)) := by
          rw [entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_pow_in_class, entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ (B.T.power_in_span_2 _ _ h_pow_in_class)]
      _ ≤ B.T.power_2 z.step_mean (B.T.power_2 a Λ) :=
          (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (B.T.power_in_span_2 _ _ (B.T.power_in_span_2 _ _ h_pow_in_class)) (B.T.power_in_span_2 _ _ h_valuation_eq)).2
            ((entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (B.T.power_in_span_2 _ _ h_pow_in_class) h_valuation_eq).2 hΛ.1)
      _ ≤ B.T.power_2 z.step_mean (v.step_function_map z).pt.1 :=
          (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (B.T.power_in_span_2 _ _ h_valuation_eq) hXC).2 ideal_restriction_norm_bound
  · calc B.T.power_2 z.step_mean (v.step_function_map z).pt.1 ≤ B.T.power_2 z.step_mean (B.T.power_2 (-a) Λ) :=
          (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ hXC (B.T.power_in_span_2 _ _ h_valuation_eq)).2 bound_monotone_exponent
      _ ≤ B.T.power_2 z.step_mean (B.T.power_2 (-a) (B.T.power_2 (-norm_cone_card_bound h) B.T.o)) :=
          (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ (B.T.power_in_span_2 _ _ h_valuation_eq) (B.T.power_in_span_2 _ _ (B.T.power_in_span_2 _ _ h_pow_in_class))).2
            ((entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff _ h_valuation_eq (B.T.power_in_span_2 _ _ h_pow_in_class)).2 hΛ.2)
      _ = B.T.power_2 (z.step_mean + -a + -norm_cone_card_bound h) B.T.o := by
          rw [entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ h_pow_in_class, entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 _ _ (B.T.power_in_span_2 _ _ h_pow_in_class)]
      _ ≤ B.T.power_2 (-(2 * a + norm_cone_card_bound h)) B.T.o := entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by linarith) h_pow_in_class

end spectral_character_approximation.matroid_extension.finite_step_phi_existence

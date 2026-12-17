import Proofs.galois_rep_bound
import Proofs.computable_property_transfer

namespace matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

open galois_stabilizer_spec NumberField Module

theorem existence_property_with_lattice_matrix.lattice_has_bounded_distance_to_points {β n S : ℕ} (s : existence_property_with_lattice_matrix β n S) : bounded_height_number_field_conditions β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  have key (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (hd : finrank ℚ K ≤ min β n) (field_sum_sq_bound : (discr K).natAbs ≤ n)
      (good : bounded_rank_property β n A) (F : abelian_variety_multiplicative_structure A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (motive_character_torsion_finiteness_result K).1
    have ⟨_, hE, inv⟩ := s.character_polynomial_existence K A e _ F d₁ good.1 ⟨d₃, field_sum_sq_bound⟩ good.2 χ hχ
    show ∃ X, F.covering_structure X ∧ _ from (F.finite_ball_covering hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.automorphism_invariant_existence (bound_b_k β (aux_func_bS_composition β S).factorial) K A e _ F d₁ good.1 ⟨d₃, field_sum_sq_bound⟩ good.2 _
        (bound_b_k (dim A) (aux_func_bS_composition β S).factorial) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.character_polynomial_existence, fun K _ A hd field_sum_sq_bound good => ?_, fun K _ A hn hd field_sum_sq_bound good => ?_, s.scaled_j⟩
  all_goals
    obtain ⟨F⟩ := ((motive_character_torsion_finiteness_result K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd field_sum_sq_bound good F
  · unfold aux_func_bnS_top_level
    exact cover.main_transcendence_result_matrix_quadratic_forms motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := computable_height_bound_for_number_fields motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 holds_matrix_quadratic_forms_3 span_membership_from_condition_matrix_quadratic_forms_2 cover good.1 hn
      (le_min_iff.1 hd).2 ((p_adic_invariance_discriminant_criterion_result K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans field_sum_sq_bound)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [aux_func_bnS_expansion]
    exact ⟨m, C, p, q, u⟩

theorem nine_divides_factorial (b S : ℕ) : 9 ∣ (aux_func_bS_composition b S).factorial := by
  unfold aux_func_bS_composition aux_func_shifted_arg aux_func_factorial_product
  generalize composite_factorial_power_auxiliary _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem main_theorem_10 : implies_bounded_height_conditions := fun e _ h _ _ _ p =>
  (existence_from_bound (enumeration_satisfies_coverage h) (second_factor_divides_scaled_enumeration e) p).lattice_has_bounded_distance_to_points

end matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

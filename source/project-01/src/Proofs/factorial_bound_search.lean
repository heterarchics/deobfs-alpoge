import Proofs.factorial_growth_bounds
import Proofs.cross_ratio_encoding
import Proofs.diophantine_approximation_existence

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K NumberField factorial_growth_bounds_and_computability

theorem factorial_product_bound_solution_search_encoding {β S : ℕ → ℕ} (s : ∀ n, existence_property_with_lattice_matrix (β n) n (S n)) :
    curve_existence_statement β (fun n => (aux_func_bS_composition (β n) (S n)).factorial) fun n k => tower_height_expression (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd field_sum_sq_bound ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) field_sum_sq_bound
  have : NeZero (scaled_tower_exponent_bound (dim A) k) := ⟨by unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms; positivity⟩
  obtain ⟨e, he⟩ := primitive_root_characterization_matrix_quadratic_forms.1 root
  obtain ⟨F⟩ := ((motive_character_torsion_finiteness_result K).2 A e).1
  obtain ⟨χ, hχ⟩ := (motive_character_torsion_finiteness_result K).1
  obtain ⟨_, hE, inv⟩ := (s n).character_polynomial_existence K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.finite_ball_covering hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (aux_func_bS_composition (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : abelian_variety_data (dim A) k (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).automorphism_invariant_existence (bound_b_k (β n) k) K A e _ F d₁ d₂ hK good _
    (bound_b_k (dim A) k) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_dim_3, classes, table⟩ := diophantine_approximation_main_matrix_quadratic_forms_2 (X := X) motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3
    holds_matrix_quadratic_forms_3 span_membership_from_condition_matrix_quadratic_forms_2 cover d₂ hn hK.1 ((p_adic_invariance_discriminant_criterion_result K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans field_sum_sq_bound))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [tower_height_expression]
  refine ⟨m, C, valid, small, h_dim_3, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.symm_implies,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end matrix_quadratic_forms_2.solution_search_encoding

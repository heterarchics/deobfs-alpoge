import Proofs.valuation_submodule_constructions
import Proofs.valuation_derivation_transfer
import Proofs.valuation_approximation_bounds
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_approx_bounds.C
open Set derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function
open derivation_approximation_framework (ht project_2)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
theorem filtration_existence_under_valuation_hypotheses (lim : derivation_approximation_framework.degree_preservation_embedding) (hres : derivation_approximation_framework.residue_field_transfer_property) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : transcendence_main_conjectures.C.filtration_existence_under_map := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ value_group_s lo cs f monomial_weight un hw f' 𝒱 I Θ y h F ι _ _ _ x good_subring_from_det_bound uy theta_nonvanishing_teichmuller_lift_congruence hF
  obtain ⟨t, cylinder_indicator⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => cylinder_indicator ▸ one_pos.trans_le (le_max_left _ _)
  have commutator_defect_with_ab : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, cylinder_indicator]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← cylinder_indicator]
  have parameter_y_at_least_one : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have h_theta_ne_zero : Θ ≠ 0 := fun e => theta_nonvanishing_teichmuller_lift_congruence ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨project_2 φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (parameter_y_at_least_one.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => commutator_defect_with_ab U j, (commutator_defect_with_ab I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d ring_int_embedding n0 fin_n_vector γ hγ ⟨a, p, idempotent_commutes_with_a⟩ ⟨b, q, matrix_dim⟩
  obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ := algebraic_identity_TEPQ (v := v) (fun i e => ring_int_embedding (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (wronskian_det_derivation_valuation_bounds_6 Δ v) theta_nonvanishing_teichmuller_lift_congruence r
  have weight_coefficients : reduction_structure_residue_map_module_structure φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have bool_flag_fin4 : reduction_structure_residue_map_module_structure φ (b : L) _ := ⟨b.2, matrix_dim⟩
  obtain ⟨m, hm, am⟩ := valuation_derivation_transfer_2 valuation_extension_property_instance height_function_diameter_properties_from_analyticity lim hres ε value_group_s lo cs f monomial_weight un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) ring_int_embedding n0 fin_n_vector hγ
    (by rw [e1]; exact ⟨a.2, idempotent_commutes_with_a⟩) (by rw [e1, ← e2, mul_left_comm]; exact bool_flag_fin4.mul weight_coefficients)
  have multiplication_is_invariant := approximation_division_rule lo hm weight_coefficients theta_nonvanishing_teichmuller_lift_congruence
  rw [mul_div_mul_left _ _ un.1, eval_rename_sum_inr_eq_aeval_map] at multiplication_is_invariant
  have neg_I_squared := good_subring_from_det_bound I (.inl rfl)
  refine ⟨⟨_, multiplication_is_invariant.1⟩, ⟨fun U k => ?_, box_power height_function_diameter_properties_from_analyticity f neg_I_squared.1 h_theta_ne_zero neg_I_squared.2 (am I neg_I_squared.1) (mul_pos (pow_pos (one_pos.trans parameter_y_at_least_one) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, multiplication_is_invariant.2⟩
  · have base_u_squared := good_subring_from_det_bound U (.inr k)
    exact box_scalar_multiple height_function_diameter_properties_from_analyticity f base_u_squared.1 h_theta_ne_zero base_u_squared.2 (am U base_u_squared.1) derivation_valuation_dichotomy n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ parameter_y_at_least_one (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end transcendence_main_conjectures.valuation_approx_bounds.C

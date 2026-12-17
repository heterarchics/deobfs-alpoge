import Proofs.bounded_height_approximation
import Proofs.diophantine_approx_main

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial algebraic_independence_bounding
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem main_combination_theorem_integrability_main_assembly (h_extend_w : smooth_proper_integral_curve.base_change_compatibility_condition) (hPL : main_hypotheses_bundle_main_approximation_theorem) (h_intro_var_20 : extension_matrix_bound) (h_symplectic_invariance : frame_height_equivalence)
    (h_intro_38 : structure_embedding) : frame_volume_bound := by
  obtain ⟨c₁, t₁, h_intro_var_20⟩ := h_intro_var_20
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := h_intro_var_20 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
  intro F K _ _ _ _ _ _ C j h_p_bound_3 n P X s b V h_intro_var_49 h_lower_bound_12 h_height_bound_37 h hh
  obtain ⟨f, Z, hf, h_deformation, hV⟩ := h_height_bound_37
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_lower_bound_12 hf h_deformation
  obtain ⟨E, _, _, _, hFE, h_pow_le_e⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_gamma_bound_9, ideal_restriction_norm_bound⟩ := hZ' E hFE (fun a ha => h_pow_le_e a (by simp [ha])) T
  have bound_monotone_exponent := hV E T (fun a ha => h_pow_le_e a (by simp [ha]))
  let _ : Algebra F E := (field_lift_compat.pair_shift hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := field_lift_compat.lift_up_compat hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_extend_w F E C
  obtain ⟨j', h_obtain_j_prime, h_j_prime_2⟩ := h_intro_38 F K C j h_p_bound_3 n P h_intro_var_49 E C' p hcomp hp
  have hXE : P.is_fixed E X.x := by
    intro σ hσ
    apply h_lower_bound_12.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_j_prime_2 _).1 hXE
  have hvol := (h_symplectic_invariance E K C' j' h_obtain_j_prime X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_set_eq_singleton : {y | P.is_fixed E y} = Set.range j' := Set.ext h_j_prime_2
  rw [h_set_eq_singleton] at h_gamma_bound_9
  have hle := hvol g f γ γ' h_gamma_bound_9
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at bound_monotone_exponent ideal_restriction_norm_bound
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.diophantine_approximation_main_3

theorem final_implication_chain_result_transcendence_main_implications : implication_chain_k_transcendence_main_implications := fun g l =>
  sieve_data_structure_sieve_approximation_bounds_3.main_combination_theorem_integrability_main_assembly g.change g.place l (transcendental_frame_coefficient g.def_X g.place g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_membership g.frame_span_basis g.lie_algebra_derivation
    g.transcendental_derivative_prop (scheme_height_iso g.scheme_data_property)) (multi_implication_chain_to_slice_extension_bound g.scheme_data_property g.place)

end bounded_height_framework.algebraic_independence_bounding

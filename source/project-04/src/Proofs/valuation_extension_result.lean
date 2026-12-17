import Proofs.degree_finrank_bounds
import Proofs.dvr_transcendence_basis
import Proofs.valuation_transcendence_replacement
import Proofs.intermediate_field_generation
import Proofs.transcendence_basis_bounds
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.derivation_wronskian_transfer.S
open GT
open MvPolynomial (aeval)
theorem opaque_result (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : transcendence_main_conjectures.S.transcendence_basis_embedding_bound := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp main_conclusion_quotients_generate_valuation_conditions W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, quotient_finite_rank, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ derivation_approximation_framework.field_extension_finitely_generated k W) ∧ ∃ d ≠ (0 : L), ∀ g, integrality_condition_valuation_transcendence D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, teichmuller_rep_eval, eval_sum_poly, phi_is_nonzero, h⟩ := derivation_approximation_framework.span_power_intermediate_field.pull lifted_char_poly_eval (fun O o => derivation_approximation_framework.wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O o _) ξ main_conclusion_quotients_generate_valuation_conditions tb quotient_finite_rank
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.auxiliary_denominator_existence lifted_char_poly_eval valuation_extension_property_instance teichmuller_rep_eval eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ eval_sum_poly main_conclusion_quotients_generate_valuation_conditions fun θ hθ => by
      obtain ⟨a, a1, e, le_add_dup⟩ := linear_map_preserves_reduction teichmuller_rep_eval.tb eval_sum_poly hθ δ
      have := S_implies k L N δ X ξ cut gp main_conclusion_quotients_generate_valuation_conditions (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) teichmuller_rep_eval.tb.1 le_add_dup
      exact ⟨R, fun z => le_add_dup (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ phi_is_nonzero), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := derivation_approximation_framework.span_power_intermediate_field.span_power_is_aeval_image ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (le_of_le_default rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, degree_bound_s, a, w, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3⟩ := quotient_set_of_family fg tb (va n k W z D fg derivation_approximation_framework.span_power_intermediate_field.property_transfer_to_module tb quotient_finite_rank gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, period_matrix_col0, period_matrix_col1, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, box_power, box_scalar_multiple⟩ := h g a
  choose P p1 p2 using fun o => bound_span (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (weight_vector_root_height_bounds_3_3 o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 degree_bound_s)
  refine ⟨P, b, p1, box_power, box_scalar_multiple.trans_ne n0, fun o => ?_⟩
  rw [box_scalar_multiple, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end transcendence_main_conjectures.derivation_wronskian_transfer.S

import Proofs.weighted_approximation_bounds_3
import Proofs.polynomial_growth_bounds
import Proofs.polynomial_eval_transfer

open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems
namespace polynomial_eval_transfer

theorem cast_to_complex {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : map_polynomial_to_complex S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem summable_partial_products {p m : ℕ} (Z : abelian_variety_data p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.matrix_factorization_consequence, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + squared_norm_vector q.1) ^ c := by
  have r : ∀ q : Z.matrix_factorization_consequence, 1 ≤ (fun q : Z.matrix_factorization_consequence => 1 + squared_norm_vector q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, growth_bounds_and_analytic_tools.graded_submodule_family (fun q : Z.matrix_factorization_consequence => 1 + squared_norm_vector q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    growth_bounds_and_analytic_tools.eval_poly_of_mv_poly_bound (ξ := fun q : Z.matrix_factorization_consequence => q.1.1) (t := fun q : Z.matrix_factorization_consequence => q.1.2) r (fun q => coordinate_norm_bound_polynomial_eval_transfer q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, subring_of_pairs⟩ := growth_bounds_and_analytic_tools.graded_submodule_family.G_sum (f := fun i (q : Z.matrix_factorization_consequence) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (subring_of_pairs ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem subtype_structure_instance (z : full_assumptions_bundle_extended) : reduction_scheme fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : abelian_variety_data p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : complex_vector_main_multivariable_approximation p × ℂ → R →ₐ[ℂ] ℂ),
    eval_mv_poly_at_transcendence_basis (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, eval_mv_poly_at_transcendence_basis (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.field_sum_sq_bound * y i) ∧
      (∀ S, ∃ hS : eval_mv_poly_at_transcendence_basis (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.matrix_factorization_consequence, ev q ⟨_, hS⟩ = ring_hom_from_pq S q) ∧
      ∀ U σ, Z.valid_local_branch U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold g₀
  have := box_scalar_multiple.lift_fraction_ring
  obtain ⟨x, x0, x1, C0prime_lower_bound⟩ := growth_bounds_and_analytic_tools.make_instance (π := aeval fun i => (y i : E)) (adjugate_matrix_from_b box_scalar_multiple.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [card_le_two_pow_threshold, box_power.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, adjugate_times_eval⟩, -⟩, hu, aeval_homogeneous_scaling_independence_valuation, sh⟩ := z.wedge_well_defined ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, C0prime_lower_bound⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, box_scalar_multiple.gen.symm⟩) box_power.basis du (fun i => ⟨δ₀ i, card_le_two_pow_threshold i⟩) box_power.basis
  have hd' : Δ = Z.field_sum_sq_bound := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (cast_to_complex Q)).symm
  subst hd' hQ'
  simp only [cast_to_complex] at aeval_homogeneous_scaling_independence_valuation
  exact ⟨t, Z, R, h, ev, (adjugate_times_eval Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, aeval_homogeneous_scaling_independence_valuation, fun U σ s => (sh U σ s).1⟩
end polynomial_eval_transfer
open polynomial_eval_transfer

theorem abc_conjecture_implies_evaluation_surjectivity : full_assumptions_bundle_extended → evaluation_surjectivity_property := by
  intro z E _ _ p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold g₀ g_at_base
  have := box_scalar_multiple.lift_fraction_ring
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, two_le_W3_two_pow_2, complex_sum_le⟩ := subtype_structure_instance z E p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold (g₀ : E)⁻¹
  choose S hS using d3
  have delta_ne_zero : aeval (fun i => (τ i : E)) Z.field_sum_sq_bound ≠ 0 := (map_ne_zero_iff _ box_power.basis.1).2 Z.period_pair_discriminant_nonzero
  obtain ⟨e, he, nat_index_eq, ⟨g₁, g1, pair_two_eq_add⟩, pair_three_eq_mul⟩ := index_type_constructor (τ := τ) (y := y) (t := t) (Δ := Z.field_sum_sq_bound) (P := Z.eqn) (W := Z.matrix_factorization_consequence) box_scalar_multiple.gen (fun _ => Iff.rfl) delta_ne_zero d1 h ev two_le_W3_two_pow_2 S hS g_at_base d2
  obtain ⟨B, c, subring_of_pairs⟩ := summable_partial_products Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(nat_index_eq q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (nat_index_eq (w, σ w) (s.2.2 w hw)).2.1⟩, pair_two_eq_add, pair_three_eq_mul⟩
  · rw [← norm_mul, (nat_index_eq q hq).2.2 i]
    exact subring_of_pairs q hq i
  · simp only [he]
    exact complex_sum_le U σ s (Subalgebra.inclusion h a)

end ideal_saturation_main_theorems

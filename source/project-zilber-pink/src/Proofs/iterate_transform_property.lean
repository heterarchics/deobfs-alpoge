import Proofs.monotone_in_bound
import Proofs.ominimal_definability

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic K K.P Filter Matrix
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)

theorem A_one_A_j_eq_A_j_plus_one {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem preserved_property_under_transform {F : ℕ → ℕ} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (g : fast_growing_structure F) : image_density_property (iterate_99 F) := by
  intro D R b h l
  have := bounded_equivalence_extension.sc_from_ack_two holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : growth_param_conditions (A 200 R) := (sc_from_ack_two h.1).f_preserves_bound 200
  have lambda_slope : A 1 (A 200 R) ≤ b := (A_one_A_j_eq_A_j_plus_one 200).trans_le ((A_9i_le_iterated_F g R (j := 201) (i := 0) (k := 99)).trans (iterate_bound_by_threshold g l))
  have d1 : derivation_eval_structure (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * inner_product_of_Z_up D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, uniformly_expressible_family D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := predicate_approximation_truncation (sc_from_ack_two h.1) 200
  have d2 : derivation_eval_structure (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * inner_product_of_Z_up D y := predicate_approximation_truncation (sc_from_ack_two h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * inner_product_of_Z_up D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, uniformly_expressible_family D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * inner_product_of_Z_up D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy specialization_transfer_preservation_polynomial_evaluation_and_n
    obtain ⟨g_at_base, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * inner_product_of_Z_up D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * inner_product_of_Z_up D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * inner_product_of_Z_up D y := by gcongr
      _ ≤ u * inner_product_of_Z_up D y := by gcongr
  have r1 := asymptotic_relation_real_one_dim B d1 e1 lambda_slope (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact asymptotic_relation_real_two_dim B d2 e2 (fun _ _ _ _ tt s y hy specialization_transfer_preservation_polynomial_evaluation_and_n => s y hy (specialization_transfer_preservation_polynomial_evaluation_and_n.trans tt)) lambda_slope (norm_nonneg y) le_rfl y hy le_rfl

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering

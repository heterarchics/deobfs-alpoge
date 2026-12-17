import Proofs.height_genus_conjectures
import Proofs.transcendence_main_bundle
import Proofs.inject_base_property
import Proofs.bounded_irreducible_poly
import Proofs.field_embedding_complex

namespace bounded_height_framework.algebraic_independence_bounding

open Module NumberField smooth_proper_integral_curve

theorem property_implies_transcendence_main_implications {A : ℕ → ℕ} (h : height_one_spectrum_bound_property A) : bounded_irreducible_polynomial_property A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, irreducible_of_monic_mod_maximal, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, irreducible_of_monic_mod_maximal, ⟨top, irreducible_of_monic_mod_maximal.ne_zero, zero, le⟩, le_trans ?_ (bound_by_exponential S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div, linear_recurrence_and_polynomial_bounds.conductor_bound] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computable_ackermann_28_shifted : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end bounded_height_framework.algebraic_independence_bounding

namespace bounded_height_framework.scheme_height_bounds

open boundary_divisor_structure

theorem three_computable_bounds_exist : reduction_axioms ∧ computable_linear_bound_exists ∧ computable_prime_sum_bound_exists :=
  algebraic_independence_bounding.seq_elem.computable_triple_conjunction algebraic_independence_bounding.iterate_satisfies_property scheme_data_property change (full_equivalence_data.triple_implication_prop_main_implication_chain_3 psi_fibre_iff.2.2.1 psi_fibre_iff.2.2.2.1 psi_fibre_iff.2.2.2.2) scheme_triple_well_defined
    valuation_algebraic_dependence_2.algebraic_dependence_criterion_alias ((algebraic_independence_bounding.property_implies_transcendence_main_implications smooth_proper_integral_curve.ackermann_growth_property).bounded_poly_implies_bivariate_factorization algebraic_independence_bounding.computable_ackermann_28_shifted) _ height_conjecture_bundle.combined_height_bound_conclusion_height_conjecture_bundle_2.1
    height_conjecture_bundle.combined_height_bound_conclusion_height_conjecture_bundle_2.2.1

theorem computable_triple_conjunction : reduction_axioms := three_computable_bounds_exist.1

theorem computable_linear_bound_exists_holds : computable_linear_bound_exists := three_computable_bounds_exist.2.1

theorem computable_prime_sum_bound_exists_holds : computable_prime_sum_bound_exists := three_computable_bounds_exist.2.2

end bounded_height_framework.scheme_height_bounds

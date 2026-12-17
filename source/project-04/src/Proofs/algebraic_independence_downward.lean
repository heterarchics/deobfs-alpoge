import Proofs.schanuel_height_dichotomy
import Proofs.homogenization_kernel_map

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.main_multivariable_approximation

theorem property_downward_closed_algebraic_independence_derivations_3 {N : ℕ} {S S' : Set (complex_vector_main_multivariable_approximation N)} (hS : S' ⊆ S) (h : commutative_image_property S) :
    commutative_image_property S' :=
  fun f hf bilinear_form_action_on_f_i => h f hf fun z => hS (bilinear_form_action_on_f_i z)

theorem second_implication_chain_holds : second_chain_to_homogeneous_vanishing_adjoin := by
  intro valuation_quadratic_bounds intro_hypothesis_2 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := computable_polynomial_axioms_and_schanuel.prop_implication_j.adjoin_is_finite_degree k y
  have hV : has_transcendence_basis k (computable_polynomial_axioms_and_schanuel.prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin n :=
    ⟨_, (computable_polynomial_axioms_and_schanuel.prop_implication_j.lift_equiv_unique hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → property_v_valuation_subring_cover k (computable_polynomial_axioms_and_schanuel.prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin n :=
    fun quadratic_form_real_part_nonnegativity => valuation_quadratic_bounds k (computable_polynomial_axioms_and_schanuel.prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb) n quadratic_form_real_part_nonnegativity hV
      (property_downward_closed_algebraic_independence_derivations_3 (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (computable_polynomial_axioms_and_schanuel.prop_implication_j.homogeneous_vanishing_implies_in_kernel k y hf hfy)) hS)
  exact intro_hypothesis_2.2 _ _ (computable_polynomial_axioms_and_schanuel.prop_implication_j.lift_equiv_unique hb).toRingEquiv (intro_hypothesis_2.1 k _ n hV hG)

end bounded_height_framework.algebraic_independence_derivations

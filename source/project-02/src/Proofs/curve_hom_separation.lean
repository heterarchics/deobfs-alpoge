import Proofs.fiberwise_factorization_shift
import Proofs.subalgebra_approx_discriminant
import Proofs.integral_extension_finiteness

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations)
open discriminant_fiber_algebra (proper_flat_cover_structure shift vanishing_hom_set)

private def curve_gen_to_ring {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem equalizer_rank_one_discriminant_fiber_algebra {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : x ≠ x') : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have existence_of_differentiable_determinant_function : Subalgebra.toSubmodule (AlgHom.equalizer x x') =
      LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have kernel_nonzero : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e =>
    h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [existence_of_differentiable_determinant_function, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective kernel_nonzero)).rank_eq]
  simp

private theorem injectivity_on (cl : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : discriminant_fiber_algebra.subalgebra_genus_properties) {g k : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g}
    (hC : C.good_hypotheses) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ}
    (h : ∀ j : Fin k, x (curve_gen_to_ring C j) = x' (curve_gen_to_ring C j)) : x = x' := by
  by_contra kernel_nonzero
  refine kernel_nonzero (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := discriminant_fiber_algebra.decomposition_with_remainder_in_ideal cl product_gaussian_measure hC _ (equalizer_rank_one_discriminant_fiber_algebra kernel_nonzero) (k := k)
    (by omega) (by omega) y
  have e' : y = y' + ∑ j, a j • curve_gen_to_ring C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, discriminant_fiber_algebra.subalgebra_smul_coe_hahn_series, curve_gen_to_ring] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def difference_polynomial_analytic_shift_and_subalgebra {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (curve_gen_to_ring C k) - x' (curve_gen_to_ring C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (curve_gen_to_ring C j) - x' (curve_gen_to_ring C j)) * MvPolynomial.X j

private theorem difference_polynomial_eval_analytic_shift_and_subalgebra {g k : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (difference_polynomial_analytic_shift_and_subalgebra C k x x') = x (curve_gen_to_ring C k) - x' (curve_gen_to_ring C k) +
      ∑ j : Fin k, (x (curve_gen_to_ring C j) - x' (curve_gen_to_ring C j)) * a j := by
  simp only [difference_polynomial_analytic_shift_and_subalgebra, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem nonvanishing_discriminant_for_distinct_embeddings (cl : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : discriminant_fiber_algebra.subalgebra_genus_properties) {g k : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g}
    (hC : C.good_hypotheses) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') :
    difference_polynomial_analytic_shift_and_subalgebra C k x x' ≠ 0 := fun e =>
  h (injectivity_on cl product_gaussian_measure hC hk fun j => by
    have h0 := difference_polynomial_eval_analytic_shift_and_subalgebra x x' (0 : Fin k → ℂ)
    have h1 := difference_polynomial_eval_analytic_shift_and_subalgebra x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem main_transcendental_result_holds : conclusion_h := by
  classical
  intro e g k C hC hk
  refine ⟨fun x x' h => injectivity_on e.lattice_reduction_axioms e.subalgebra_genus_properties_2 hC hk fun j => h j _ rfl, fun B Z hB morphism_evaluation_at_points => ?_⟩
  have hfin : (vanishing_hom_set C.ring B ∪ Z).Finite :=
    (discriminant_fiber_algebra.finite_integral_extension e.subalgebra_genus_properties_2 e.disc_and_sep e.monic_discriminant (e.subalgebra_genus_properties_2.1 g C hC) hB).union morphism_evaluation_at_points
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, difference_polynomial_analytic_shift_and_subalgebra C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    nonvanishing_discriminant_for_distinct_embeddings e.lattice_reduction_axioms e.subalgebra_genus_properties_2 hC hk (Finset.mem_offDiag.1 hp).2.2,
    fun a φ hQ hφ x hx x' hx' hxx => ?_⟩
  by_contra kernel_nonzero
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', kernel_nonzero⟩) ?_
  have e' : φ = curve_gen_to_ring C k + ∑ j, a j • curve_gen_to_ring C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, discriminant_fiber_algebra.subalgebra_smul_coe_hahn_series, curve_gen_to_ring, shift]
      using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at hxx
  simp only [difference_polynomial_eval_analytic_shift_and_subalgebra, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination hxx

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra

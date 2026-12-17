import Proofs.bounded_degree_implications
import Proofs.adjoin_degree_bounds_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.Y
open Set TensorProduct MvPolynomial IntermediateField transcendence_main_conjectures.S transcendence_main_conjectures.derivation_valuation_transfer.S
theorem limit_result_composition_covering_transfer_prime_ideals (algebraic_closing_transfer_result : transcendence_main_conjectures.S.algebraic_closing_transfer) (quotient_dist_eq_when_additive : derivation_approximation_framework.alg_closed_intermediate_field_adjoin) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) : transcendence_main_conjectures.Y.main_conclusion_two := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w G fg ir hR p ⟨mp, bp, valuation_subalgebra_mul_closed, ap, dp⟩ q' ⟨map_int_poly_to_rat, geometric_sum_def, aeval_zero_iff_under_algebraic_independence, val_in_ring_of_int, dq⟩ gp
  obtain ⟨F, _, _, η, monomial_basis_function, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := to_function.2 k L fg F
  have ld := (to_function.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have morphism_evaluation_at_points (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : sc_nnreal (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, tensor_lift_apply_pure]
  have e2 (o) : sc_nnreal (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, tensor_lift_apply_pure]
  have embed_torsion (q : π → k) : w q = fun o => sc_nnreal (aeval q) (.id k L) (a (some o)) / sc_nnreal (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, w_prime_eq⟩ : ∃ w' : Option σ → L', (w' = relative_trdeg_of_embeddings (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => sc_nnreal (aeval η) j (a (some o)) / sc_nnreal (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : respects_quadratic_scaling k (w q ∘ some) c) : respects_quadratic_scaling F (w' ∘ some) (j ∘ c) := by
    rw [embed_torsion] at h
    rw [w_prime_eq]
    exact coepp_transfer ld morphism_evaluation_at_points ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := algebraic_independent_iff_trivial_coep.1 (by simpa [Function.comp_def] using r p mp bp (algebraic_independent_iff_trivial_coep.2 ap))
  have pair_relation_def : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => valuation_subalgebra_mul_closed (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [w_prime_eq]
    refine rel ld morphism_evaluation_at_points ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← embed_torsion]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := sup_value a' pair_relation_def z
  replace d : minpoly_nat_degree_degree_finrank_bounds F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := quotient_dist_eq_when_additive k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact algebraic_closing_transfer_result k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (monomial_basis_function c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => pair_relation_def (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (aeval_zero_iff_under_algebraic_independence : map (eval q) R ≠ 0) (val_in_ring_of_int : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ minpoly_nat_degree_degree_finrank_bounds k (w q)) : adjoin k (range (w q)) = C :=
    eq (sup_value val_in_ring_of_int aeval_zero_iff_under_algebraic_independence (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [w_prime_eq] at this
      rw [embed_torsion]
      exact mem_2 ld morphism_evaluation_at_points ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) monomial_basis_function this) fun ν _ c int_matrix_to_complex_matrix h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (int_matrix_to_complex_matrix n)))) (linear_independent_of_algebraic_independent (r q m n (alg_indep_implies_polynomial_vanishing val_in_ring_of_int h)))).trans (d.trans dq)
  exact (key p mp bp valuation_subalgebra_mul_closed ap dp).trans (key q' map_int_poly_to_rat geometric_sum_def aeval_zero_iff_under_algebraic_independence val_in_ring_of_int dq).symm
end transcendence_main_conjectures.delta_integrality_discriminant.Y

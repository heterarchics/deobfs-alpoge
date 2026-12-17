import Proofs.p_basis_jacobian_trace
import Proofs.mv_poly_eval_independence
import Proofs.valuation_subring_eventually
set_option autoImplicit false

noncomputable section
namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open MvPolynomial Filter IsLocalRing reduction_valuation_roth E291425 M
theorem M.analytic_not : no_diagram_at_iterated_height := irreducible_mod_p_from_valuation fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (irreducible_preserved_under_specialization i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [reduce_polynomial, support_map_of_injective _ (Int.castRingHom dual_algebraic_closure_Q).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.m_theorem (K : Type) [Field K] [r : good_ring K] : fg_and_rational_algebraic K := subfield_closure_is_fg r.fg r.reg
theorem M.residue_coeq {K : Type} [Field K] (O : ValuationSubring K) (a : O) : real_span_lie O a = residue O a := dif_pos a.2
theorem M.bounded_degree_evaluation_transfer {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in approximation_transfer_3, P p := eventually_inf_principal.2 h
theorem computable_int_mod : exists_reduction_family := by
  refine ⟨@W, bounded_degree_evaluation_transfer (.of_forall fun p q => (log2_color_count trivial_extension_instance q).lt), fun K _ _ a => bounded_degree_evaluation_transfer ((mem_2 (transcendence_basis_set_properties (m_theorem K)).2 a).mono fun p h q => h _ (log2_color_count (m_theorem K) q)),
    fun K K' _ _ _ _ α => bounded_degree_evaluation_transfer (valuation_subring_comap_ring_hom_multivariate_eval_valuation (m_theorem K) analytic_not (m_theorem K') α), fun K K' ι _ _ _ _ _ _ g hg => bounded_degree_evaluation_transfer ?_, fun K ι _ _ _ z hz => bounded_degree_evaluation_transfer ?_⟩
  · obtain ⟨f, b⟩ := transcendence_basis_set_properties (m_theorem K')
    have := Fintype.ofFinite ι
    filter_upwards [is_unit_of_is_unit_submodule (m_theorem K') analytic_not b (m_theorem K) hg, eventually_all.2 fun i => mem_2 b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (log2_color_count (m_theorem K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => residue_linear_independence o.monotone_in_exponent_height_place_bounds_3.1 (β := o.β) (fun a k => ((congrArg o.β (residue_coeq _ a)).symm.trans
      (o.monotone_in_exponent_height_place_bounds_3.2 a)).trans (residue_coeq _ ⟨_, k⟩)) (h _ (log2_color_count (m_theorem K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (residue_coeq _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := transcendence_basis_set_properties (m_theorem K)
    filter_upwards [reduction_map_adjoin_preserved b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (log2_color_count (m_theorem K) q)
    lift z to ι → W K p using h.mem
    rw [show (real_span_lie (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => residue_coeq _ (z i)]
    exact @ValuationDivisibilityCondition.project_x _ _ _ _ _ _ h _ (log2_color_count trivial_extension_instance q).main_product_construction o.β.toAlgebra
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent

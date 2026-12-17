module
public import Proofs.algebra_map_adjoin

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}
theorem integral_basis_span {G : ℕ → ℕ} (hC : integral_span G) (E : alg_indep_data_algebraic_independence_bounding) (ψ : fraction_ring_of_integral_domain g →+* E.K) {s : ℕ}
    (hw : E.good_tuple_structure_truncated_gauge_approximation s fun o => ψ (algebra_map_option_sum g M o)) :
    ∃ z : Fin (G s) → fraction_ring_of_integral_domain g, E.good_tuple_structure_truncated_gauge_approximation (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ subfield_closure_from_range g M ∧ IsIntegral (adjoin_subalgebra_from_range g M) (z i)) ∧
      ∀ x ∈ subfield_closure_from_range g M, IsIntegral (adjoin_subalgebra_from_range g M) x →
        x ∈ Submodule.span (adjoin_subalgebra_from_range g M) (Set.range z) := by
  classical
  set w := fun o => ψ (algebra_map_option_sum g M o)
  obtain ⟨z', bounded_submodule_family, hz', h_deformation⟩ := hC E s _ w hw
  set psi_cast_compat : fraction_ring_of_integral_domain g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ subfield_closure_from_range g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (subfield_closure_from_range g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨algebra_map_option_sum g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have h_alg_map : ∀ r ∈ adjoin_subalgebra_from_range g M, ψ r ∈ adjoin_range_bounded_integral_presentation w := by
    have hle : adjoin_subalgebra_from_range g M ≤ (adjoin_range_bounded_integral_presentation w).comap psi_cast_compat := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have h_adjoin_range_covered : ∀ t ∈ adjoin_range_bounded_integral_presentation w, ∃ r ∈ adjoin_subalgebra_from_range g M, ψ r = t := by
    have hle : adjoin_range_bounded_integral_presentation w ≤ (adjoin_subalgebra_from_range g M).map psi_cast_compat := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨algebra_map_option_sum g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : adjoin_subalgebra_from_range g M →ₐ[ℚ] adjoin_range_bounded_integral_presentation w :=
    (psi_cast_compat.comp (adjoin_subalgebra_from_range g M).val).codRestrict _ fun r => h_alg_map r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := h_adjoin_range_covered t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (adjoin_range_bounded_integral_presentation w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (adjoin_subalgebra_from_range g M) (fraction_ring_of_integral_domain g)) := RingHom.ext fun _ => rfl
  have h_rk_apply : ∀ x, IsIntegral (adjoin_range_bounded_integral_presentation w) (ψ x) → IsIntegral (adjoin_subalgebra_from_range g M) x := by
    rintro x ⟨p, pm_intertwining, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) pm_intertwining
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z h_factorization_3 psi_lt_bound using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (psi_lt_bound i).symm
  refine ⟨z, bounded_submodule_family, fun i => ⟨h_factorization_3 i, h_rk_apply _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : subfield_closure_from_range g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h_deformation _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

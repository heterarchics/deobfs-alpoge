module
public import Proofs.derivation_linear_combination
public import Proofs.transcendence_basis_growth
public import Proofs.growth_iteration_transcendence
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace growth_derivations_and_transcendence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g (y ∘ e) a := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_alg_indep_apply ?_, h_second_component_24.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end growth_derivations_and_transcendence

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding growth_derivations_and_transcendence in
theorem inductive_step_instance : growth_derivations_and_transcendence := by
  intro h_one_le_prod G G' hG hT bound_result_2 g k _ _ θ r ι _ ρ hρ ω grothendieck_group hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := h_one_le_prod k r ι ρ hρ ω grothendieck_group hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := existence_of_standard_basis Φ₀
  obtain ⟨m, T, hgm, subgroup_index_finite, h_t_upper, log_height_upper_bound_height_bounds_and_monotonicity⟩ := transcendence_basis_existence_growth_derivations_and_transcendence hG bound_result_2 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (iterate_monotone_teichmuller_lift_construction_3 hG hi m).trans subgroup_index_finite
  have h_g_dominates : g ≤ G' g := hgm.trans ((monotone_growth_bound hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have h_generic : vars_avoiding_subgroup (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have place_log_norm_eq := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := lower_bound_linear_growth_derivations_and_transcendence hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, bounded_height_number_field_structure.mono h_g_dominates (bounded_height_number_field_structure.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold derivations_and_power_series_independence.eval_poly_ring_hom
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [h_generic]
    exact h_t_upper.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (mu_factor.rename _).mono h_g_dominates, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact poly_vanishing_at_theta
  · rw [h_generic]
    exact invariant_under_equiv_aeval_homogeneous_invariance e ((log_height_upper_bound_height_bounds_and_monotonicity l).mono (by simpa using hmono 0 (by omega)))
  · rw [h_generic]
    exact invariant_under_equiv_aeval_homogeneous_invariance e ((iterate_ten_height_bound hG hT.1 hD Φ ha h_t_upper hgm log_height_upper_bound_height_bounds_and_monotonicity i l).mono (hmono 10 (by omega)))

end valuation_height_bounds_3.derivation_height_main

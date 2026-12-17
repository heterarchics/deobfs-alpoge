module
public import Proofs.valuation_poly_annihilation
public import Proofs.growth_iteration_bound
public import Proofs.algebraic_independence_approx
public import Proofs.height_integrality_etale
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations
open bounded_height_framework.V.algebraic_independence_bounding

theorem transcendence_degree_iteration_step {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {S : number_field_setup} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup (G g) θ P o ξ C) {x : C} (hx : bounded_dependence_with_constant (G (G g)) Γ.u x) :
    bounded_dependence_with_constant (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : size_bound_class.entropy_admissibility G := hT.1
  let E : alg_indep_data_algebraic_independence_bounding :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have analytic_approx : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have iterated_tower_bounds_2 : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have h_iso : G g + 1 ≤ G (G g) := hG.iterate_growth_bound_growing_function_iteration_bounds 1 (G g)
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact step_conditional_strong_bound.algebraic_independence_sum_extension (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have not_indep_x : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.alg_indep_over_E_iff_Q _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ weighted_monomial_function not_indep_x

end valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations

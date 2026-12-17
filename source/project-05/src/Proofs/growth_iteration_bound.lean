module
public import Proofs.algebraic_independence_approx
public import Proofs.nonvanishing_poly_eval
public import Proofs.derivation_lift_extension
public import Proofs.derivation_transcendence_3
public import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace step_conditional_strong_bound

theorem algebraic_independence_sum_extension {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : bounded_dependence_with_constant m u x) : bounded_dependence_with_constant m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem iterate_dominance {G G' : ℕ → ℕ} (h : level_relation 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.lift_iterate_monotone le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.lift_iterate_monotone (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, iterated_99_composition] using h.2 g

end step_conditional_strong_bound

open step_conditional_strong_bound in
theorem main_result_growth_section : step_conditional_strong_bound := by
  intro hsub implies_hecke_eigenvec_and_sl2_triple_3 G G' left_kernel_of_one_minus_eps hT h_intro_var_25 S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : size_bound_class.entropy_admissibility G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := iterate_dominance left_kernel_of_one_minus_eps g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.lift_iterate_monotone hij le_rfl
  obtain ⟨Q, η, hη, hQ, h_theta_bound_5, hspec⟩ := number_field_setup.transcendence_data_transcendence_setup.auxiliary_transfer_existence S hG h_intro_var_25 Γ
  obtain ⟨t, ht⟩ := number_field_setup.transcendence_data_transcendence_setup.derivation_sum_decomposition S Γ
  obtain ⟨H, hH, h_diff_implies_strict⟩ := number_field_setup.transcendence_data_transcendence_setup.subgroup_bound_from_relation S hsub implies_hecke_eigenvec_and_sl2_triple_3 Γ t ht hη hQ hspec
  have boolean_component_weight : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.le_iterate_self 2 _)
  have h_choose_12 : ∀ l, bounded_dependence_with_constant (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have h_bounded_dependence_26 : ∀ l, bounded_dependence_with_constant (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => algebraic_independence_sum_extension _ (h_theta_bound_5 l)
  obtain ⟨o', z, hz, hij_result, hzs⟩ :=
    S.difference_approximation_leq hL.bounded_degree_polynomial_representation_height_integrality_etale_results hgm hS boolean_component_weight Γ.map_4 hQs h_choose_12 h_bounded_dependence_26
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.le_iterate_self 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', h_transcendence_setup, h_transcendence⟩ := S.algebraic_independent_subfamily_transcendence_setup hL.dependent hG boolean_component_weight hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (h_theta_bound_5 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, h_diff_implies_strict, hz, hij_result, (S.alg_indep_over_E_iff_Q _).2 h_transcendence_setup, fun l => (h_transcendence l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end valuation_height_bounds_4.derivation_height_main

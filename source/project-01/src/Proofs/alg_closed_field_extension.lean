import Proofs.irreducibility_framework
import Proofs.valuation_alg_closure

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems

theorem transcendence_basis_fraction_ring : auxiliary_data_spectral_sl2_analytic → extension_to_algebraically_closed := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := derivation_approximation_framework.nonvanishing_rank_stop.measurable_sigma_exists_fiber hb.basis ℂ
  have forall_measurable := derivation_approximation_framework.nonvanishing_rank_stop.approximation_implies_relation j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.derivation_axioms_2 ℂ L).2.1 p _ forall_measurable
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨algebraic_closure_tensor_and_valuation_extension.FG_preserved_under_equiv j hb.fg top, forall_measurable.isTranscendenceBasis_iff_isAlgebraic.2 (derivation_approximation_framework.nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => algebraic_closure_tensor_and_valuation_extension.normal_form j hb.fg hb.basis forall_measurable top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.derivation_axioms_2 k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := algebraic_closure_tensor_and_valuation_extension.gauss_norm j (derivation_approximation_framework.nonvanishing_rank_stop.tensor_map_injective_field_embedding_algebraic_transfer (F := ℂ) algebraic_closure_tensor_and_valuation_extension.alg_elem_in_bot_over_alg_closed j hb.basis forall_measurable) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end ideal_saturation_main_theorems

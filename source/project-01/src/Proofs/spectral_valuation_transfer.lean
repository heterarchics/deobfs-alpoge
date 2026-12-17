import Proofs.equiv_polynomial_axioms
import Proofs.polynomial_substitution_idioms

set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems.E
open linear_forms_and_integrality_conditions
theorem main_result_E_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → valuation_ring_transfer_property := by
  intro _ _ s N c d e K L _ _ φ F mu
  refine ⟨fun Z ⟨h1, z, m, h2, h3, h4⟩ => ⟨fun α => ⟨_, h1 α, (coeff_map φ F α).symm⟩, fun t => φ ∘ z t, fun u t => φ (m u t),
    fun t => ⟨fun q => ⟨_, (h2 t).1 q, rfl⟩, fun u => ⟨_, (h2 t).2 u, rfl⟩⟩, matrix_inverse_iff_entrywise_inverse.2 fun u r => (map_preserves_inverse_condition φ u r).2 (congrArg φ (matrix_inverse_iff_entrywise_inverse.1 h3 u r)), fun l => ?_⟩,
    fun O Z sub ⟨h1, z, m, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := h4 l
    exact ⟨fun j => map φ (q j), fun j => ⟨(Finset.sup_mono (support_map_subset φ (q j))).trans (a j).1, fun α => ⟨_, (a j).2 α, (coeff_map φ _ α).symm⟩⟩,
      (sigma_iff_under_map φ l e q).2 (congrArg (map φ) b)⟩
  let ψ : O →+* L := φ.comp O.subtype
  have inj : Function.Injective ψ := φ.injective.comp O.subtype_injective
  have pointwise_subset_of_family_eq : Z ⊆ Set.range ψ := fun x a => (sub a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  obtain ⟨F₀, e0⟩ := zmod_matrix_is_integer_lift ψ fun α => pointwise_subset_of_family_eq (h1 α)
  have e1 : map O.subtype F₀ = F := map_injective φ φ.injective ((map_map _ _ _).trans e0)
  choose z₀ int_mv_polynomial_eval using fun t q => pointwise_subset_of_family_eq ((h2 t).1 q)
  choose m₀ em using fun u t => pointwise_subset_of_family_eq ((h2 t).2 u)
  obtain rfl : (fun t => ψ ∘ z₀ t) = z := funext₂ int_mv_polynomial_eval
  obtain rfl : (fun u t => ψ (m₀ u t)) = m := funext₂ em
  rw [← e0] at h3 h4
  refine ⟨F₀, e1, lifts_to_property (z := z₀) (e := e) (fun α a => mu (e1 ▸ (support_map_of_injective F₀ O.subtype_injective).ge a)) fun l => ?_,
    mem_and_inv_mem_implies_reduction_nonzero (z := z₀) (m := m₀) fun u r => inj ((map_preserves_inverse_condition ψ u r).1 (matrix_inverse_iff_entrywise_inverse.1 h3 u r))⟩
  obtain ⟨q, a, b⟩ := h4 l
  choose q₀ eq using fun j => zmod_matrix_is_integer_lift ψ fun α => pointwise_subset_of_family_eq ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  exact ⟨q₀, map_injective ψ inj ((sigma_iff_under_map ψ l e q₀).1 b)⟩
end ideal_saturation_main_theorems.E

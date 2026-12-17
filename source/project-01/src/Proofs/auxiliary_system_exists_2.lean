import Proofs.jacobian_valuation_model
import Proofs.homogeneous_elimination_radical

namespace derivation_frame_existence
open MvPolynomial index_type_main

theorem auxiliary_system_exists_instance : nullstellensatz_certificates_exist := by
  intro n d
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (bounded_multi_indices n d) ℤ), U = ∑ α : bounded_multi_indices n d, monomial α.1 (X α) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by rw [hU]; exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (mem_2.1 α.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPolynomial (bounded_multi_indices n d) ℤ →+* MvPolynomial (subexponential_growth_ultrafilter_limit_independence n) ℤ, ∀ α, ρ (X α) = X α.1 := ⟨(rename Subtype.val).toRingHom, fun α => rename_X _ α⟩
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map ((val F).comp ρ) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, hU, map_sum]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((index_var (e := d) hF).trans (if_pos rfl)))
    rw [map_monomial, RingHom.comp_apply, hρ, val, eval₂Hom_X']
  obtain ⟨s, N, φ, G, h1, h2⟩ := elim (U := fun j => pderiv j U) fun j => hom.pderiv
  refine ⟨⟨s, N, fun l => ρ (φ l), fun l i j => map ρ (G l i j), fun A _ F hF l i => ?_, fun L _ F h0 hF sum_is_type_fn => h2 L ((val F).comp ρ) fun i => ?_⟩⟩
  · have := congrArg (map ((val F).comp ρ)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    simp only [map_map]
    exact this.symm
  · simp only [e L F hF]
    exact nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz h0 hF i fun k _ ψ a b => congrFun (sum_is_type_fn k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i

end derivation_frame_existence

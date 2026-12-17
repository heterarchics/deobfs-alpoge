import Proofs.degree_finrank_bounds
import Proofs.quasi_finite_isolated_zeros
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_height_quasi_finite.S
open MvPolynomial

theorem equivalence_instance (adjoin_degree_finrank_bound_main : transcendence_main_conjectures.S.adjoin_degree_finrank_bound) (implies_Y : transcendence_main_conjectures.approximation_by_bounded_points) : transcendence_main_conjectures.S.isolated_zero_encard_bound := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine field_element_from_index fun P h => rank_bound_induction (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (implies_Y k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := adjoin_degree_finrank_bound_main k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end transcendence_main_conjectures.valuation_height_quasi_finite.S

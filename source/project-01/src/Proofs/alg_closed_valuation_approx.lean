import Proofs.transcendence_witness
import Proofs.product_form_degree_bound

set_option autoImplicit false
namespace transcendence_main_conjectures.degree_monotonicity_and_product_forms
open MvPolynomial Set

theorem adjoin_algebraic_of_algebraically_independent {k L ι : Type} [Field k] [IsAlgClosed k] [Field L] [Fintype ι] (ψ : k →+* L) (y : ι → k) (n : ℕ) (t : L) (H : derivation_frame_existence.primcodable_structure.polynomial_data_structure n (ψ ∘ y) t) : t ∈ ψ.range := by
  obtain ⟨a, a0, v, h⟩ := H
  choose P _ e using v
  obtain rfl : (fun i => ψ (aeval y (P i))) = a := funext fun i => (ring_hom_commutes_with_aeval_auxiliary_constructions ψ y (P i)).trans (e i)
  exact exists_root_extending_independent_tuple ψ (a := fun i => aeval y (P i)) (fun z => a0 (funext fun i => (congrArg ψ (congrFun z i)).trans (map_zero ψ))) h

theorem coeffs_union_of_finset (grw : transcendence_main_conjectures.valuation_extension_and_approximation) : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures := by
  intro k K _ _ _ _ _ φ ι _ y ψ
  clear_value ψ
  have al := adjoin_algebraic_of_algebraically_independent ψ y
  refine ⟨al, fun σ _ => ⟨fun n P ⟨a, h, e⟩ => ?_, fun e he Q => ?_⟩⟩
  · choose b hb using fun w => RingHom.mem_range.1 (al n _ (h w))
    obtain rfl : (fun w => ψ (b w)) = a := funext hb
    exact ⟨_, degree_2 b, e.trans (map_subst_x ψ b).symm⟩
  · have m : MapsTo ψ (range y ∪ range e) (range (ψ ∘ y) ∪ range (ψ ∘ e)) := fun x hx =>
      Or.imp (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) hx
    filter_upwards [Filter.eventually_ge_atTop Q.totalDegree, (Filter.eventually_all_finset Q.support.powerset).2 fun T _ =>
      ((grw ℂ ι (ψ ∘ y) (ψ (∑ α ∈ T, Q.coeff α))).2 (ψ ∘ e)).2 (sqrt_eight_lambda_eta ψ m (he.isAlgebraic _))] with n d h
    obtain ⟨a, a1, a2⟩ := rep Q d
    refine ⟨fun w => ψ (a w), fun w => ?_, (congrArg (map ψ) a2).trans (map_subst_x ψ a)⟩
    obtain ⟨T, t, u⟩ := a1 w
    exact (congrArg (fun x => derivation_frame_existence.primcodable_structure.polynomial_data_structure n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ x)) u).mpr (h T t)
end transcendence_main_conjectures.degree_monotonicity_and_product_forms

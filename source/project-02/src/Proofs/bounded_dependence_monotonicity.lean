module
public import Proofs.alg_indep_transfer

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace finite_set_domain_bound_properties

theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : bounded_height_number_field_structure g H) : bounded_height_number_field_structure g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : bounded_height_number_field_structure g H) :
    bounded_height_number_field_structure g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end finite_set_domain_bound_properties

open finite_set_domain_bound_properties in
theorem bounded_dependence_monotonicity_main : finite_set_domain_bound_properties := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, poly_degree_monotone_algebraic_independence_bounding hg (height_rename_injective_number_field_approximation_and_witt_vectors (Option.map_injective he) h_second_component_24), ?_⟩
  · exact fun h => h_alg_indep_apply (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have h_sum_elim_eq_2 : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, h_sum_elim_eq_2]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, h_remaining_21, map_zero] at h
    exact h.symm

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2

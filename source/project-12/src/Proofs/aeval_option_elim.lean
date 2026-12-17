module
public import Proofs.derivation_jacobian_implication

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework

namespace aeval_option_elim_commute_2

theorem aeval_option_elim_commute {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end aeval_option_elim_commute_2

theorem main_implication_chain_claim : main_implication_chain_jacobian := by
  intro h_extra_26 h_theta_transform h_assumption h_bound_43 h_intro_24 ι F _ _ _ _ T ρ x h g hx ⟨W, h_w_nonneg, h_first_2, hW⟩
  obtain ⟨β, h_alg_indep_apply, h_prod_nonneg, exists_orthogonal_nilpotent_element⟩ := h_bound_43 ι T W g h_w_nonneg h_first_2
  obtain ⟨D, hD⟩ := h_theta_transform ι T ρ
  refine ⟨(mv_polynomial_split_vars T W).coeff β, h_alg_indep_apply, h_prod_nonneg, ?_⟩
  rw [← aeval_option_elim_commute_2.aeval_option_elim_commute]
  have key := h_assumption (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (jacobian_matrix_of_polynomials T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mv_polynomial_split_vars T W)) β
    (fun j => hx.1 j j.2) (h_extra_26 ι F T ρ x hx) (fun k j => hD k j) ((h_intro_24 ι T ρ h W).trans hW)
    (fun β' hβ' => exists_orthogonal_nilpotent_element β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework

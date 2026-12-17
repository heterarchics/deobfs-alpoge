module
public import Proofs.galois_action_preservation
public import Proofs.galois_sum_pairing
public import Proofs.matroid_valuation_card_sum
public import Proofs.galois_integral_pairing
public import Proofs.span_approximation_identity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset pair_index_type_entropy_decomposition_determinant) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit S) (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, finite_strict_complete_distance.theta_log_map (S ⊓ h.p_adic_main_theorem σ Unit T) = Fintype.card h.D * finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := galois_sum_pairing_approximation.card_sum_meet_formula h S T
  have h2 := product_multiplicativity_entropy_decomposition_determinant.indep_2 h.A.prod hIJ (h.e Unit S) (galois_sum_pairing_approximation.preserved_under_extension_galois_sum_pairing_approximation h I S hS) (h.e Unit T)
    (galois_sum_pairing_approximation.preserved_under_extension_galois_sum_pairing_approximation h J T hT)
  rw [h2, h.log_cubed_map, h.log_cubed_map] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, finite_strict_complete_distance.theta_log_map (S ⊓ h.p_adic_main_theorem σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem sum_factorization_field_ext_galois_submodule_2 (I J : Finset pair_index_type_entropy_decomposition_determinant) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.finite_step_range_condition y) (hu : h.finite_step_range_condition u)
    (hyI : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit (y.step a))
    (u_in_recurrence : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, fin_sum_inclusion y (h.galois_action_on_W σ u) = Fintype.card h.D * y.step_mean * u.step_mean := by
  exact galois_sum_pairing_approximation.galois_sum_pairing_identity h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI u_in_recurrence

theorem sum_factorization_field_ext_galois_submodule_3 (p : h.W.M.F) (hp : global_stabilizer p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, fin_sum_inclusion y (h.galois_action_on_W σ p) = Fintype.card h.D * y.step_mean * p.step_mean := by
  exact galois_sum_pairing_approximation.sum_over_galois_extension_identity h (fun I J hIJ y u hy hu hyI u_in_recurrence => h.sum_factorization_field_ext_galois_submodule_2 I J hIJ y u hy hu hyI u_in_recurrence) p hp y

end Ext

end additive_combinatorics_sieve.Field

import Mathlib
import Proofs.transcendence_approximation
import Proofs.sigma_embedding_evaluation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open Filter Topology MvPolynomial transcendence_approximation_main.B
open ideal_geometry_conjectures.Z (matrix_entrywise_analytic_complex_structure_analytic_matrices unit_interval)

noncomputable section

theorem integral_closure_and_polynomial_relation_implies_derivation_compatibility : extension_rank_statement → pairwise_relation_polynomial → p_adic_log_spectrum_bound := by
  intro hE hΦ
  unfold p_adic_log_spectrum_bound
  intro n k x J T1 I hP
  classical
  obtain ⟨z, hasFDeriv_im_of_hasDerivAt, hj, hrel, hcst, symplectic_eta_identity⟩ := existence_of_upper_half_plane_lift hΦ k x J T1 I hP
  choose! o c0 c1 c2 abs_le_one_cases ho hmo using symplectic_eta_identity
  have hdom : IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices := ideal_geometry_conjectures.Z.germ_properties.analytic_subring_integral_domain
  have h_derivation_closure : ideal_geometry_conjectures.Z.derivation_closure_property_germ_foundation := ideal_geometry_conjectures.Z.germ_properties.derivation_closure_property_instance
  obtain ⟨zero_pos_def, hD0, existence_of_differentiable_determinant_function⟩ := @h_derivation_closure hdom
  obtain ⟨s0⟩ : Nonempty unit_interval := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let e2_product_positive : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, abs_le_one_cases i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (separating_model_data n) Empty (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive)
    (fun j => zero_pos_def (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j)) Empty.elim hP.finsupp_of_tuple fun G hG => by rw [← derivation_aeval_multivariate_poly zero_pos_def _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j := fun j => (hy j).1
  have l_ne_one : ∀ j, (l' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = zero_pos_def (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (option_to_index q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (aeval_vanishing_iff z hasFDeriv_im_of_hasDerivAt e2_product_positive hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨derivation_cross_ratio_identity_sigma_embedding_derivations z hasFDeriv_im_of_hasDerivAt e2_product_positive zero_pos_def hD0 φ D y' l' hy1 l_ne_one hD s0 i, (derivation_vanishes_iff_constant z hasFDeriv_im_of_hasDerivAt e2_product_positive zero_pos_def existence_of_differentiable_determinant_function φ D y' l' l_ne_one hD i).trans (hcst i),
        constant_sequence_in_subring z hasFDeriv_im_of_hasDerivAt e2_product_positive zero_pos_def φ D y' l' l_ne_one hD i, fun hi =>
          ⟨ho i hi, linear_fraction_identity_sigma_embedding_derivations z hasFDeriv_im_of_hasDerivAt e2_product_positive φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end transcendence_approximation_main

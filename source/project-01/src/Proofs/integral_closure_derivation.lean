import Mathlib
import Proofs.transcendence_approximation
import Proofs.sigma_embedding_evaluation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open Filter Topology MvPolynomial transcendence_approximation_main.B
open ideal_geometry_conjectures.Z (height_growth_analytic unit_interval)

noncomputable section

theorem derivation_compatibility_under_update_computable_height_bounds_4 : extension_rank_statement → pairwise_relation_polynomial → godel_class_exists := by
  intro hE hΦ
  unfold godel_class_exists
  intro n k x J T1 I hP
  classical
  obtain ⟨z, hasFDeriv_im_of_hasDerivAt, hj, hrel, hcst, symplectic_eta_identity⟩ := existence_of_upper_half_plane_lift hΦ k x J T1 I hP
  choose! o c0 c1 c2 matrix_divisibility_implies_subspace_preservation ho hmo using symplectic_eta_identity
  have hdom : IsDomain height_growth_analytic := ideal_geometry_conjectures.Z.germ_properties.analytic_subring_integral_domain
  have h_derivation_closure : ideal_geometry_conjectures.Z.derivation_closure_property_germ_foundation := ideal_geometry_conjectures.Z.germ_properties.derivation_closure_property_instance
  obtain ⟨norm_quotient_bound, hD0, existence_of_differentiable_determinant_function⟩ := @h_derivation_closure hdom
  obtain ⟨s0⟩ : Nonempty unit_interval := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let weighted_support_sup : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, matrix_divisibility_implies_subspace_preservation i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing height_growth_analytic) (extended_index_type_sieve_bilinear_intersection_axioms n) Empty (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup)
    (fun j => norm_quotient_bound (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j)) Empty.elim hP.homogeneous_independent_count_bound fun G hG => by rw [← derivation_aeval_multivariate_poly norm_quotient_bound _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing height_growth_analytic) = filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j := fun j => (hy j).1
  have l_ne_one : ∀ j, (l' j : FractionRing height_growth_analytic) = norm_quotient_bound (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (option_to_index q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (aeval_vanishing_iff z hasFDeriv_im_of_hasDerivAt weighted_support_sup hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨derivation_cross_ratio_identity_sigma_embedding_derivations z hasFDeriv_im_of_hasDerivAt weighted_support_sup norm_quotient_bound hD0 φ D y' l' hy1 l_ne_one hD s0 i, (derivation_vanishes_iff_constant z hasFDeriv_im_of_hasDerivAt weighted_support_sup norm_quotient_bound existence_of_differentiable_determinant_function φ D y' l' l_ne_one hD i).trans (hcst i),
        derivation_vanishes_on_secondary z hasFDeriv_im_of_hasDerivAt weighted_support_sup norm_quotient_bound φ D y' l' l_ne_one hD i, fun hi =>
          ⟨ho i hi, linear_fraction_identity_sigma_embedding_derivations z hasFDeriv_im_of_hasDerivAt weighted_support_sup φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end transcendence_approximation_main

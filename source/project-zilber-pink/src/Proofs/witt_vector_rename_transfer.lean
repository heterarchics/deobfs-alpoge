import Proofs.weight_bound_inductive_step
import Proofs.witt_vector_rename_weight

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map ev_rename_commute witt_vector_map_rename_compat rename_preserves_weighted_degree ghost_map_domain_rename)

section holds
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_rename_comp (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : triplet_structure p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_coeff, ev_coeff]
  rfl

theorem rename_preserves_membership_weight_bound_inductive_estimates (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep}
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) : rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ degree_2 p ω _
  rw [ghost_map_domain_rename]
  exact hQ (mem_support_iff.2 hb)

end holds

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem witt_vector_decomposition_weight_bound_inductive_estimates :
    alg_hom_extension p K d r m i = rename (reindex_dependency_map (fun y : lie_algebra_basis_structure r => (y, i)) (h_dep := ring_dim r m) (dep := constant_ring_dimension_map d r m) fun _ => rfl) :=
  ev_rename_commute (p := p) _

theorem witt_vector_map_compat (y : lie_algebra_basis_structure r) :
    WittVector.map (alg_hom_extension p K d r m i).toRingHom (teichm_ller_lift p (ring_dim r m) K y) = teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, i) := by
  rw [witt_vector_decomposition_weight_bound_inductive_estimates]
  exact witt_vector_map_rename_compat _ y

theorem witt_vector_map_of_teichmuller :
    triplet_structure.map (alg_hom_extension p K d r m i : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_ring_dimension_map d r m)) (evaluate_polynomials p K r m) = fun j => eval_rel_product p K d r m (j, i) := by
  funext j
  simp only [triplet_structure.map, evaluate_polynomials, eval_rel_product]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_vector_map_compat p K d r m i y

theorem mapped_module_inequality (k : ℕ) : (submodule_from_polys p K r m k).map (alg_hom_extension p K d r m i).toLinearMap ≤ submodule_from_polynomials p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 7 => (j, i))
    (h_dep := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_preserves_membership_weight_bound_inductive_estimates (ω := 1) _ _ hA'.1, rename_preserves_weighted_degree (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, witt_vector_map_of_teichmuller, eval_rename_comp (h_dep := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (eval_rel_product p K d r m),
    AlgHom.comp_apply]

theorem witt_vector_polynomial_rename (f : MvPolynomial (lie_algebra_basis_structure r) K) :
    alg_hom_extension p K d r m i (conjugate_tau p (ring_dim r m) K f) = conjugate_tau p (constant_ring_dimension_map d r m) K (rename (fun y => (y, i)) f) := by
  have key : (alg_hom_extension p K d r m i).comp (conjugate_tau p (ring_dim r m) K) = (conjugate_tau p (constant_ring_dimension_map d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, conjugate_tau, conjugate_tau, aeval_X, aeval_X, map_pow,
      ← witt_vector_map_compat p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem witt_vector_constraint_preservation (τ : lie_algebra_basis_structure r → ℝ) (x : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ x) :
    alg_hom_extension p K d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) K (fun y => τ y.1) x := by
  rw [witt_vector_decomposition_weight_bound_inductive_estimates]
  exact rename_preserves_weighted_degree (ω := fun y : lie_algebra_basis_structure r × Fin d => τ y.1) _ hQ

end copy

theorem linear_map_compatibility_public : witt_vector_map_rename_properties := fun p _ d r m k i =>
  ⟨mapped_module_inequality p _ d r m i k, witt_vector_polynomial_rename p _ d r m i, fun τ x Q hQ => witt_vector_constraint_preservation p _ d r m i τ x Q hQ⟩

end bounded_height_framework.A

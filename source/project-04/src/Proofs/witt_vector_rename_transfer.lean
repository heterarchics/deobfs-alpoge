import Proofs.weight_bound_inductive_step
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.number_field_data
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map evaluation_rename_compatibility_witt_filtration_valuation_bound witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound witt_vector_finsupp_map_domain_valuation)

section schanuel_condition_holds_transcendence_schanuel
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_rename_comp (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : valuation_ring_structure p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_variable, ev_variable]
  rfl

theorem rename_preserves_membership_weight_bound_inductive_estimates (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K h_dep}
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) : rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ max_fiber_cardinality p ω _
  rw [witt_vector_finsupp_map_domain_valuation]
  exact hQ (mem_support_iff.2 hb)

end schanuel_condition_holds_transcendence_schanuel

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem witt_vector_decomposition_weight_bound_inductive_estimates :
    alg_hom_extension p K d r m i = rename (reindex_dependency_map (fun y : join_of_ring_hom_ranges r => (y, i)) (h_dep := ring_dim_constant r m) (dep := constant_ring_dimension_map d r m) fun _ => rfl) :=
  evaluation_rename_compatibility_witt_filtration_valuation_bound (p := p) _

theorem witt_vector_map_compat (y : join_of_ring_hom_ranges r) :
    WittVector.map (alg_hom_extension p K d r m i).toRingHom (teichm_ller_lift p (ring_dim_constant r m) K y) = teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, i) := by
  rw [witt_vector_decomposition_weight_bound_inductive_estimates]
  exact witt_vector_map_rename_coeff _ y

theorem witt_vector_map_of_teichmuller :
    valuation_ring_structure.map (alg_hom_extension p K d r m i : computable_with_exp_bound K (ring_dim_constant r m) →+* computable_with_exp_bound K (constant_ring_dimension_map d r m)) (eval_rel_single p K r m) = fun j => eval_rel_product p K d r m (j, i) := by
  funext j
  simp only [valuation_ring_structure.map, eval_rel_single, eval_rel_product]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_vector_map_compat p K d r m i y

theorem mapped_module_inequality (k : ℕ) : (submodule_single p K r m k).map (alg_hom_extension p K d r m i).toLinearMap ≤ submodule_product_weight_bound_inductive_estimates p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 7 => (j, i))
    (h_dep := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_preserves_membership_weight_bound_inductive_estimates (ω := 1) _ _ hA'.1, witt_vector_rename_preserves_valuation_bound (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_commute, witt_vector_map_of_teichmuller, eval_rename_comp (h_dep := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (eval_rel_product p K d r m),
    AlgHom.comp_apply]

theorem witt_vector_polynomial_rename (f : MvPolynomial (join_of_ring_hom_ranges r) K) :
    alg_hom_extension p K d r m i (map_stab p (ring_dim_constant r m) K f) = map_stab p (constant_ring_dimension_map d r m) K (rename (fun y => (y, i)) f) := by
  have key : (alg_hom_extension p K d r m i).comp (map_stab p (ring_dim_constant r m) K) = (map_stab p (constant_ring_dimension_map d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow,
      ← witt_vector_map_compat p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem witt_vector_constraint_preservation (τ : join_of_ring_hom_ranges r → ℝ) (x : ℝ) (Q : computable_with_exp_bound K (ring_dim_constant r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K τ x) :
    alg_hom_extension p K d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) K (fun y => τ y.1) x := by
  rw [witt_vector_decomposition_weight_bound_inductive_estimates]
  exact witt_vector_rename_preserves_valuation_bound (ω := fun y : join_of_ring_hom_ranges r × Fin d => τ y.1) _ hQ

end copy

theorem linear_map_compatibility_public : witt_vector_map_rename_properties := fun p _ d r m k i =>
  ⟨mapped_module_inequality p _ d r m i k, witt_vector_polynomial_rename p _ d r m i, fun τ x Q hQ => witt_vector_constraint_preservation p _ d r m i τ x Q hQ⟩

end bounded_height_framework.A

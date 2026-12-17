module
public import Proofs.homogeneous_ideal_bound
public import Proofs.witt_vector_valuation_rename

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map evaluation_rename_compatibility_witt_filtration_valuation_bound witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound witt_vector_finsupp_map_domain_valuation)

namespace witt_vector_map_rename_properties

section holds
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_rename_comp (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : tree_truncation_data p ι S) :
    ev K h_dep (fun k => z (φ k)) = (ev K dep z).comp (rename (reindex_dependency_map φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X_eq_coeff, ev_X_eq_coeff]
  rfl

theorem rename_preserves_membership_weight_bound_inductive_estimates (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K h_dep}
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) : rename (reindex_dependency_map φ h) Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ dual_vector_sum_formula p ω _
  rw [witt_vector_finsupp_map_domain_valuation]
  exact hQ (mem_support_iff.2 hb)

end holds

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem witt_vector_frobenius_rename :
    alg_hom_extension p K d r m i =
      rename (reindex_dependency_map (fun y : move_type r => (y, i)) (h_dep := ring_dim r m) (dep := constant_level_map d r m) fun _ => rfl) :=
  evaluation_rename_compatibility_witt_filtration_valuation_bound (p := p) _

theorem witt_vector_frobenius_map_compat (y : move_type r) :
    WittVector.map (alg_hom_extension p K d r m i).toRingHom (teichm_ller_lift p (ring_dim r m) K y) = teichm_ller_lift p (constant_level_map d r m) K (y, i) := by
  rw [witt_vector_frobenius_rename]
  exact witt_vector_map_rename_coeff _ y

theorem witt_vector_map_comp_eq :
    (WittVector.map (p := p) (alg_hom_extension p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* computable_with_exp_bound K (ring_dim r m))) =
      WittVector.map (p := p) (C : K →+* computable_with_exp_bound K (constant_level_map d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (alg_hom_extension p K d r m i).commutes (x.coeff n)

theorem witt_vector_map_coefficient (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    tree_truncation_data.map (alg_hom_extension p K d r m i : computable_with_exp_bound K (ring_dim r m) →+* computable_with_exp_bound K (constant_level_map d r m)) (eval_rel_single p K r m (ρ i)) =
      fun j => polynomial_evaluation_map_height_bound_framework_4 p K d r m ρ (j, i) := by
  funext j
  simp only [tree_truncation_data.map, eval_rel_single, polynomial_evaluation_map_height_bound_framework_4]
  rw [eval₂_comp_left]
  have h := witt_vector_map_comp_eq p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact witt_vector_frobenius_map_compat p K d r m i y

theorem mapped_degree_bound (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    (submodule_single p K r m k (ρ i)).map (alg_hom_extension p K d r m i).toLinearMap ≤ submodule_from_polynomials p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (reindex_dependency_map (fun j : Fin 5 => (j, i))
    (h_dep := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_preserves_membership_weight_bound_inductive_estimates (ω := 1) _ _ hA'.1, witt_vector_rename_preserves_valuation_bound (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_commute, witt_vector_map_coefficient, eval_rename_comp (h_dep := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (polynomial_evaluation_map_height_bound_framework_4 p K d r m ρ),
    AlgHom.comp_apply]

theorem witt_vector_map_rename_commute (f : MvPolynomial (move_type r) K) :
    alg_hom_extension p K d r m i (map_stab p (ring_dim r m) K f) = map_stab p (constant_level_map d r m) K (rename (fun y => (y, i)) f) := by
  have key : (alg_hom_extension p K d r m i).comp (map_stab p (ring_dim r m) K) =
      (map_stab p (constant_level_map d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow,
      ← witt_vector_frobenius_map_compat p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem witt_vector_map_preserves_norm_ball (τ : move_type r → ℝ) (x : ℝ) (Q : computable_with_exp_bound K (ring_dim r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ x) :
    alg_hom_extension p K d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K (fun y => τ y.1) x := by
  rw [witt_vector_frobenius_rename]
  exact witt_vector_rename_preserves_valuation_bound (ω := fun y : move_type r × Fin d => τ y.1) _ hQ

end witt_vector_map_rename_properties

open witt_vector_map_rename_properties in
theorem witt_vector_map_module_instance : witt_vector_map_rename_properties := fun p _ K _ d r m k ρ i =>
  ⟨mapped_degree_bound p K d r m i k ρ, witt_vector_map_rename_commute p K d r m i,
    fun τ x Q hQ => witt_vector_map_preserves_norm_ball p K d r m i τ x Q hQ⟩

end bounded_height_framework.height_bound_framework.polynomial_data_structure

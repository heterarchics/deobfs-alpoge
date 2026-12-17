module
public import Proofs.indexed_module_currying

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem map_commutation_matrix (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → derivation_basis_structure ω W)) :
    (A.map (multiplicative_action_instance (derivation_basis_structure ω W) t)).map (p_adics_uncountable ω W κ' : (κ' → derivation_basis_structure ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (p_adics_uncountable ω W κ : (κ → derivation_basis_structure ω W) →ₗ[ℤ] (κ × D → W))).map
        (multiplicative_action_instance W (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← integer_matrix_action_coercion,
    curry_commutes_with_matrix_action]

theorem comap_map_commutation (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → derivation_basis_structure ω W)) :
    (B.comap (multiplicative_action_instance (derivation_basis_structure ω W) t)).map (p_adics_uncountable ω W κ : (κ → derivation_basis_structure ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (p_adics_uncountable ω W κ' : (κ' → derivation_basis_structure ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (multiplicative_action_instance W (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O))) := by
  ext y
  have h : (p_adics_uncountable ω W κ').symm (multiplicative_action_instance W (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O)) y) =
      multiplicative_action_instance (derivation_basis_structure ω W) t ((p_adics_uncountable ω W κ).symm y) := by
    apply (p_adics_uncountable ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← integer_matrix_action_coercion, curry_commutes_with_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem restrict_scalars_map_commutation_O (t : Matrix κ' κ O) (S : Submodule O (κ → derivation_basis_structure ω W)) :
    ((S.map (multiplicative_action_instance (derivation_basis_structure ω W) t)).restrictScalars ℤ).map (p_adics_uncountable ω W κ' : (κ' → derivation_basis_structure ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (p_adics_uncountable ω W κ : (κ → derivation_basis_structure ω W) →ₗ[ℤ] (κ × D → W))).map (multiplicative_action_instance W (at_4 ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨p_adics_uncountable ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (curry_commutes_with_matrix_action ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨multiplicative_action_instance (derivation_basis_structure ω W) t x, ?_, curry_commutes_with_matrix_action ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem restrict_scalars_comap_commutation_O (t : Matrix κ' κ O) (S : Submodule O (κ' → derivation_basis_structure ω W)) :
    ((S.comap (multiplicative_action_instance (derivation_basis_structure ω W) t)).restrictScalars ℤ).map (p_adics_uncountable ω W κ : (κ → derivation_basis_structure ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (p_adics_uncountable ω W κ' : (κ' → derivation_basis_structure ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (multiplicative_action_instance W (at_4 ω t)) := by
  ext y
  have h : (p_adics_uncountable ω W κ').symm (multiplicative_action_instance W (at_4 ω t) y) = multiplicative_action_instance (derivation_basis_structure ω W) t ((p_adics_uncountable ω W κ).symm y) := by
    apply (p_adics_uncountable ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, curry_commutes_with_matrix_action, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem sum_prod_distrib_precompose [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    multiplicative_action_instance W (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [mulVec_apply_x, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [equiv_permutation_matrix, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [equiv_permutation_matrix, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem direct_sum_map_commutation [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → derivation_basis_structure ω W))
    (B : Submodule ℤ (κ' → derivation_basis_structure ω W)) :
    (entropy_decomposition_determinant.sum_submodule A B).map (p_adics_uncountable ω W (κ ⊕ κ') : (κ ⊕ κ' → derivation_basis_structure ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (entropy_decomposition_determinant.sum_submodule (A.map (p_adics_uncountable ω W κ : (κ → derivation_basis_structure ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (p_adics_uncountable ω W κ' : (κ' → derivation_basis_structure ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (multiplicative_action_instance W (equiv_permutation_matrix (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [entropy_decomposition_determinant.sum_submodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [sum_prod_distrib_precompose]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [sum_prod_distrib_precompose, Submodule.mem_map_equiv]
    simp only [entropy_decomposition_determinant.sum_submodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end additive_combinatorics_sieve.Field

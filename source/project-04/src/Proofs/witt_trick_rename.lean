import Proofs.diophantine_complexity_bounds_2
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound (reindex_dependency_map evaluation_rename_compatibility_witt_filtration_valuation_bound witt_vector_map_rename_coeff witt_vector_rename_preserves_valuation_bound)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem wittrick_def_as_rename :
    split_vars_polynomial p K r m = rename (reindex_dependency_map (Sum.inl : Fin 2 → variable_type_a r)
      (h_dep := const_fin_fun 2 (m + 1)) (dep := fun _ : variable_type_a r => m + 1) fun _ => rfl) :=
  evaluation_rename_compatibility_witt_filtration_valuation_bound (p := p) _

private theorem wittrick_commutes_with_map (i : Fin 2) :
    WittVector.map (split_vars_polynomial p K r m).toRingHom (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K i) =
      teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K (.inl i) := by
  rw [wittrick_def_as_rename]
  exact witt_vector_map_rename_coeff _ i

private theorem wittrick_commutes_with_mvpoly_map (f : MvPolynomial (Fin 2) K) :
    split_vars_polynomial p K r m (map_stab p _ K f) = map_stab p _ K (rename Sum.inl f) := by
  have key : (split_vars_polynomial p K r m).comp (map_stab p (const_fin_fun 2 (m + 1)) K) =
      (map_stab p (fun _ : variable_type_a r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow,
      ← wittrick_commutes_with_map p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem wittrick_preserves_nonvanishing (τ : variable_type_a r → ℝ) (γ : ℝ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun i => τ (.inl i)) γ) : split_vars_polynomial p K r m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ := by
  rw [wittrick_def_as_rename]
  exact witt_vector_rename_preserves_valuation_bound (ω := τ) _ hP

end

theorem algebra_map_valuation_compatibility_holds : algebra_map_valuation_compatibility_diophantine_complexity_bounds := fun p _ K _ r m =>
  ⟨wittrick_preserves_nonvanishing p K r m, wittrick_commutes_with_mvpoly_map p K r m⟩

end bounded_height_framework.adelic_transcendence_setup

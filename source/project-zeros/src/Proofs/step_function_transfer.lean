module

public import Proofs.predicate_height_bounds
public import Proofs.involutive_renaming_permutation
public import Proofs.submodule_lattice_operations_2
public import Proofs.setoid_kernel_lattice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.renaming_permutation_actions normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem step_function_nonvanishing_transfer {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : related_by_perm_on_finset g I I') {u : w.A.M.F}
    (h : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I) Unit (u.step a)) :
    ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, h_zero_locus_prop, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [apply_perm_at_index] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant := ⟨apply_perm_at_index τ, apply_perm_at_index τ, hinv, hinv⟩
  have hσ : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n := fun _ => rfl
  have alg_hom_result : g.1 = perm_action_on_bounded_functions σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (size_preserved_by_symm_renaming hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := h_zero_locus_prop
  have h₁ : (rescaled_eta I).move g.1 = rescaled_eta I' := by rw [alg_hom_result, move_image_finset_renaming hσ I, hI]
  have h₂ : (sqrt_2 I).move g.1 = sqrt_2 I' := by rw [alg_hom_result, move_image_finset_alt hσ I, hI]
  intro a
  rw [step_commutes_with_action_probabilistic_independence_bounds]
  exact matroid_structure_entropy_decomposition_determinant_4.Hom.product_eval (φ := w.A.act.hom g) (fun U hU => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (membership_preserved_under_move h₁ h₂ hU)) (h a)

end spectral_character_approximation.concentration_and_measure_bounds.disjoint_laplace_transform

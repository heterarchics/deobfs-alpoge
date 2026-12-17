module
public import Proofs.diophantine_approximation_3

@[expose] public section

theorem bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.final_implication_holds : bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.final_implication_filtered_submodule_main_theorem := by
  intro h_bounded_height h_homogeneous_in_ideal quad_bound hCD h_integ_implies_ub hPR bounded_analytic hIn h_left_kernel_2 h_intro_46 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn h_left_kernel_2 h_homogeneous_in_ideal σ ν ζ φ n k hn hk
  have h_degree_bound_19 : 0 < bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.degree_bound_formula_filtered_submodule_main_theorem n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.degree_bound_formula_filtered_submodule_main_theorem
    positivity
  obtain ⟨κ, hκ⟩ :=
    h_intro_46 (bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.independent_pair_structure σ ν φ) (bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.depends_on_finitely_many_coords ζ φ) (Option σ) φ n _ hn h_degree_bound_19
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨n_kappa, n_count, hM⟩ := hκ m
  exact ⟨_, _, h_bounded_height h_homogeneous_in_ideal quad_bound hCD h_integ_implies_ub hPR bounded_analytic σ ν ζ φ n k k' _ κ m n_kappa n_count hn hk hk' hM le_rfl⟩

import Proofs.lattice_interpolation_height
import Proofs.witt_vector_valuation_rename
import Proofs.witt_filtration_frobenius
import Proofs.frobenius_lift_filtration

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open scoped NNReal BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem membership_preserved_under_map {γ : ℝ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 γ) :
    algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) _ 1 γ :=
  witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (dep := color_assignment ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem total_degree_membership_bound [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (hP : P.totalDegree ≤ k) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem evaluation_in_filtration_module [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : grid_index_type fun _ : κ => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
        (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) (monomial B 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * field_extension_degree p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ)
      1 m (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
    simpa using graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) := by
    simpa using frobenius_twist_weight_rename.filtration_aeval_bound (witt_filtration_valuation_bound.elementary_sym_monotone (p := p)) zero_le_one hu (hρ c)
  refine witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hz (mem_closed_sublevel_iff.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem multivariate_hilbert_nullstellensatz_bound_holds : multivariate_hilbert_nullstellensatz_bound := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => membership_preserved_under_map (total_degree_membership_bound hn ?_),
    fun B => membership_preserved_under_map (evaluation_in_filtration_module ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end multivariate_polynomial_homogeneous.tower_double_exp_bound

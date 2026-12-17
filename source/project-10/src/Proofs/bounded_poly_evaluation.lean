import Proofs.hilbert_nullstellensatz_core
import Proofs.witt_vector_valuation_rename
import Proofs.witt_filtration_frobenius
import Proofs.frobenius_lift_filtration

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section telescoping_section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem rename_composition :
    pair_shift (κ := κ) (φ := φ) (s := s) p n =
      rename (witt_filtration_valuation_bound.reindex_dependency_map (h_dep := fun _ : ι => n) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem maps_into_target_set {γ : ℝ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 γ) :
    pair_shift (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  rw [rename_composition]
  exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound _ hQ

theorem frobenius_image_in (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (hP : P.totalDegree ≤ k) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := algebra_map_homogeneous_degree_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_valuation_set_iff_val_eq.1 h a ha]
  have h_k_delta_bound_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_k_delta_bound_2

theorem eval_monomial_degree_bound_hilbert_nullstellensatz_core (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))
      (monomial B 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * dual_vector_sum_formula p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := fun l => by
    have h := graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) := fun c => by
    have h := frobenius_twist_weight_rename.filtration_aeval_bound (witt_filtration_valuation_bound.filtration_F_is_monotone (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (dual_vector_sum_formula p 1 B) := by
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hz hA

end telescoping_section

theorem evaluation_membership_bounds_hilbert_nullstellensatz_core_2 : evaluation_membership_bounds_hilbert_nullstellensatz_core_3 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact maps_into_target_set (frobenius_image_in hn _ h1)
  · intro B
    exact maps_into_target_set (eval_monomial_degree_bound_hilbert_nullstellensatz_core ρ hρ hn B)

end bounded_height_framework.hilbert_nullstellensatz_core

module
public import Proofs.witt_vector_variables

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def interval_index_set (u : tree_node_tree_pullback_submodule dep) : Set (tree_node_tree_pullback_submodule dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def auxiliary_polynomial_variable_filtration_witt_coefficient (u : tree_node_tree_pullback_submodule dep) : computable_with_exp_bound (computable_with_exp_bound K dep) dep := frobenius_composition p dep K (X u) - C (X u) - X u

theorem mv_polynomial_var_supported {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem auxiliary_poly_in_subring (u : tree_node_tree_pullback_submodule dep) (A : Subring (computable_with_exp_bound (computable_with_exp_bound K dep) dep))
    (hw : ∀ t ∈ interval_index_set u, C (X t) ∈ A) (he : ∀ t ∈ interval_index_set u, X t ∈ A) : auxiliary_polynomial_variable_filtration_witt_coefficient p K u ∈ A := by
  have h := witt_vector_add_coeff_subring (a := WittVector.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K u.1.1))
    (b := teichm_ller_lift p dep (computable_with_exp_bound K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, witt_polynomial_coeff, witt_polynomial_coeff, ← frobenius_on_variable_variable_filtration_witt_coefficient] at h
  · rw [WittVector.map_coeff, artin_schreier_polynomial_coeff (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [artin_schreier_polynomial_coeff (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem auxiliary_poly_coeff_vanishes {u v : tree_node_tree_pullback_submodule dep} (boolean_component_weight : v ∉ interval_index_set u) :
    (auxiliary_polynomial_variable_filtration_witt_coefficient p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : auxiliary_polynomial_variable_filtration_witt_coefficient p K u ∈ supported (computable_with_exp_bound K dep) (interval_index_set u) :=
    auxiliary_poly_in_subring u (supported (computable_with_exp_bound K dep) (interval_index_set u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mv_polynomial_var_supported ht
  by_contra h0
  exact boolean_component_weight (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem auxiliary_poly_coeff_supported (u : tree_node_tree_pullback_submodule dep) (I : grid_index_type dep) : (auxiliary_polynomial_variable_filtration_witt_coefficient p K u).coeff I ∈ supported K (interval_index_set u) := by
  obtain ⟨G, hG⟩ := auxiliary_poly_in_subring (p := p) u
    (MvPolynomial.map (σ := tree_node_tree_pullback_submodule dep) (supported K (interval_index_set u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, mv_polynomial_var_supported ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem p_composed_coeff_decomposition [DecidableEq ι] (u v : tree_node_tree_pullback_submodule dep) :
    (frobenius_composition p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (auxiliary_polynomial_variable_filtration_witt_coefficient p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : grid_index_type dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [auxiliary_polynomial_variable_filtration_witt_coefficient, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

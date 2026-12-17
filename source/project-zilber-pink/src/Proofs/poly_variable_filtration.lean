module
public import Proofs.witt_polynomial_variable

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def congr_ae_exp (u : tree_node_tree_pullback_submodule dep) : Set (tree_node_tree_pullback_submodule dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def relation_transfer_via_frobenius_lift (u : tree_node_tree_pullback_submodule dep) : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep := distance_bound_for_approximants_probabilistic_independence_bounds p dep K (X u) - C (X u) - X u

theorem var_mem_supported {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem p_poly_mem_subring (u : tree_node_tree_pullback_submodule dep) (A : Subring (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep))
    (hw : ∀ t ∈ congr_ae_exp u, C (X t) ∈ A) (he : ∀ t ∈ congr_ae_exp u, X t ∈ A) : relation_transfer_via_frobenius_lift p K u ∈ A := by
  have key := coeff_add_carry_in_subring A u.1.2 (b := teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) u.1.1)
    (a := WittVector.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (teichm_ller_lift p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, coeff_of_witt_poly_eq_X (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [coeff_of_witt_poly_eq_X (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [relation_transfer_via_frobenius_lift, witt_frobenius_coeff_decomp, WittVector.map_coeff, witt_vector_X_coeff] using key

theorem p_poly_coeff_vanishes {u v : tree_node_tree_pullback_submodule dep} (boolean_component_weight : v ∉ congr_ae_exp u) :
    (relation_transfer_via_frobenius_lift p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := p_poly_mem_subring (p := p) u (supported (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (congr_ae_exp u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => var_mem_supported ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact boolean_component_weight (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem p_poly_coeff_supported (u : tree_node_tree_pullback_submodule dep) (I : spanning_communicator_condition dep) :
    (relation_transfer_via_frobenius_lift p K u).coeff I ∈ supported K (congr_ae_exp u) := by
  obtain ⟨Q, hQ⟩ : relation_transfer_via_frobenius_lift p K u ∈ (MvPolynomial.map (σ := tree_node_tree_pullback_submodule dep)
      (supported K (congr_ae_exp u)).val.toRingHom).range :=
    p_poly_mem_subring u _ (fun t ht => ⟨C ⟨X t, var_mem_supported ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem coeff_single_polynomial_decomposition [DecidableEq ι] (u v : tree_node_tree_pullback_submodule dep) :
    (distance_bound_for_approximants_probabilistic_independence_bounds p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (relation_transfer_via_frobenius_lift p K u).coeff (Finsupp.single v 1) := by
  rw [relation_transfer_via_frobenius_lift, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

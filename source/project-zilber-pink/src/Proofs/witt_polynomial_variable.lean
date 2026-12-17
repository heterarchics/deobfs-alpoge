module
public import Proofs.bounded_index_witt_vector

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def mk_variable (l : ι) (i : ℕ) (h : i < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, i), h⟩

theorem pair_eq_of_components_eq {u v : tree_node_tree_pullback_submodule dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v := by
  obtain ⟨⟨a, i⟩, _⟩ := u; obtain ⟨⟨b, j⟩, _⟩ := v
  obtain rfl : a = b := h₁; obtain rfl : i = j := h₂; rfl

theorem coeff_of_witt_poly_eq_X {l : ι} {i : ℕ} (h : i < dep l) :
    (teichm_ller_lift p dep K l).coeff i = X (mk_variable l i h) := by
  unfold teichm_ller_lift; exact dite_eq_left h

theorem witt_vector_X_coeff (v : tree_node_tree_pullback_submodule dep) : (teichm_ller_lift p dep K v.1.1).coeff v.1.2 = X v := by
  unfold teichm_ller_lift; exact dite_eq_left v.2

variable [Fact p.Prime]

theorem witt_frobenius_coeff_decomp (v : tree_node_tree_pullback_submodule dep) :
    distance_bound_for_approximants_probabilistic_independence_bounds p dep K (X v) =
      (WittVector.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (teichm_ller_lift p dep K v.1.1) +
        teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) v.1.1).coeff v.1.2 := by
  simp [distance_bound_for_approximants_probabilistic_independence_bounds, ev, triplet_structure.map]

theorem witt_truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  simp only [TruncatedWittVector.ext_iff, WittVector.coeff_truncate, Fin.forall_iff]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

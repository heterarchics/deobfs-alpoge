module
public import Proofs.bounded_index_witt

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def mk_variable (l : ι) (i : ℕ) (h : i < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, i), h⟩

theorem variable_injective {u v : tree_node_tree_pullback_submodule dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem artin_schreier_polynomial_coeff {l : ι} {i : ℕ} (h : i < dep l) : (teichm_ller_lift p dep K l).coeff i = X (mk_variable l i h) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, h, dite_true]
  rfl

theorem witt_polynomial_coeff (v : tree_node_tree_pullback_submodule dep) : (teichm_ller_lift p dep K v.1.1).coeff v.1.2 = X v :=
  artin_schreier_polynomial_coeff v.2

variable [Fact p.Prime]

theorem frobenius_on_variable_variable_filtration_witt_coefficient (v : tree_node_tree_pullback_submodule dep) :
    frobenius_composition p dep K (X v) =
      (WittVector.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K v.1.1) +
        teichm_ller_lift p dep (computable_with_exp_bound K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

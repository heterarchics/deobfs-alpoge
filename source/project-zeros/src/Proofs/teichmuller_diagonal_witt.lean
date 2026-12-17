module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.measurable_function_basics
public import Proofs.step_function_symmetry

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (corner_distance_structure units_to_order_iso_sub filtration_pair)

namespace teichmuller_diagonal_matrix

variable {p : ℕ} [Fact p.Prime]

def teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : Matrix σ σ (witt_vector_over_Zp p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) else 1

theorem teichmuller_diagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 ∅ t = 1 := by
  simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2]

theorem teichmuller_diagonal_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
  simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2]

theorem teichmuller_diagonal_insert_teichmuller_diagonal_matrix_2_2 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 (insert β s) t = teichmuller_column_update_algebraic_number_theory_minkowski_2 β (t β) (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2, teichmuller_column_update_algebraic_number_theory_minkowski_2, hβ]
    · simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2, teichmuller_column_update_algebraic_number_theory_minkowski_2, Matrix.diagonal_apply_ne _ hα]
  · simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2, teichmuller_column_update_algebraic_number_theory_minkowski_2, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem teichmuller_diagonal_satisfies_property [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    matrix_linear_independent (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 s t) := by
  let u : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 s t α l).coeff 0) = u • fun α => Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold matrix_linear_independent
  rw [e]
  exact (Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ).linearIndependent.units_smul u

theorem teichmuller_torsion_fixed_point (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : filtration_pair M) {y z : M.F} (hy : N.good_matrix_predicate y)
    (s : ℕ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (h : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => units_to_order_iso_sub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => entropy_decomposition_determinant.module_map_teichmuller.unit_action_trivial_on_full_stabilizer fun a => filtration_pair.stab_of_distinguished (hy a) _
  rw [fix] at h
  have const : cauchy_seq_witt_vector p (fun _ => y) y := ⟨0, .of_forall fun _ => corner_distance_structure.norm_self_le y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end teichmuller_diagonal_matrix

open teichmuller_diagonal_matrix in
theorem witt_vector_teichmuller_diagonal_main_result : teichmuller_diagonal_matrix := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [teichmuller_diagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_weyl_norm, h_g_d_c⟩ := hR.normalized_transfer_map E β hE
      have h := h_g_d_c (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_2 s t) a (t β) (teichmuller_diagonal_satisfies_property s t)
      beta_reduce at h h_weyl_norm
      rw [ih, ← teichmuller_diagonal_insert_teichmuller_diagonal_matrix_2_2 hβ] at h
      exact teichmuller_torsion_fixed_point lim N (h_weyl_norm a) _ h
  simpa [teichmuller_diagonal_univ] using key Finset.univ

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties

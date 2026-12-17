module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def witt_vector_coeff_extraction_number_field_approximation_and_witt_vectors (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : witt_mv_polynomial K (m + 1) ι :=
  (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def witt_eval_coeff (x : tree_truncation_data p ι Ω) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def witt_aeval_substitution (T : Finset ι) (x : tree_truncation_data p ι Ω) :
    witt_mv_polynomial K (m + 1) ι →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (witt_eval_coeff (m := m) x v) else X v
end Defs

def derivative_power_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : tree_truncation_data p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (witt_vector_coeff_extraction_number_field_approximation_and_witt_vectors (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def ideal_membership_transfer_number_field_approximation_and_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : tree_truncation_data p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (witt_mv_polynomial K (m + 1) ι)) (f : witt_mv_polynomial K (m + 1) ι) (s : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω),
    eval (witt_eval_coeff x) s ≠ 0 →
    s * witt_aeval_substitution T x f ∈ Ideal.span (witt_aeval_substitution T x '' G) →
    ∃ s' : witt_mv_polynomial K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def main_implication_chain_number_field_approximation_and_witt_vectors_3 : Prop := derivative_power_identity → ideal_membership_transfer_number_field_approximation_and_witt_vectors → implication_to_number_field_approximation_and_witt_vectors_3

end bounded_height_framework.V.four_distinct_indices

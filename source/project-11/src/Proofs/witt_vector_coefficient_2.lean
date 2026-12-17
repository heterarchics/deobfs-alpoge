import Proofs.witt_vector_jacobian_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def witt_coefficient_extraction_witt_vector_approximation_2 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    number_field_height_closure.witt_polynomial_ring K (m + 1) ι :=
  (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def witt_eval_coeff (x : witt_vector_family p ι Ω) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def witt_aeval_on_finset (T : Finset ι) (x : witt_vector_family p ι Ω) :
    number_field_height_closure.witt_polynomial_ring K (m + 1) ι →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (witt_eval_coeff (m := m) x v) else X v
end Defs

def derivative_power_identity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : witt_vector_family p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (witt_coefficient_extraction_witt_vector_approximation_2 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def mvdurfee_main_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : witt_vector_family p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (number_field_height_closure.witt_polynomial_ring K (m + 1) ι)) (f : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) (s :
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) Ω),
    eval (witt_eval_coeff x) s ≠ 0 →
    s * witt_aeval_on_finset T x f ∈ Ideal.span (witt_aeval_on_finset T x '' G) →
    ∃ s' : number_field_height_closure.witt_polynomial_ring K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def main_implication_chain_number_field_approximation_and_witt_vectors_3 : Prop := derivative_power_identity → mvdurfee_main_prop → implication_to_number_field_approximation_and_witt_vectors_3

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition

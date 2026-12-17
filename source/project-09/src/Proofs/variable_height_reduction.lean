module
public import Proofs.height_reduction_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def core_no_escape_lemma : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, main_estimates_and_descent g H → main_estimates_and_descent g h) ∧ aeval c h = 0

def core_t_reduction_property (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : galois_descent_data_galois_descent_heights σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.bounded_complexity_framework g → S.extended_graph_type c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, main_estimates_and_descent g H → aeval (S.combined_evaluation_algebraic_independence_bounding c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G g) ∧ S'.extended_graph_type c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def core_u_reduction_property (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : galois_descent_data_galois_descent_heights σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.bounded_complexity_framework g → S.extended_graph_type c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → main_estimates_and_descent g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G g) ∧ S'.extended_graph_type c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def core_height_reduction_property (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : galois_descent_data_galois_descent_heights σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.bounded_complexity_framework g → S.extended_graph_type c t →
  ∀ r : ℝ, (height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => t i) → ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G g) ∧ S'.extended_graph_type c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def core_t_reduction_holds : Prop := dual_extension_main_theorem.main_sieve_estimate → ∀ G G', Lift G G' → core_t_reduction_property G'
def core_u_reduction_holds : Prop := dual_extension_main_theorem.main_sieve_estimate → ∀ G G', Lift G G' → core_u_reduction_property G'
def core_height_reduction_holds : Prop := dual_extension_main_theorem.main_sieve_estimate → ∀ G G', Lift G G' → core_height_reduction_property G'

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core

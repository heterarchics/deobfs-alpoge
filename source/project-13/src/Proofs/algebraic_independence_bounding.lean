import Proofs.poly_elim_height_bounds
import Proofs.specialization_height_data
import Proofs.bounded_alg_independence
import Proofs.aux_data_witt_evaluation
import Proofs.monotone_bounded_height

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

def bounded_model_condition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : auxiliary_structure_system_frame γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ main_estimates_and_descent g 𝓜.dl ∧ bounded_univariate_poly_of_mv g 𝓜.W ∧
    (∀ f, bounded_univariate_poly_of_mv g (𝓜.el f)) ∧ ∀ β, main_estimates_and_descent g (𝓜.P β)

structure galois_descent_data_galois_descent_heights (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] galois_descent_data_galois_descent_heights.fintype

def galois_descent_data_galois_descent_heights.size_parameter_class {σ : Type} (S : galois_descent_data_galois_descent_heights σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, main_estimates_and_descent g (S.H j)) ∧ ∀ i, main_estimates_and_descent g (S.R i)

def galois_descent_data_galois_descent_heights.combined_evaluation_algebraic_independence_bounding {σ F : Type} (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def height_growth_bound_algebraic_independence_bounding (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  bounded_rational_expression g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end bounded_height_framework.V.algebraic_independence_bounding

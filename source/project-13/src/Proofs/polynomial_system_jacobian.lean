import Proofs.hilbert_17_height_bound
import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

structure system_data (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] system_data.fintype

namespace system_data
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r)

def size_parameter_class (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, main_estimates_and_descent g (𝓛.R i)) ∧ ∀ i, main_estimates_and_descent g (𝓛.ρ i)

def conductor_sum : ℝ := 1 + ∑ k, ht (𝓛.c k)

end system_data

variable (a : ℕ) (G : ℕ → ℕ)

end bounded_height_framework.V.four_distinct_indices

end

end

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

structure structure_submodule_embedding_data (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace structure_submodule_embedding_data
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def ratio_mod_p (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * poly_eval_via_split_hom c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - poly_eval_via_split_hom c t ϑ (Polynomial.derivative f) * d 𝒮.W / poly_eval_via_split_hom c t ϑ
      (Polynomial.derivative 𝒮.W)

def partial_derivative_log_ratio (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.ratio_mod_p c t ϑ z (𝒮.A l) / poly_eval_via_split_hom c t ϑ (𝒮.A l) - 𝒮.ratio_mod_p c t ϑ z 𝒮.B / poly_eval_via_split_hom c t ϑ 𝒮.B

def next_lead_determinant (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end structure_submodule_embedding_data

variable (a : ℕ) (G : ℕ → ℕ)

end bounded_height_framework.V.four_distinct_indices

end

end

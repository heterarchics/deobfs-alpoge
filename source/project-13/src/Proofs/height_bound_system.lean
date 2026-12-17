import Proofs.poly_elim_height_bounds
import Proofs.diophantine_approximation_data

section

noncomputable section
namespace bounded_height_framework.V.height_bound_system
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_fintype_inst : Fintype σ]
  [decidable_eq_sigma : DecidableEq σ]
  [h_fintype_nu : Fintype ν]
  [decidable_eq_2 : DecidableEq ν]
  [h_fintype_4 : Fintype B]
  [decidable_eq_b : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_fintype_inst System.decidable_eq_sigma System.h_fintype_nu System.decidable_eq_2 System.h_fintype_4
    System.decidable_eq_b

namespace System
variable (S : System)

abbrev independent_pair_structure (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure auxiliary_structure_system_frame (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  lead_minor_factorization : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  x_inl_formula : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.independent_pair_structure lead
  dual : ∀ j s, P.shift_deriv j (X (.inl s)) = if (free j).1 = s then 1 else 0

def auxiliary_structure_system_frame.gen {S : System} {lead : S.B → S.σ} (M : S.auxiliary_structure_system_frame lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end bounded_height_framework.V.height_bound_system

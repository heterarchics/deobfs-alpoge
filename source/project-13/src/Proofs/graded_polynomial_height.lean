import Mathlib
import Proofs.abc_height_conjecture

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial

abbrev analytic_growth_bounds (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]
def height_of_mv_polynomial {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)
end measure_minkowski_constructions

end bounded_height_framework.D

end

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def valuation_division (a : ℕ) (n : ℤ) (u : (analytic_growth_bounds K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace valuation_division
variable {a : ℕ}

private theorem subtype_mem_iff_exists_witness (m : ℤ) (p : analytic_growth_bounds K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem zero_2 (n : ℤ) : valuation_division a n (0 : (analytic_growth_bounds K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a m v) :
    valuation_division a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← subtype_mem_iff_exists_witness]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [subtype_mem_iff_exists_witness, he]
  exact (hu x.1).mul (boolean_component_weight x.2)

end valuation_division

end Weight

end bounded_height_framework.D

end

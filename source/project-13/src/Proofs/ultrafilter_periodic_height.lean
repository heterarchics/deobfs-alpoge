import Proofs.periodic_points_height_lift
import Proofs.adelic_transcendence_setup
import Proofs.aux_data_witt_evaluation

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound
open Module MvPolynomial Filter Height Real
open bounded_height_framework.V (valuation_data_diophantine_approximation_framework_2)
open bounded_height_framework.V.adelic_transcendence_setup (adelic_completion_structure weighted_norm_adelic_transcendence_setup adelic_ring_exists)

abbrev theory_with_continuous_lub : Type := Option Nat.Primes

structure ultrafilter_data : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : adelic_completion_structure U J fun _ => ℚ

def ultrafilter_data.eventually_in_set_periodic_points_height_bound (𝒮 : ultrafilter_data) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def ultrafilter_data.sup_log_weighted_sum (𝒮 : ultrafilter_data) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : theory_with_continuous_lub) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (g a)))

structure System extends ultrafilter_data where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  upper_range_set_is_closed : ∀ j x, toultrafilter_data.eventually_in_set_periodic_points_height_bound (P (j + 1)) x → toultrafilter_data.eventually_in_set_periodic_points_height_bound (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toultrafilter_data.eventually_in_set_periodic_points_height_bound (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  y_bound_implies_integral : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  unit_ratio_nonvanishing : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end bounded_height_framework.periodic_points_height_bound

end

end

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound
open Module Real NumberField Matrix diophantine_approximation_height_bounds
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure subadditive_monotone_functional (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  det_ne_zero_2 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace subadditive_monotone_functional
variable (g : subadditive_monotone_functional K n)
end subadditive_monotone_functional

end bounded_height_framework.periodic_points_height_bound

end

end

module
public import Proofs.diophantine_approx_bound_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds

theorem element_in_valuation_subring_resultant_valuation_derivations (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) {a : P.K}
    (ha : a ∈ P.local_deriv_bound b) : a ∈ O := by
  rw [Pair.local_deriv_bound] at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hx i
  | algebraMap r => simpa using hQ r
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

theorem grid_element_is_image (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) :
    ∃ q : PrimeSpectrum (P.local_deriv_bound b), ∀ s : P.local_deriv_bound b, s ∉ q.asIdeal →
      O.valuation (s : P.K) = 1 := by
  let f : P.local_deriv_bound b →+* O :=
    { toFun := fun s => ⟨s, element_in_valuation_subring_resultant_valuation_derivations P O b hQ hx s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance⟩, fun s hs => ?_⟩
  have hu : IsUnit (f s) := IsLocalRing.notMem_maximalIdeal.mp hs
  exact (O.valuation_eq_one_iff (f s)).mp hu

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

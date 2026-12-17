import Proofs.hahn_series_algebra
import Proofs.discriminant_fiber_algebra_3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

private theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.linear_independence_of_evaluations (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : adjoin_element_of_sequence φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ adjoin_element_of_sequence φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : adjoin_element_of_sequence φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, eval_aeval_sum_identity x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.weighted_finsupp_set_finite (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (T : ℂ) : (adjoin_element_of_sequence φ T).Finite :=
  (hb.linear_independence_of_evaluations T).finite

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.fiber_cardinality_bound_discriminant_fiber_algebra (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (T : ℂ) : (adjoin_element_of_sequence φ T).ncard ≤ k := by
  have := (hb.weighted_finsupp_set_finite T).fintype
  have h := (hb.linear_independence_of_evaluations T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra

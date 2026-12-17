import Proofs.schanuel_transfer_props
import Proofs.poly_eval_vanishing

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_coefficient_bounds_2 (subst_coeff_eq_aeval_coeff_height_degree_bounds_2 split_coeff_preserves)

namespace height_bound_property_def

theorem eval_subst_aeval_commute {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_at_derivation (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_at_derivation, subst] at hp ⊢ <;> rw [hp]

theorem height_bound_substituted_coeff {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : height_bound_from_witness G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : main_estimates_and_descent N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [subst_coeff_eq_aeval_coeff_height_degree_bounds_2]
  refine hQ N F γ c _ ⟨_, 1, split_coeff_preserves hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end height_bound_property_def

open height_bound_property_def in
theorem height_bound_property_holds_schanuel_height_main (G : ℕ → ℕ) (hQ : height_bound_from_witness G) : height_bound_property_def G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (bounded_height_framework.V.four_distinct_indices.polynomial_eval_vanishing_transfer.subst_total_degree_bound c q).trans hq.1, height_bound_substituted_coeff hQ c hq, ?_⟩
  · rw [eval_subst_aeval_commute, h, map_zero]
  · have := eval_subst_aeval_commute (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main

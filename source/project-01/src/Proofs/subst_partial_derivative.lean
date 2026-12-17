import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace subst_eval_pderiv_lemmas

theorem eval_subst_eq_height_degree_bounds_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = ring_hom_from_pq c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, ring_hom_from_pq]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [ring_hom_from_pq]

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end subst_eval_pderiv_lemmas

open subst_eval_pderiv_lemmas in
theorem vanishing_condition_holds : subst_eval_pderiv_lemmas := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_37, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [kernel_eval_hom, Option.elim]
    rw [eval_subst_eq_height_degree_bounds_2]
    exact h_extra_37.zero i
  · simp only [kernel_eval_hom, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [scaled_matrix_by_vector]
      field_simp [h_extra_37.ne_zero l]
    simp_rw [hcol, pderiv_subst_commute_jacobian_degree_bounds, eval_subst_eq_height_degree_bounds_2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_extra_37.tangent b i
    calc ∑ l, ring_hom_from_pq c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, ring_hom_from_pq c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end bounded_height_framework_2.witt_vector_valuation_filtration

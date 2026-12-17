import Proofs.valuation_transcendence_2
import Proofs.multivariate_poly_substitution
set_option autoImplicit false

namespace transcendence_main_conjectures.congruence_degree_decomposition
open MvPolynomial substitution_bezout_degree

theorem linear_map_preserves_reduction : transcendence_main_conjectures.effective_linear_relations := by
  intro k _ _ _ ι τ _ δ P
  constructor
  · rintro ⟨h, rfl⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (h 0 fun α => by simp [z])
    have dg : ∀ α, (P.coeff α).totalDegree ≤ P.support.sup fun α => (P.coeff α).totalDegree := fun α => by
      by_cases m : α ∈ P.support
      · exact Finset.le_sup (f := fun α => (P.coeff α).totalDegree) m
      · simp [notMem_support_iff.1 m]
    obtain ⟨α, m, e⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 P0) fun α => (P.coeff α).totalDegree
    obtain ⟨p, q, n, o⟩ := line_chart (T := (fun α => P.coeff α) '' P.support) ⟨α, m, rfl⟩ (mem_support_iff.1 m) fun g u => h g fun β => by
      by_cases b : β ∈ P.support
      · exact u _ ⟨β, b, rfl⟩
      · simp [notMem_support_iff.1 b]
    rw [Set.image_image] at o
    rw [← e] at n
    obtain ⟨A, a, b⟩ := ideal_contains_constant_nonzero P.support _ (fun β => (top p q (dg β)).1) m n o
    exact ⟨dg, p, q, A, ⟨α, n⟩, a, b⟩
  · rintro ⟨dg, p, q, A, ⟨α, n⟩, -, b⟩
    refine ⟨fun g u => ?_, le_antisymm (Finset.sup_le fun β _ => dg β) (le_trans ?_ (Finset.le_sup (f := fun α => (P.coeff α).totalDegree)
      (mem_support_iff.2 fun z : P.coeff α = 0 => n (by simp [z]))))⟩
    · obtain ⟨h, e⟩ := u α
      refine mem_and_inv_mem_implies_reduction_nonzero p q (h := h) (δ := δ) (e ▸ dg α) (e ▸ n) ?_
      rw [← b]
      exact Finset.dvd_sum fun β _ => (map_dvd _ (u β)).mul_left _
    · exact (Polynomial.le_natDegree_of_ne_zero n).trans (top p q le_rfl).1

end transcendence_main_conjectures.congruence_degree_decomposition

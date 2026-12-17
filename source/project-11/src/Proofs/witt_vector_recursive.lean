import Auxiliary.witt_teichmuller_twist

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.recursive_degree_bounds

namespace witt_vector_frobenius

open MvPolynomial valuation_weight_filtration

section h_section_7

def recursive_step_def {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursive_step_def step k else 0) j
termination_by j

theorem recursive_step_unfold_witt_vector_frobenius_3 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (reduce_polynomial_identity_to_S : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursive_step_def step j = step (recursive_step_def step) j := by
  rw [recursive_step_def]
  exact reduce_polynomial_identity_to_S _ _ _ fun k hk => by simp [hk]

end h_section_7

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pderiv_total_degree_le_coeff_nat_abs_norm {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem truncate_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (matroid_isomorphism.alg_ev_map j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end witt_vector_frobenius

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.recursive_degree_bounds

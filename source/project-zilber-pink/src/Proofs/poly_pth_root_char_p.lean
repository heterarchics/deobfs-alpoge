import Proofs.graded_support_derivations
import Proofs.poly_support_derivations

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem mv_poly_pth_root_exists {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K, G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem irreducible_polynomial_nonvanishing_derivative : nonvanishing_derivative_of_irreducible := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < const_fin_fun r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : tree_node_tree_pullback_submodule (const_fin_fun r n)) 1) F = 0 := h _ rfl
    rw [← weighted_degree_support.d_operator_frobenius_shift l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    weighted_degree_support.pderiv_zero_implies_p_divides_exponent (pderiv_vanishes_when_derivative_vanishes (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := mv_poly_pth_root_exists F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end bounded_height_framework.weighted_degree_support

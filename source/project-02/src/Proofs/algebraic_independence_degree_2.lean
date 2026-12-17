module
public import Proofs.iterated_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.hypothesis_bundle_discriminant_height_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift

section Size

theorem evaluation_divisibility_monotone {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have e : ∀ (S : MvPolynomial σ ℤ), S.support ⊆ P.support ∪ Q.support →
      ∑ a ∈ S.support, (S.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (S.coeff a).natAbs := fun S hS =>
    Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e P Finset.subset_union_left, e Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem norm_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [support_monomial, hc, coeff_monomial]

def aux_mvarpoly_sum (m : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ n ∈ Finset.range m, monomial (Finsupp.single none n + Finsupp.single (some n) 1) (n : ℤ)

theorem aux_mvarpoly_degree_and_coeff_bound (m : ℕ) : (aux_mvarpoly_sum m).totalDegree ≤ m ∧
    ∑ a ∈ (aux_mvarpoly_sum m).support, ((aux_mvarpoly_sum m).coeff a).natAbs ≤ m * m := by
  induction m with
  | zero => simp [aux_mvarpoly_sum]
  | succ m ih =>
    have e : aux_mvarpoly_sum (m + 1) = aux_mvarpoly_sum m +
        monomial (Finsupp.single none m + Finsupp.single (some m) 1) (m : ℤ) := Finset.sum_range_succ _ _
    rw [e]
    refine ⟨(totalDegree_add _ _).trans (max_le (ih.1.trans (Nat.le_succ m))
      ((totalDegree_monomial_le _ _).trans ?_)), (mvpoly_coeff_sum_triangle _ _).trans ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    · rw [norm_monomial, Int.natAbs_natCast]
      nlinarith [ih.2]

theorem aeval_aux_equals_x_times_derivative {K : Type} [Field K] (p : Polynomial K) (x : K) :
    aeval (fun o : Option ℕ => o.elim x p.coeff) (aux_mvarpoly_sum (p.natDegree + 1)) = x * p.derivative.eval x := by
  rw [aux_mvarpoly_sum, map_sum, Polynomial.derivative_eval, Polynomial.sum_over_range _ (fun n => by simp),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  rcases n with _ | n
  · simp
  · simp only [Option.elim, map_natCast, pow_one, Nat.add_sub_cancel]
    push_cast
    ring

end Size

end bounded_height_framework.derivation_valuation_main.hypothesis_bundle_discriminant_height_main

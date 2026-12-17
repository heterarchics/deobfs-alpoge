module
public import Proofs.algebraic_independence_bounding

public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private def sum_natAbs_coeffs {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_nat_abs_coefficients_superset {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_natAbs_coeffs P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun _ _ ha ↦ by simp [notMem_support_iff.mp ha]

private theorem sum_nat_abs_coefficients_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_natAbs_coeffs (P + Q) ≤ sum_natAbs_coeffs P + sum_natAbs_coeffs Q := by
  classical
  rw [sum_nat_abs_coefficients_superset support_add, sum_nat_abs_coefficients_superset Finset.subset_union_left,
    sum_nat_abs_coefficients_superset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_nat_abs_coefficients_finset_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_natAbs_coeffs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_natAbs_coeffs (f i) :=
  Finset.le_sum_of_subadditive sum_natAbs_coeffs (by simp [sum_natAbs_coeffs]) sum_nat_abs_coefficients_add_le s f

private theorem norm_monomial {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    sum_natAbs_coeffs (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [sum_natAbs_coeffs, support_monomial, hc]

private theorem norm_neg_bounded_complexity_framework_3 {σ : Type} (P : MvPolynomial σ ℤ) : sum_natAbs_coeffs (-P) = sum_natAbs_coeffs P := by
  simp [sum_natAbs_coeffs]

private theorem norm_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (j : σ) :
    sum_natAbs_coeffs (P * X j) = sum_natAbs_coeffs P := by
  simp [sum_natAbs_coeffs, Finset.sum_map]

private theorem height_rename_injective_iterated_pderiv_height {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : sum_natAbs_coeffs (rename f P) = sum_natAbs_coeffs P := by
  classical
  rw [sum_natAbs_coeffs, support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simp [sum_natAbs_coeffs, coeff_rename_mapDomain f hf]

private theorem norm_pderiv_bound {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree ∧
      sum_natAbs_coeffs (pderiv i P) ≤ P.totalDegree * sum_natAbs_coeffs P := by
  have hP : pderiv i P = ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pderiv_monomial
  rw [hP]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_),
    (sum_nat_abs_coefficients_finset_sum_le _ _).trans ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree ha))
  · rw [sum_natAbs_coeffs, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem derivation_aeval_chain_rule_approximation_maps {σ K : Type} [Fintype σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (v : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have sieve_exists : ∑ j, aeval v p * aeval v ((Pi.single j 1 : σ → MvPolynomial σ ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    rw [sieve_exists, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem lt_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem lift_preserves_prop_k_holds : lift_preserves_prop_k_bounded_complexity_framework := by
  intro G G' hL hA hR hS E g D x hy hx
  obtain ⟨hτ, -, h_d_eq_eval⟩ := hy
  obtain ⟨P, hPb, hP0, hPx⟩ := hS E g x hx
  have h_sum_coeff_bound : sum_natAbs_coeffs P ≤ 2 ^ G g := hPb.2
  set N := G g
  set v : Option E.τ → E.K := fun o ↦ o.elim x E.y
  have hchain := derivation_aeval_chain_rule_approximation_maps D v P
  rw [hP0, D.map_zero, Fintype.sum_option] at hchain
  have v_none_eq_x : v none = x := rfl
  have hvs : ∀ i, v (some i) = E.y i := fun _ ↦ rfl
  simp only [v_none_eq_x, hvs] at hchain
  have h_g_le_n : g ≤ N := (lt_iterate_self hL.1 g).le
  have hN2 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have h_scaled_bound_6 : 1 ≤ N := by
    have := lt_iterate_self hL.1 g
    omega
  set b : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P) with hb
  set a : MvPolynomial (Option E.τ ⊕ E.τ) ℤ :=
    -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i) with ha
  set w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i ↦ D (E.y i) with hw
  have hcoeff : ∀ o, sum_natAbs_coeffs (pderiv o P) ≤ 2 ^ N * 2 ^ N := fun o ↦
    (norm_pderiv_bound P o).2.trans (Nat.mul_le_mul (hPb.1.trans hN2) h_sum_coeff_bound)
  have h_bounded_height_3n : main_estimates_and_descent (3 * N) b := by
    refine ⟨(totalDegree_rename_le _ _).trans ((norm_pderiv_bound P none).1.trans
      (hPb.1.trans (by omega))), ?_⟩
    change sum_natAbs_coeffs b ≤ _
    rw [hb, height_rename_injective_iterated_pderiv_height Sum.inl_injective]
    refine (hcoeff none).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have term_blnjjp : main_estimates_and_descent (3 * N) a := by
    refine ⟨?_, ?_⟩
    · rw [ha, totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : Option E.τ → Option E.τ ⊕ E.τ)
        (pderiv (some i) P)).trans
        ((norm_pderiv_bound P (some i)).1.trans hPb.1)
      omega
    · change sum_natAbs_coeffs a ≤ _
      rw [ha, norm_neg_bounded_complexity_framework_3]
      refine (sum_nat_abs_coefficients_finset_sum_le _ _).trans ?_
      simp only [norm_mul_X, height_rename_injective_iterated_pderiv_height Sum.inl_injective]
      refine (Finset.sum_le_sum fun i _ ↦ hcoeff (some i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, show 3 * N = N + N + N by ring,
        pow_add, pow_add]
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ ((hτ.trans h_g_le_n).trans hN2)
  have hwB : ∀ l, bounded_dependence_with_constant (3 * N) E.y (w l)
    | .inl none => monotone_in_degree_parameter_height_bound_implication_chain (by omega) hx
    | .inl (some i) => monotone_in_degree_parameter_height_bound_implication_chain (by omega) ((hA E g x x hx hx).2.2.2.2.1 i)
    | .inr i => monotone_in_degree_parameter_height_bound_implication_chain (by omega) (h_d_eq_eval i)
  have hq : bounded_rational_expression (3 * N) w (D x) := by
    refine ⟨a, b, term_blnjjp, h_bounded_height_3n, ?_, ?_⟩
    · simpa [hb, hw, aeval_rename, Sum.elim_comp_inl] using hPx
    · simp only [ha, hb, hw, map_neg, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl,
        Sum.elim_inr]
      linear_combination -hchain
  refine monotone_in_degree_parameter_height_bound_implication_chain ?_ ((hR E (3 * N) _).1 w (D x) hwB hq)
  have fiber_product_construction : id ≤ G := fun b' ↦ (lt_iterate_self hL.1 b').le
  have three_n_le_gn : 3 * N ≤ G N := by
    have h1 := Nat.pow_le_pow_right (n := N + 2) (by omega) (show 2 ≤ N + 2 by omega)
    have h2 := hL.1.2 N
    nlinarith
  calc G (3 * N) ≤ G^[3] g := hL.1.1 three_n_le_gn
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) g
    _ ≤ G' g := hL.2 g

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class

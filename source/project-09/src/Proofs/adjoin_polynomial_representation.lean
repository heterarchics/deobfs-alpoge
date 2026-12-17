import Proofs.transcendence_basis_adjoin

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

open MvPolynomial V.extended_scheme_height_properties

theorem span_element_as_rational_combination_of_evaluations {ι κ K : Type} [Fintype ι] [Field K] [CharZero K] (y : κ → K) (v : ι → K) {z : K}
    (hz : z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range y)) (Set.range v)) :
    ∃ (e : ℕ) (P : ι → MvPolynomial κ ℤ), ((e : K) + 1) * z = ∑ i, aeval y (P i) * v i := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz
  choose P d hd hP using fun i => adjoin_element_has_denominator y (c i).2
  refine ⟨(∏ i, d i) - 1, fun i => ((∏ j ∈ Finset.univ.erase i, d j : ℕ) : MvPolynomial κ ℤ) * P i, ?_⟩
  have hpos : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have h1 : (((∏ i, d i) - 1 : ℕ) : K) + 1 = ((∏ i, d i : ℕ) : K) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
  rw [h1, ← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, ← hP i, Subalgebra.smul_def]
  simp only [map_natCast, Nat.cast_mul]
  ring

theorem exists_r_mu_bound {κ K : Type} [Field K] [CharZero K] (x : κ → K) {z : K}
    (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ A B : MvPolynomial κ ℤ, z = aeval x A / aeval x B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨R, d, hd, h1⟩ := adjoin_element_has_denominator x hr
  obtain ⟨S, e, he, h2⟩ := adjoin_element_has_denominator x hs
  refine ⟨(e : MvPolynomial κ ℤ) * R, (d : MvPolynomial κ ℤ) * S, ?_⟩
  simp only [map_mul, map_natCast, ← h1, ← h2]
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have coroot_commutes_with_other_e : (e : K) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [show (e : K) * (d * r) = (e * d) * r by ring, show (d : K) * (e * s) = (e * d) * s by ring,
    mul_div_mul_left _ _ (mul_ne_zero coroot_commutes_with_other_e hd')]

theorem list_range_map_prod_eq_fin_prod {M : Type} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ((List.range m).map g).prod = ∏ k : Fin m, g k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]; simp

theorem derivation_polynomial_identity_adjoin_polynomial_representation {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) (t : ℕ → K) (n l : ℕ)
    (hl : l < n) (ht : ∀ k, n ≤ k → t k = 0) (hδ : ∀ k < n, δ (t k) = if l = k then 1 else 0)
    (E : MvPolynomial ℕ ℤ) (y : K) (h0 : aeval (cons_nat y t) E = 0) :
    aeval (cons_nat y t) (pderiv 0 E) * δ y + aeval (cons_nat y t) (pderiv (l + 1) E) = 0 := by
  have hS : ∀ k ∉ Finset.range (n + 1), δ (cons_nat y t k) = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [cons_succ_returns_tail, ht k (by simp at hk; omega), map_zero]
  have := derivation_of_aeval_pderiv δ (cons_nat y t) _ hS E
  rw [h0, map_zero, Finset.sum_range_succ'] at this
  rw [Finset.sum_eq_single l (fun k hk exists_compatible_beta => by
      rw [cons_succ_returns_tail, hδ k (by simpa using hk)]
      simp [Ne.symm exists_compatible_beta])
    (fun h => absurd (Finset.mem_range.mpr hl) h), cons_succ_returns_tail, hδ l hl, cons_zero_returns_head] at this
  simp only [↓reduceIte, mul_one] at this
  linear_combination -this

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

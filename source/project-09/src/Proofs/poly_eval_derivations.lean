import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

open MvPolynomial V.extended_scheme_height_properties

theorem ring_hom_commutes_with_poly_eval_alt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : signed_nat_list) :
    p.val (φ ∘ x) = φ (p.val x) := by
  induction p with
  | nil => simp [signed_nat_list.val]
  | cons m p ih =>
    simp only [signed_nat_list.val, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, map_mul, map_list_prod, List.map_map]
    split_ifs <;> simp

theorem injective_encoding_into_fintype (h : eval_ring_homomorphism_properties) (f : MvPolynomial ℕ ℤ) :
    ∃ r : signed_nat_list, ∀ (R : Type) [CommRing R] (x : ℕ → R), r.val x = aeval x f := by
  obtain ⟨r, hr, -⟩ := (h [] []).2.2.2.2.2.2 f
  exact ⟨r, fun R _ x => by rw [(h r []).2.2.2.2.2.1 R x, hr]⟩

theorem val_X_pderiv (h : eval_ring_homomorphism_properties) (p : signed_nat_list) (l : ℕ) {R : Type} [CommRing R] (x : ℕ → R) :
    (p.expand_by_count l).val x = aeval x (pderiv l (p.val (X : ℕ → MvPolynomial ℕ ℤ))) := by
  rw [(h _ []).2.2.2.2.2.1 R x, (h p []).2.2.2.1 l]

theorem derivation_of_aeval_pderiv {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra ℤ B] (δ : Derivation R B B) (x : ℕ → B)
    (S : Finset ℕ) (hS : ∀ k ∉ S, δ (x k) = 0) (P : MvPolynomial ℕ ℤ) :
    δ (aeval x P) = ∑ k ∈ S, aeval x (pderiv k P) * δ (x k) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ B a = algebraMap R B a by simp, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    by_cases hi : i ∈ S
    · simp [hi, Finset.mul_sum, mul_comm, mul_left_comm]
    · simp [hi, hS i hi, Finset.mul_sum, mul_comm, mul_left_comm]

theorem adjoin_element_has_denominator {K ι : Type} [Field K] [CharZero K] (x : ι → K) {y : K}
    (hy : y ∈ Algebra.adjoin ℚ (Set.range x)) :
    ∃ (P : MvPolynomial ι ℤ) (d : ℕ), 0 < d ∧ (d : K) * y = aeval x P := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨X i, 1, one_pos, by simp⟩
  | algebraMap q =>
    refine ⟨C q.num, q.den, q.den_pos, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    have : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp
  | add y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨C (e : ℤ) * P + C (d : ℤ) * Q, d * e, Nat.mul_pos hd he, ?_⟩
    simp [← h1, ← h2, map_natCast]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨P * Q, d * e, Nat.mul_pos hd he, ?_⟩
    rw [map_mul, ← h1, ← h2]
    push_cast
    ring

@[simp] theorem cons_zero_returns_head {R : Type} (a : R) (x : ℕ → R) : cons_nat a x 0 = a := rfl

@[simp] theorem cons_succ_returns_tail {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : cons_nat a x (i + 1) = x i := rfl

theorem list_lookup_in_range {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    indicator_fin2 T x l = x T[l] := by
  simp [indicator_fin2, List.getD_eq_getElem?_getD, h]

theorem list_lookup_out_of_range {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    indicator_fin2 T x l = 0 := by
  simp [indicator_fin2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]

theorem range_eq_ite {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) {i : ℕ} (h : i < N) : indicator_fin2 (List.range N) x i = x i := by
  rw [list_lookup_in_range _ _ (by simpa using h), List.getElem_range]

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

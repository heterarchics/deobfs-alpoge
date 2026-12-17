import Auxiliary.weight_bounded_filtration

noncomputable section

namespace multivariate_polynomial_homogeneous

open valuation_weight_filtration

theorem valuation_power_mul_multivariate_polynomial_homogeneous {S : Type} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem valuation_product_sum {S ι : Type} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weighted_degree_subgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem weighted_degree_mem_iff {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weighted_degree_subgroup w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem constant_in_weight_zero_multivariate_polynomial_homogeneous (a : R) : C a ∈ weighted_degree_subgroup (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_in_weight_bound (v : σ) : (X v : MvPolynomial σ R) ∈ weighted_degree_subgroup w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def valuation_from_weight : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F := weighted_degree_subgroup w
  one := C_1 (R := R) ▸ constant_in_weight_zero_multivariate_polynomial_homogeneous w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem valuation_monotone_multivariate_polynomial_homogeneous : Monotone (valuation_from_weight (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem nat_weight_membership_equiv {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weighted_degree_subgroup w (N : ℤ) ↔ mv_polynomial_weight_bounded w N P := by
  simp only [weighted_degree_mem_iff, mv_polynomial_weight_bounded, Nat.cast_le]

theorem product_in_weight_bound {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_degree_subgroup w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weighted_degree_subgroup w' (Finsupp.weight w b) := by
  have h : _ ∈ weighted_degree_subgroup w' _ := valuation_product_sum (valuation_from_weight w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using valuation_power_mul_multivariate_polynomial_homogeneous (valuation_from_weight w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aeval_preserves_weight_bound_multivariate_polynomial_homogeneous {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_degree_subgroup w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weighted_degree_subgroup w x) :
    aeval φ Q ∈ weighted_degree_subgroup w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (valuation_from_weight w').mul (constant_in_weight_zero_multivariate_polynomial_homogeneous w' (Q.coeff b))
    (product_in_weight_bound w w' φ hφ b)
  rw [zero_add] at h
  exact valuation_monotone_multivariate_polynomial_homogeneous w' (hQ b hb) h

end multivariate_polynomial_homogeneous

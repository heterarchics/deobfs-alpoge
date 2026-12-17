import Mathlib

namespace multivariate_polynomial_homogeneous

variable {R σ : Type} [CommRing R]

theorem weighted_homogeneous_nat_to_int_cast (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw (d : σ →₀ ℕ) : Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

theorem weighted_homogeneous_sub_multivariate_polynomial_homogeneous {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ ψ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m)
    (hψ : ψ.IsWeightedHomogeneous w m) : (φ - ψ).IsWeightedHomogeneous w m :=
  hφ.sub hψ

theorem weighted_homogeneous_neg_multivariate_polynomial_homogeneous {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) :
    (-φ).IsWeightedHomogeneous w m :=
  hφ.neg

theorem weighted_homogeneous_finset_sum_multivariate_polynomial_homogeneous {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type}
    (s : Finset ι) (φ : ι → MvPolynomial σ R) {m : M}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m :=
  MvPolynomial.IsWeightedHomogeneous.sum s φ m h

theorem partial_derivative_shifts_weighted_degree {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hw := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  omega

end multivariate_polynomial_homogeneous

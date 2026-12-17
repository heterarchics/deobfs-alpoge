import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open NumberField Height MvPolynomial Module

namespace reduction_proposition

section scale_params
variable {F : Type} [Field F]

def monomial_pair_weighted_homogeneous_scaling (a b : F) (d : Bool → ℕ) : F := a ^ d true * b ^ d false

theorem monomial_pair_nonzero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (d : Bool → ℕ) : monomial_pair_weighted_homogeneous_scaling a b d ≠ 0 := by
  simp [monomial_pair_weighted_homogeneous_scaling, ha, hb]

theorem monomial_pair_finsupp_prod {ι : Type} (a b : F) (ω : ι → Bool → ℕ) (m : ι →₀ ℕ) :
    m.prod (fun l k => monomial_pair_weighted_homogeneous_scaling a b (ω l) ^ k) = monomial_pair_weighted_homogeneous_scaling a b (Finsupp.weight ω m) := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    monomial_pair_weighted_homogeneous_scaling, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  simp only [mul_comm]

end scale_params

section Eval
variable {ι F : Type} [Field F]

theorem aeval_scaled_by_weighted_homogeneous (P : MvPolynomial ι ℤ) (w x : ι → F) (g : F)
    (hg : ∀ m, P.coeff m ≠ 0 → m.prod (fun l k => w l ^ k) = g) :
    aeval (fun l => w l * x l) P = g * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hg m (mem_support_iff.mp hm)]
  simp only [mul_pow, Finsupp.prod_mul]
  ring

theorem aeval_pderiv_scaled_by_weighted_homogeneous (P : MvPolynomial ι ℤ) (w x : ι → F) (g : F)
    (hg : ∀ m, P.coeff m ≠ 0 → m.prod (fun l k => w l ^ k) = g) (j : ι) :
    aeval (fun l => w l * x l) (pderiv j P) * w j = g * aeval x (pderiv j P) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, pderiv_monomial, aeval_monomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases hj : m j = 0
  · simp [hj]
  · rw [← hg m (mem_support_iff.mp hm)]
    have hsplit : m.prod (fun l k => w l ^ k) = (m - Finsupp.single j 1).prod (fun l k => w l ^ k) * w j := by
      conv_lhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    rw [hsplit]
    simp only [mul_pow, Finsupp.prod_mul]
    ring

end Eval

section State
variable {κ τ F : Type} [Field F]

def scaling_factor_weighted_homogeneous_scaling (a b : F) (l : κ ⊕ τ) : F := monomial_pair_weighted_homogeneous_scaling a b (Pi.single l.isLeft 1)

theorem sum_elim_smul_decomposition (a b : F) (c : κ → F) (z : τ → F) :
    Sum.elim (a • c) (b • z) = fun l => scaling_factor_weighted_homogeneous_scaling a b l * Sum.elim c z l := by
  funext l
  cases l <;> simp [scaling_factor_weighted_homogeneous_scaling, monomial_pair_weighted_homogeneous_scaling]

theorem weighted_homogeneous_monomial_eval {P : MvPolynomial (κ ⊕ τ) ℤ} {k : Bool → ℕ}
    (hk : P.IsWeightedHomogeneous (fun l => Pi.single (Sum.isLeft l) 1) k) (a b : F) (m : κ ⊕ τ →₀ ℕ)
    (hm : P.coeff m ≠ 0) : m.prod (fun l e => scaling_factor_weighted_homogeneous_scaling a b l ^ e) = monomial_pair_weighted_homogeneous_scaling a b k := by
  rw [← hk hm]
  exact monomial_pair_finsupp_prod a b _ m

variable [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

def jacobian_nonvanishing_under_scaling {c : κ → F} {z : τ → F} {n : ℕ} (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim (a • c) (b • z)) n where
  D := S.D
  R := S.R
  small := S.small
  base := S.base
  zero l hl := by
    obtain ⟨k, hk⟩ := (S.small l hl).1
    rw [sum_elim_smul_decomposition, aeval_scaled_by_weighted_homogeneous _ _ _ _ (weighted_homogeneous_monomial_eval hk a b), S.zero l hl, mul_zero]
  jacobian := by
    classical
    choose k hk using fun i : S.D => (S.small i.1 i.2).1
    have hw : ∀ l : κ ⊕ τ, scaling_factor_weighted_homogeneous_scaling a b l ≠ 0 := fun l => monomial_pair_nonzero ha hb _
    have hM : (Matrix.of fun i j : S.D => aeval (Sum.elim (a • c) (b • z)) (pderiv j.1 (S.R i.1))) =
        Matrix.diagonal (fun i : S.D => monomial_pair_weighted_homogeneous_scaling a b (k i)) *
          (Matrix.of fun i j : S.D => aeval (Sum.elim c z) (pderiv j.1 (S.R i.1))) *
          Matrix.diagonal (fun j : S.D => (scaling_factor_weighted_homogeneous_scaling a b j.1)⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, sum_elim_smul_decomposition,
        eq_mul_inv_iff_mul_eq₀ (hw j.1)]
      exact aeval_pderiv_scaled_by_weighted_homogeneous _ _ _ _ (weighted_homogeneous_monomial_eval (hk i) a b) j.1
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => monomial_pair_nonzero ha hb _) S.jacobian)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hw j.1))


end State

theorem exists_nonzero_scalar_annihilates_or_normalizes {κ F : Type} [Field F] (c : κ → F) :
    ∃ a : F, a ≠ 0 ∧ (a • c = 0 ∨ ∃ k, (a • c) k = 1) := by
  by_cases h : ∃ k, c k ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact ⟨(c k)⁻¹, inv_ne_zero hk, Or.inr ⟨k, by simp [hk]⟩⟩
  · simp only [not_exists, not_not] at h
    exact ⟨1, one_ne_zero, Or.inl (by ext k; simp [h])⟩

end reduction_proposition

theorem main_theorem_2 : reduction_proposition := by
  intro hN κ τ F _ _ _ _ _ _ c z n S s hcard hs hD
  obtain ⟨a, ha, hc⟩ := reduction_proposition.exists_nonzero_scalar_annihilates_or_normalizes c
  have hb : (z s)⁻¹ ≠ 0 := inv_ne_zero hs
  have h := hN κ τ F (a • c) ((z s)⁻¹ • z) n (reduction_proposition.jacobian_nonvanishing_under_scaling S ha hb) s hcard
    (by simp [hs]) hc hD
  rwa [logHeight_smul_eq_logHeight _ hb, logHeight_smul_eq_logHeight _ ha] at h

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

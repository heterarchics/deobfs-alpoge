import Proofs.roth_theorem_height_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.generic_polynomial_substitution
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

variable {σ τ : Type} (d : ℕ)

def aux_polynomial_def (n : ℕ) (s : σ) (v : τ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ :=
  X (.inr v) ^ n + ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), X (.inl (s, k)) * X (.inr v) ^ (k : ℕ)

theorem aux_poly_satisfies_property (hB : polynomial_l1_norm_height) {n : ℕ} (hn : n ≤ d) (s : σ) (v : τ) :
    bounded_height_number_field_conditions (2 * d + 1) (aux_polynomial_def d n s v) := by
  have mono : ∀ {g g' : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, g ≤ g' → bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g' P :=
    fun h hP => (hB _ Unit _ _ _ 0).1 h hP
  have hX : ∀ i, bounded_height_number_field_conditions 1 (X i : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := (hB _ Unit 0 0 0 0).2.2.1
  have house_pow_le_pow_house : ∀ {g : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, bounded_height_number_field_conditions g P → ∀ k, bounded_height_number_field_conditions (k * g) (P ^ k) :=
    fun hP => (hB _ Unit _ 0 _ 0).2.2.2.2.2.2.2.1 hP
  have hxv : ∀ k, bounded_height_number_field_conditions k (X (.inr v) ^ k : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := fun k => by
    simpa using house_pow_le_pow_house (hX (.inr v)) k
  have log_height_bound_2 : ∀ k : Fin d, bounded_height_number_field_conditions d (X (.inl (s, k)) * X (.inr v) ^ (k : ℕ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) :=
    fun k => mono (by omega) ((hB _ Unit 1 k _ _).2.2.2.2.2.2.1 (hX _) (hxv k))
  have hsum := ((hB ((σ × Fin d) ⊕ τ) (Fin d) d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.univ.filter fun k : Fin d => (k : ℕ) < n) _ fun k _ => log_height_bound_2 k).1
  have hcard : (Finset.univ.filter fun k : Fin d => (k : ℕ) < n).card ≤ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h1 : bounded_height_number_field_conditions (2 * d) (X (.inr v) ^ n : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := mono (by omega) (hxv n)
  exact (hB _ Unit (2 * d) 0 _ _).2.2.2.2.2.1 h1 (mono (by omega) hsum)

theorem aux_poly_partial_deriv_zero (n : ℕ) (s : σ) {u v : τ} (h : u ≠ v) : pderiv (.inr u) (aux_polynomial_def d n s v) = 0 := by
  classical
  simp [aux_polynomial_def, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Ne.symm h]

theorem finset_filter_sum_eq_range {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ d) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), g k = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem aux_poly_eval_zero (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (aux_polynomial_def (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have h0 := minpoly.aeval ℚ (x s)
  rw [hm.as_sum] at h0
  simp only [aux_polynomial_def, map_add, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, hw]
  rw [finset_filter_sum_eq_range _ hn (fun k => algebraMap ℚ F ((minpoly ℚ (x s)).coeff k) * x s ^ k)]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum] using h0

theorem aux_poly_deriv_eval_nonzero (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (pderiv (.inr v) (aux_polynomial_def (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v)) ≠ 0 := by
  classical
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have hsep := (Algebra.IsSeparable.isSeparable ℚ (x s)).aeval_derivative_ne_zero (minpoly.aeval ℚ (x s))
  rw [hm.as_sum] at hsep
  simp only [aux_polynomial_def, map_add, map_sum, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Pi.single_apply]
  simp [hw]
  rw [finset_filter_sum_eq_range _ hn (fun k => ((minpoly ℚ (x s)).coeff k : F) * ((k : F) * x s ^ (k - 1)))]
  simp [Polynomial.derivative_X_pow] at hsep
  convert hsep using 3

end bounded_height_framework_2.V.height_bound_roth_theorem.generic_polynomial_substitution

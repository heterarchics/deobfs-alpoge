module
public import Proofs.valuation_subring_membership
public import Proofs.logarithmic_derivative_decomposition
public import Proofs.det_expansion_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds

private theorem resultant_via_matrix_det (P : Pair) (u : Fin P.n → P.K) :
    P.determinant_ratio u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.shift_deriv j (u i)).det := by
  rw [Pair.determinant_ratio, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem resultant_det_substitution (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.shift_deriv j (u i) = P.shift_deriv j (P.x (σ₀ i) / P.x b)) :
    P.determinant_ratio u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det := by
  rw [resultant_via_matrix_det]
  simp only [hdu]

theorem resultant_nonzero_under_valuation (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.shift_deriv j (u i) = P.shift_deriv j (P.x (σ₀ i) / P.x b)) : P.determinant_ratio u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [resultant_det_substitution P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem resultant_ratio_in_valuation_ring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (h_convolution : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.shift_deriv j (u i) = P.shift_deriv j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.local_deriv_bound b, O.valuation s = 1 ∧ s * w i ∈ P.local_deriv_bound b) :
    P.determinant_ratio w / P.determinant_ratio u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => element_in_valuation_subring_resultant_valuation_derivations P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, theta_series_eq⟩ := hws i
    exact derivation_logarithmic_derivative_decomposition O (fun l => P.x l / P.x b) hA hs hs₁ theta_series_eq (hw i)
  choose C h_param_scheme hC using hc
  have h_pos_weight : P.determinant_ratio w = (Matrix.of fun i j => ∑ l, C i l * P.shift_deriv j (P.x l / P.x b)).det := by
    rw [Pair.determinant_ratio]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.shift_deriv j)
  have hmem :=
    det_ratio_in_valuation_ring O (fun l j => P.shift_deriv j (P.x l / P.x b)) σ₀ h_convolution h₀ C h_param_scheme
  have H_product_rule : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_pos_weight, resultant_det_substitution P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem H_product_rule hmem

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

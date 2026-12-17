module
public import Proofs.power_series_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private def coeff_coeff_vanishing_above (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma coeff_coeff_vanishing_above.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : coeff_coeff_vanishing_above p e) (h : e ≤ f) :
    coeff_coeff_vanishing_above p f :=
  fun m i hi => hp m i (by omega)

private lemma coeff_coeff_vanishing_above.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : coeff_coeff_vanishing_above p e) (hq : coeff_coeff_vanishing_above q e) :
    coeff_coeff_vanishing_above (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma coeff_coeff_vanishing_above.sub_2 {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : coeff_coeff_vanishing_above p e) (hq : coeff_coeff_vanishing_above q e) :
    coeff_coeff_vanishing_above (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma coeff_coeff_vanishing_above.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : coeff_coeff_vanishing_above p e) (hq : coeff_coeff_vanishing_above q f)
    (h : e + f ≤ g) : coeff_coeff_vanishing_above (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma coeff_coeff_vanishing_above.one_2 : coeff_coeff_vanishing_above 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma coeff_coeff_vanishing_above.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : coeff_coeff_vanishing_above p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : coeff_coeff_vanishing_above (p ^ n) g := by
  induction n generalizing g with
  | zero => exact coeff_coeff_vanishing_above.one_2.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma coeff_coeff_vanishing_above.coeff_coeff_vanishing_const (q : ℚ) : coeff_coeff_vanishing_above (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma coeff_coeff_vanishing_above.coeff_coeff_vanishing_poly_X : coeff_coeff_vanishing_above (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma coeff_coeff_vanishing_above.X : coeff_coeff_vanishing_above (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma coeff_coeff_vanishing_above.predicated_derivative {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : coeff_coeff_vanishing_above p e) :
    coeff_coeff_vanishing_above (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma coeff_coeff_vanishing_above.coeff_coeff_vanishing_nat_cast (k : ℕ) [k.AtLeastTwo] :
    coeff_coeff_vanishing_above (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact coeff_coeff_vanishing_above.coeff_coeff_vanishing_const _

theorem coeff_coeff_vanishing_recursive_step {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (schwarzian_like_expression (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : coeff_coeff_vanishing_above ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.predicated_derivative
  have h2 := h1.predicated_derivative
  have h3 := h2.predicated_derivative
  have hXs : coeff_coeff_vanishing_above (X + C (Polynomial.C s)) 0 :=
    (coeff_coeff_vanishing_above.X.mono (by norm_num)).add (coeff_coeff_vanishing_above.coeff_coeff_vanishing_const s)
  have hB : coeff_coeff_vanishing_above (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (coeff_coeff_vanishing_above.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : coeff_coeff_vanishing_above (C Polynomial.X * ψ) 0 := coeff_coeff_vanishing_above.coeff_coeff_vanishing_poly_X.mul h0 (by norm_num)
  have hY : coeff_coeff_vanishing_above (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (coeff_coeff_vanishing_above.coeff_coeff_vanishing_const s)).pow 2 le_rfl) (by norm_num)
  have hA : coeff_coeff_vanishing_above (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((coeff_coeff_vanishing_above.coeff_coeff_vanishing_nat_cast 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).sub_2
      ((coeff_coeff_vanishing_above.coeff_coeff_vanishing_nat_cast 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : coeff_coeff_vanishing_above ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((coeff_coeff_vanishing_above.coeff_coeff_vanishing_const r₁).mul hu (g := 0) (by norm_num))).add (coeff_coeff_vanishing_above.coeff_coeff_vanishing_const r₀)
  have hR' : coeff_coeff_vanishing_above (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((coeff_coeff_vanishing_above.X.pow 2 (g := 0) (by norm_num)).add
      ((coeff_coeff_vanishing_above.coeff_coeff_vanishing_const r₁).mul coeff_coeff_vanishing_above.X (g := 0) (by norm_num))).add
      (coeff_coeff_vanishing_above.coeff_coeff_vanishing_const r₀))
  have hD : coeff_coeff_vanishing_above (schwarzian_like_expression (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold schwarzian_like_expression
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.sub_2 ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end valuation_height_bounds_4

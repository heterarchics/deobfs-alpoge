module

public import Proofs.valuation_fiber_entropy

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

def sum_product_eval_indexed_norm_entropy_fiber (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

theorem divisibility_iff_factorization {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} :
    polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T ↔ ∀ x, ∃ q : Polynomial ℚ, sum_product_eval_indexed_norm_entropy_fiber A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  refine forall_congr' fun x => ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq⟩ : Polynomial.X ^ e ∣ sum_product_eval_indexed_norm_entropy_fiber A T x :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => (h d hd.le).trans (ite_eq_right hd.ne)
    refine ⟨q, hq, ?_⟩
    have he : (sum_product_eval_indexed_norm_entropy_fiber A T x).coeff e = S x := (h e le_rfl).trans (ite_eq_left rfl)
    rw [← he, hq, Polynomial.coeff_X_pow_mul']
    simp
  · rintro ⟨q, hq, h0⟩ i hi
    change (sum_product_eval_indexed_norm_entropy_fiber A T x).coeff i = _
    rw [hq, Polynomial.coeff_X_pow_mul']
    rcases hi.eq_or_lt with rfl | hi
    · simpa using h0
    · rw [ite_eq_right hi.not_ge, ite_eq_right hi.ne]

theorem polynomial_map_condition_indexed_norm_entropy_fiber_2.divisibility_congruence {A : ∀ v, X v → Y v → Polynomial ℤ} {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ}
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T)
    (hB : ∀ x, sum_product_eval_indexed_norm_entropy_fiber B U x = sum_product_eval_indexed_norm_entropy_fiber A T x) : polynomial_map_condition_indexed_norm_entropy_fiber_2 B e S U := by
  rw [divisibility_iff_factorization] at h ⊢
  simpa only [hB] using h

theorem polynomial_map_condition_indexed_norm_entropy_fiber_2.ne_zero_of_equiv {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem product_eval_factorization (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ) (x : ∀ v, Fin n → X v) :
    sum_product_eval_indexed_norm_entropy_fiber (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (power_sum_product_bound n T) x =
      ∏ i, sum_product_eval_indexed_norm_entropy_fiber A T fun v => x v i := by
  simp only [sum_product_eval_indexed_norm_entropy_fiber, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun v (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [power_sum_product_bound, Polynomial.map_prod, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem polynomial_map_condition_indexed_norm_entropy_fiber_2.power_sum_product_bound {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (n : ℕ) :
    polynomial_map_condition_indexed_norm_entropy_fiber_2 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n) (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  rw [divisibility_iff_factorization] at h ⊢
  choose q hq h0 using h
  refine fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [product_eval_factorization, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  · simp only [Polynomial.coeff_zero_prod, h0, entropy_decomposition_determinant.power_sum_product_bound]

def mv_polynomial_weight_bounded (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace mv_polynomial_weight_bounded
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem bounded_ratio_of_integer_matrix (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = tensor_contraction (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : mv_polynomial_weight_bounded S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, divisibility_iff_factorization.2 fun x => ⟨Polynomial.C (S x), ?_, by simp⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [sum_product_eval_indexed_norm_entropy_fiber, h x, tensor_contraction, map_sum, map_prod]

theorem Le_refl (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : mv_polynomial_weight_bounded T wt T wt := by
  classical
  refine bounded_ratio_of_integer_matrix (fun _ a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · rw [tensor_contraction, sum_eq_single x (fun y _ hy => ?_) (by simp)]
    · simp
    · obtain ⟨v, ratio_le_sum_cross⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ v) (by simp [ratio_le_sum_cross.symm]), zero_mul]
  · rw [show x = z from funext fun v => by simpa using hA v]

theorem power_sum_product_bound (h : mv_polynomial_weight_bounded S ws T wt) (n : ℕ) :
    mv_polynomial_weight_bounded (power_sum_product_bound n S) (fun x => ∑ i, ws fun v => x v i) (power_sum_product_bound n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hA, hw⟩ := h
  exact ⟨_, _, hA.power_sum_product_bound n, fun x z hz hx => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ i)) fun v => prod_ne_zero_iff.1 (hx v) i (mem_univ i)⟩

theorem reindex_T (h : mv_polynomial_weight_bounded S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop) {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v)) (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : mv_polynomial_weight_bounded R wr T wt := by
  classical
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨fun v a b => if p v a then A v (f v a) b else 0, e, ?_, fun x z hz hx => ?_⟩
  · rw [divisibility_iff_factorization] at hA ⊢
    intro x
    by_cases hp : ∀ v, p v (x v)
    · simpa only [sum_product_eval_indexed_norm_entropy_fiber, hp, ite_true, hR x hp] using hA fun v => f v (x v)
    · refine ⟨0, ?_, by simp [r_nonneg x hp]⟩
      obtain ⟨v, ratio_le_sum_cross⟩ := not_forall.1 hp
      rw [mul_zero]
      exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [ratio_le_sum_cross]), zero_mul]
  · have hp : ∀ v, p v (x v) := fun v => by_contra fun ratio_le_sum_cross => hx v (ite_eq_right ratio_le_sum_cross)
    exact (hr x hp).trans (hw _ z hz fun v => by simpa only [hp, ite_true] using hx v)

theorem rename (h : mv_polynomial_weight_bounded S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ} {unit_of_not_dvd : (∀ v, Z v) → ℝ}
    (hU : ∀ z, U z = T fun v => e v (z v)) (hu : ∀ z, (wt fun v => e v (z v)) ≤ unit_of_not_dvd z) : mv_polynomial_weight_bounded S ws U unit_of_not_dvd := by
  obtain ⟨A, d, hA, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), d, hA.divisibility_congruence fun x => ?_, fun x z hz hx =>
    (hw x _ (hU z ▸ hz) hx).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem step_indicator_diff_orthogonal_pair_lattice_steps {w : ℝ} (h : mv_polynomial_weight_bounded S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ} (hU : ∀ z, w ≤ wt z → U z = T z)
    (h_bound_54 : ∀ z, wt z < w → U z = 0) : ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S U := by
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨A, e, hA.divisibility_congruence fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  · by_cases hT : T z = 0
    · rw [h_bound_54 z hz, hT]
    · obtain ⟨v, ratio_le_sum_cross⟩ := not_forall.1 fun hx => (hw x z hT hx).not_gt hz
      rw [prod_eq_zero (mem_univ v) (by simp [not_not.1 ratio_le_sum_cross]), zero_mul, zero_mul]

end mv_polynomial_weight_bounded
end entropy_decomposition_determinant.indexed_norm_entropy_fiber

module

public import Proofs.fiber_count_height

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

def poly_sum_product (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

theorem equiv_divisibility_char {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T ↔
      ∀ x, ∃ q : Polynomial ℚ, poly_sum_product A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  change (∀ x, ∀ i ≤ e, (poly_sum_product A T x).coeff i = if i = e then S x else 0) ↔ _
  refine forall_congr' fun x => ⟨fun h => ?_, fun ⟨q, hq, h0⟩ i hi => ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.2 fun d (hd : d < e) => by
      simpa [hd.ne] using h d hd.le
    exact ⟨q, hq, by simpa [hq, Polynomial.coeff_X_pow_mul'] using h e le_rfl⟩
  rw [hq, Polynomial.coeff_X_pow_mul']
  rcases hi.lt_or_eq with hi | rfl
  · simp [hi.ne, not_le.2 hi]
  · simp [h0]

theorem polynomial_map_condition_indexed_norm_entropy_fiber_3.equiv_substitution {A : ∀ v, X v → Y v → Polynomial ℤ}
    {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T) (hB : ∀ x, poly_sum_product B U x = poly_sum_product A T x) :
    polynomial_map_condition_indexed_norm_entropy_fiber_3 B e S U :=
  fun x i hi => (congrArg (Polynomial.coeff · i) (hB x)).trans (h x i hi)

theorem polynomial_map_condition_indexed_norm_entropy_fiber_3.equiv_nonzero_T {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem poly_sum_product_finprod (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ)
    (x : ∀ v, Fin n → X v) :
    poly_sum_product (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (nat_poly_bound_growth_bound_predicates n T) x =
      ∏ i, poly_sum_product A T fun v => x v i := by
  simp only [poly_sum_product]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (v : V) (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [Polynomial.map_prod, nat_poly_bound_growth_bound_predicates, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem polynomial_map_condition_indexed_norm_entropy_fiber_3.nat_poly_bound_growth_bound_predicates {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T) (n : ℕ) :
    polynomial_map_condition_indexed_norm_entropy_fiber_3 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n)
      (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) := by
  choose q hq h0 using equiv_divisibility_char.1 h
  refine equiv_divisibility_char.2 fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [poly_sum_product_finprod, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      pow_mul]
  · simp [Polynomial.coeff_zero_prod, h0, entropy_decomposition_determinant.nat_poly_bound_growth_bound_predicates]

def mv_polynomial_weight_bounded (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) :
    Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace mv_polynomial_weight_bounded
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem integer_realization_backward (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = factor_sum_product (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : mv_polynomial_weight_bounded S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, equiv_divisibility_char.2 fun x => ⟨_, (one_mul _).symm, ?_⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [poly_sum_product, h, factor_sum_product, Polynomial.coeff_zero_prod]

theorem identity_2 (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : mv_polynomial_weight_bounded T wt T wt := by
  classical
  refine integer_realization_backward (fun v a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · simp [factor_sum_product, Fintype.prod_boole, ← funext_iff]
  · obtain rfl : x = z := funext fun v => by simpa using hA v
    exact le_rfl

theorem nat_poly_bound_growth_bound_predicates (h : mv_polynomial_weight_bounded S ws T wt) (n : ℕ) :
    mv_polynomial_weight_bounded (nat_poly_bound_growth_bound_predicates n S) (fun x => ∑ i, ws fun v => x v i) (nat_poly_bound_growth_bound_predicates n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hL, hw⟩ := h
  exact ⟨_, e * n, hL.nat_poly_bound_growth_bound_predicates n, fun x z hz hA => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ _)) fun v => prod_ne_zero_iff.1 (hA v) i (mem_univ _)⟩

theorem preimage_2 (h : mv_polynomial_weight_bounded S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop)
    {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v))
    (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : mv_polynomial_weight_bounded R wr T wt := by
  classical
  obtain ⟨A, e, hL, hw⟩ := h
  choose q hq h0 using equiv_divisibility_char.1 hL
  refine ⟨fun v c b => if p v c then A v (f v c) b else 0, e, equiv_divisibility_char.2 fun x => ?_,
    fun x z hz hB => ?_⟩
  · by_cases hx : ∀ v, p v (x v)
    · exact ⟨q fun v => f v (x v), by rw [← hq]; simp [poly_sum_product, hx], by rw [h0, hR x hx]⟩
    refine ⟨0, ?_, by simp [r_nonneg x hx]⟩
    obtain ⟨v, boolean_component_weight⟩ := not_forall.1 hx
    rw [mul_zero]
    exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [boolean_component_weight]), zero_mul]
  have hx : ∀ v, p v (x v) := fun v => by_contra fun boolean_component_weight => hB v (by simp [boolean_component_weight])
  exact (hr x hx).trans (hw _ z hz fun v => by simpa [hx v] using hB v)

theorem rename (h : mv_polynomial_weight_bounded S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ}
    {unit_of_not_dvd : (∀ v, Z v) → ℝ} (hU : ∀ z, U z = T fun v => e v (z v))
    (hu : ∀ z, (wt fun v => e v (z v)) ≤ unit_of_not_dvd z) : mv_polynomial_weight_bounded S ws U unit_of_not_dvd := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), k, hL.equiv_substitution fun x => ?_, fun x z hz hA =>
    (hw x _ (by rwa [← hU]) hA).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem predicate_monotone_in_radius_v2 {w : ℝ} (h : mv_polynomial_weight_bounded S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ}
    (hU : ∀ z, w ≤ wt z → U z = T z) (h_bound_57 : ∀ z, wt z < w → U z = 0) :
    ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S U := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨A, k, hL.equiv_substitution fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  by_cases hT : T z = 0
  · simp [h_bound_57 z hz, hT]
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, A v (x v) (z v) = 0 := by
    by_contra! hA; exact (hw x z hT hA).not_gt hz
  have : ∏ u, (A u (x u) (z u)).map (Int.castRingHom ℚ) = 0 :=
    prod_eq_zero (mem_univ v) (by simp [boolean_component_weight])
  simp [h_bound_57 z hz, this]

end mv_polynomial_weight_bounded
end entropy_decomposition_determinant.indexed_norm_entropy_fiber

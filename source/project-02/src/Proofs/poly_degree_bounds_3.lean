module
public import Proofs.ideal_defined_polynomial
public import Proofs.poly_degree_bound

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem has_property_linear_recurrence_and_polynomial_bounds_2 (A : bounded_degree_index d → R) : poly_degree_le d (sum_monomial_from_coefficients A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_vanishes_beyond_degree_linear_recurrence_and_polynomial_bounds A (by omega))

theorem has_property_linear_recurrence_and_polynomial_bounds_3 (A : bounded_degree_index n → R) : poly_degree_le n (variable_renaming_is_polynomial A) := by
  intro i j hij
  by_contra hlt
  exact hij (monic_polynomial_coeff_vanishes A (by omega))

theorem has_property_linear_recurrence_and_polynomial_bounds_4 (a : Fin (n + 1) × Fin (n - 1)) : poly_degree_le (2 * n) (specific_monomial_is_polynomial R n a) := by
  intro i j hij
  rw [specific_monomial_is_polynomial, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem poly_degree_le.smul (h : poly_degree_le d u) (c : R) : poly_degree_le d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem poly_degree_le.unary_op (h : poly_degree_le d u) : poly_degree_le (d - 1) (unary_op u) := by
  intro i j hij
  rw [coeff_equals_derivative, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem poly_degree_le.binary_op (hG : poly_degree_le n G) (h : poly_degree_le d u) : poly_degree_le (n + d - 1) (binary_op G u) := by
  exact ((hG.bounded_complexity_derivative.mul h.unary_op).sub_2 (hG.unary_op.mul h.bounded_complexity_derivative)).mono (by omega)

theorem poly_degree_le.ternary_op (hG : poly_degree_le n G) (h : poly_degree_le d u) (h' : poly_degree_le e v) :
    poly_degree_le (n + d + e) (ternary_op G u v) := by
  exact ((h.mul (hG.binary_op h')).mono (by omega)).sub_2 ((h'.mul (hG.binary_op h)).mono (by omega))

private theorem degree_bound_mod_by_monic (hm : G.Monic) (hG : poly_degree_le G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → poly_degree_le d u → poly_degree_le d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.natDegree_bounded_by_family
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have total_coeff_degree := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have h_sum_bound_11 : poly_degree_le d (u - G * t) := by
      refine h.sub_2 ((hG.mul ((C_degree_bound (h.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds u.natDegree)).mul
        (Y_degree_one.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 total_coeff_degree).trans_le (Nat.lt_succ_iff.1 hk)) h_sum_bound_11

theorem poly_degree_le.modby_mono (hm : G.Monic) (hG : poly_degree_le G.natDegree G) (h : poly_degree_le d u) :
    poly_degree_le d (u %ₘ G) := by
  exact degree_bound_mod_by_monic hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem poly_degree_le.poly_homogeneous_eval {a b c : R[X][Y]} (ha : poly_degree_le e a) (hb : poly_degree_le e b) (hc : poly_degree_le e c) (d : ℕ)
    (q : R[X][Y]) : poly_degree_le (d * e) (poly_homogeneous_eval d q a b c) := by
  refine poly_degree_le.growth_bound_finset_sum _ fun j hj => poly_degree_le.growth_bound_finset_sum _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : poly_degree_le 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact C_degree_bound (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem aeval_triple_commutes_alg_hom [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (poly_homogeneous_eval d q a b c) = poly_homogeneous_eval d q (f a) (f b) (f c) := by
  simp only [poly_homogeneous_eval, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem aeval_triple_commutes_map (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    poly_homogeneous_eval d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (poly_homogeneous_eval d q a b c).map (mapRingHom f) := by
  simp [poly_homogeneous_eval, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem aeval_triple_linear [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : poly_homogeneous_eval d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • poly_homogeneous_eval d (q l) a b c := by
  simp only [poly_homogeneous_eval, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem poly_degree_le.aeval_triple_scaled [Algebra R S] (h : poly_degree_le d u) (w a b : S) :
    bounded_height_framework.linear_recurrence_and_polynomial_bounds.poly_homogeneous_eval d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.aevalAeval_factorization, ← homogeneous_scaling_linear_recurrence_and_polynomial_bounds, mul_one, mul_comm a, mul_comm b]

theorem commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.poly_homogeneous_eval {ι : Type} {E A B C : family_of_polynomials ι} (hE : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (hA : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds A) (hB : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds B)
    (hC : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds C) (d : ℕ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds fun R _ x => bounded_height_framework.linear_recurrence_and_polynomial_bounds.poly_homogeneous_eval d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact aeval_triple_commutes_map f d _ _ _ _

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

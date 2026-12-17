import Proofs.nullstellensatz_dichotomy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultrafilter_valuation_nullstellensatz
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

def coeffs_vanish_under_g (g : B →+* Ω) (p : B[X]) : Prop := ∀ i, g (p.coeff i) = 0

theorem reflect_eval_identity_ultrafilter_valuation_nullstellensatz {x : K} (x0 : x ≠ 0) (q : B[X]) (h : eval₂ B.subtype x⁻¹ q = 1) :
    eval₂ B.subtype x (reflect q.natDegree q) = x ^ q.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
  have e := eval₂_reflect_mul_pow B.subtype x⁻¹ q.natDegree q le_rfl
  rw [h, invOf_eq_inv, inv_inv] at e
  calc eval₂ B.subtype x (reflect q.natDegree q)
      = eval₂ B.subtype x (reflect q.natDegree q) * x⁻¹ ^ q.natDegree * x ^ q.natDegree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ x0, one_pow, mul_one]
    _ = x ^ q.natDegree := by rw [e, one_mul]

theorem reduce (hE : algebraic_dependence_on_subring B g) {x : K} (x0 : x ≠ 0) {p q : B[X]} (hp : coeffs_vanish_under_g g p) (hq : coeffs_vanish_under_g g q)
    (hpx : eval₂ B.subtype x p = 1) (q_pair : eval₂ B.subtype x⁻¹ q = 1) (hd : q.natDegree ≤ p.natDegree)
    (hn : 0 < p.natDegree) :
    ∃ p' : B[X], coeffs_vanish_under_g g p' ∧ eval₂ B.subtype x p' = 1 ∧ p'.natDegree < p.natDegree := by
  set n := p.natDegree
  set k := q.natDegree
  set s : B[X] := reflect k q - X ^ k
  have sum_x_coords : eval₂ B.subtype x s = 0 := by
    rw [eval₂_sub, reflect_eval_identity_ultrafilter_valuation_nullstellensatz x0 q q_pair, eval₂_X_pow, sub_self]
  set u : B := q.coeff 0 - 1
  have unit_determinant_in_group : g u ≠ 0 := by simp [u, hq 0]
  set v : B := ⟨_, center_subring hE unit_determinant_in_group⟩
  have matrix_of_pair_index : u * v = 1 := Subtype.ext (mul_inv_cancel₀ (nonzero_image_implies_nonzero unit_determinant_in_group))
  have sk : s.coeff k = u := by
    rw [coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  have monomial_degree_bound_smooth_height_number_field_lifts : s.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have rj : revAt k j = j := by rw [← revAtFun_eq]; exact ite_eq_right (by omega)
    rw [coeff_sub, coeff_reflect, rj,
      coeff_eq_zero_of_natDegree_lt hj, coeff_X_pow, ite_eq_right (by omega), sub_zero]
  set r : B[X] := X ^ (n - k) * s
  have fin_n_vector : r.coeff n = u := by
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, sk]
  have nat_deg_le_n : r.natDegree ≤ n :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := B) (n - k); omega)
  set c : B := p.coeff n * v
  refine ⟨p - C c * r, fun i => ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, map_sub, map_mul, map_mul, hp i, hp n]
    ring
  · rw [eval₂_sub, eval₂_mul, eval₂_mul, sum_x_coords, mul_zero, mul_zero, sub_zero, hpx]
  · have K_d_leq_m : (p - C c * r).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans nat_deg_le_n))
    have cn : (p - C c * r).coeff n = 0 := by
      rw [coeff_sub, coeff_C_mul, fin_n_vector, mul_assoc, mul_comm v u, matrix_of_pair_index, mul_one, sub_self]
    refine lt_of_le_of_ne K_d_leq_m fun e => ?_
    have relative_measure_of_cell_submodule : (p - C c * r).leadingCoeff = 0 := by rw [leadingCoeff, e, cn]
    rw [leadingCoeff_eq_zero] at relative_measure_of_cell_submodule
    rw [relative_measure_of_cell_submodule, natDegree_zero] at e
    omega

theorem lift_to_extended_index {x : K} {p : B[X]} (hp : coeffs_vanish_under_g g p) (hpx : eval₂ B.subtype x p = 1) (h0 : p.natDegree = 0) : False := by
  rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hpx
  have e : p.coeff 0 = 1 := Subtype.ext hpx
  have z := hp 0
  rw [e, map_one] at z
  exact one_ne_zero z

theorem count_in_set (hE : algebraic_dependence_on_subring B g) (N : ℕ) : ∀ x : K, x ≠ 0 → ∀ p q : B[X], coeffs_vanish_under_g g p → coeffs_vanish_under_g g q →
    eval₂ B.subtype x p = 1 → eval₂ B.subtype x⁻¹ q = 1 → p.natDegree + q.natDegree ≤ N → False := by
  induction N with
  | zero => intro x _ p q hp _ hpx _ hN; exact lift_to_extended_index hp hpx (by omega)
  | succ N ih =>
    intro x x0 p q hp hq hpx q_pair hN
    rcases le_total q.natDegree p.natDegree with h | h
    · rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · exact lift_to_extended_index hp hpx h0
      · obtain ⟨p', h1, h2, h3⟩ := reduce hE x0 hp hq hpx q_pair h h0
        exact ih x x0 p' q h1 hq h2 q_pair (by omega)
    · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exact lift_to_extended_index hq q_pair h0
      · have h_state : eval₂ B.subtype x⁻¹⁻¹ p = 1 := by rwa [inv_inv]
        obtain ⟨q', h1, h2, h3⟩ := reduce hE (inv_ne_zero x0) hq hp q_pair h_state h h0
        exact ih x x0 p q' hp h1 hpx h2 (by omega)

theorem val [IsAlgClosed Ω] (hE : algebraic_dependence_on_subring B g) {x : K} (x0 : x ≠ 0) : x ∈ B ∨ x⁻¹ ∈ B := by
  by_contra c
  rw [not_or] at c
  rcases alternation_sum hE x with ⟨ω, hω⟩ | ⟨p, hp, hpx⟩
  · exact c.1 (hE x ω hω)
  rcases alternation_sum hE x⁻¹ with ⟨ω, hω⟩ | ⟨q, hq, q_pair⟩
  · exact c.2 (hE _ ω hω)
  exact count_in_set hE _ x x0 p q hp hq hpx q_pair le_rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.ultrafilter_valuation_nullstellensatz

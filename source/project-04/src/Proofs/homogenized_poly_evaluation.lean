module

public import Proofs.local_deficiency_weighted

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def submodule_x (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem eval_homogenized_poly_expanded (D : ℕ) (q : k[X]) (x y : A) :
    submodule_x D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [submodule_x, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem eval_poly_add_gl2_transform_polynomials (D : ℕ) (p q : k[X]) (x y : A) : submodule_x D (p + q) x y = submodule_x D p x y + submodule_x D q x y := by
  simp [submodule_x]

theorem eval_poly_sub (D : ℕ) (p q : k[X]) (x y : A) : submodule_x D (p - q) x y = submodule_x D p x y - submodule_x D q x y := by
  simp [submodule_x]

theorem eval_poly_smul_gl2_transform_polynomials (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    submodule_x D (C c * q) x y = algebraMap k A c * submodule_x D q x y := by
  simp [submodule_x]

theorem eval_poly_finset_sum {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    submodule_x D (∑ i ∈ s, q i) x y = ∑ i ∈ s, submodule_x D (q i) x y := by
  simp [submodule_x, homogenize_finsetSum]

theorem eval_poly_one (D : ℕ) (x y : A) : submodule_x D (1 : k[X]) x y = y ^ D := by
  simp [submodule_x]

theorem eval_poly_mul_gl2_transform_polynomials {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    submodule_x (D + E) (p * q) x y = submodule_x D p x y * submodule_x E q x y := by
  simp [submodule_x, homogenize_mul p q hp hq]

theorem nat_degree_pow_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem eval_poly_pow_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    submodule_x n (L ^ n) x y = submodule_x 1 L x y ^ n := by
  induction n with
  | zero => simp [eval_poly_one]
  | succ n ih => rw [pow_succ, eval_poly_mul_gl2_transform_polynomials (nat_degree_pow_linear hL n) hL, ih, pow_succ]

theorem eval_poly_linear (a b : k) (x y : A) :
    submodule_x 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [submodule_x]

theorem eval_poly_scaling (D : ℕ) (q : k[X]) (c x y : A) : submodule_x D q (c * x) (c * y) = c ^ D * submodule_x D q x y := by
  rw [eval_homogenized_poly_expanded, eval_homogenized_poly_expanded, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem eval_poly_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : submodule_x D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem eval_poly_at_point_gl2_transform_polynomials {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : submodule_x D q v 1 = q.eval v := by
  rw [submodule_x, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem eval_poly_coeff (D : ℕ) (q : k[X]) : submodule_x D q (1 : k) 0 = q.coeff D := by
  rw [eval_homogenized_poly_expanded, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem eval_poly_result_degree (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (submodule_x D q L L').natDegree ≤ D := by
  rw [eval_homogenized_poly_expanded]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := nat_degree_pow_linear hL i
  have h₂ := nat_degree_pow_linear hL' (D - i)
  omega

theorem eval_poly_composition (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    submodule_x D (submodule_x D q L L') x y = submodule_x D q (submodule_x 1 L x y) (submodule_x 1 L' x y) := by
  rw [eval_homogenized_poly_expanded D q L L', eval_poly_finset_sum, eval_homogenized_poly_expanded D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, eval_poly_smul_gl2_transform_polynomials,
    eval_poly_mul_gl2_transform_polynomials (nat_degree_pow_linear hL i) (nat_degree_pow_linear hL' j), eval_poly_pow_linear hL, eval_poly_pow_linear hL',
    mul_assoc]

def one_point_to_k (s : OnePoint k) : k := s.elim 1 id
def one_point_to_pair_snd (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := submodule_x D q (one_point_to_k s) (one_point_to_pair_snd s)
def linear_map_preserves_reduction (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegree_le_fst (f g : k[X]) : f.natDegree ≤ max_nat_degree f g := le_max_left _ _

theorem natDegree_le_snd (f g : k[X]) : g.natDegree ≤ max_nat_degree f g := le_max_right _ _

theorem val_infty_eq_coeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := eval_poly_coeff D q

theorem spec_val_eq_phi {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := eval_poly_at_point_gl2_transform_polynomials hq v

theorem linear_form_natDegree_le_one (s : OnePoint k) : (linear_map_preserves_reduction s).natDegree ≤ 1 := by
  cases s <;> simp [linear_map_preserves_reduction]

theorem linear_form_ne_zero (s : OnePoint k) : linear_map_preserves_reduction s ≠ 0 := by
  cases s <;> simp [linear_map_preserves_reduction, X_sub_C_ne_zero]

theorem linear_form_vanishes_at_own_point (s : OnePoint k) : val 1 (linear_map_preserves_reduction s) s = 0 := by
  cases s with
  | infty => simp [val_infty_eq_coeff, linear_map_preserves_reduction, coeff_one]
  | coe v => rw [spec_val_eq_phi (linear_form_natDegree_le_one _)]; simp [linear_map_preserves_reduction]

theorem vanishing_degree_one_implies_multiple_of_linear_form {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * linear_map_preserves_reduction s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, eval_poly_linear, one_point_to_k, one_point_to_pair_snd, linear_map_preserves_reduction] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, eval_poly_linear, one_point_to_k, one_point_to_pair_snd, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, linear_map_preserves_reduction, sub_eq_add_neg, mul_add]⟩

theorem val_nonzero_implies_coprime {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (linear_map_preserves_reduction s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [spec_val_eq_phi hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem resultant_via_val (l : OnePoint k) (f g : k[X]) : linear_combination_at_point l f g = submodule_x 1 (linear_map_preserves_reduction l) g f := by
  cases l <;> simp [linear_combination_at_point, linear_map_preserves_reduction, submodule_x]

theorem discriminant_via_val (f g : k[X]) (s : OnePoint k) :
    reduce_modulo_place f g s = ratio_def (val (max_nat_degree f g) f s) (val (max_nat_degree f g) g s) := by
  cases s with
  | infty => simp [reduce_modulo_place, val_infty_eq_coeff]
  | coe v => rw [spec_val_eq_phi (natDegree_le_fst f g), spec_val_eq_phi (natDegree_le_snd f g)]; rfl

theorem ord_eq_multiplicity_char {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ valuation_log_at b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = linear_map_preserves_reduction b ^ m * r := by
  cases b with
  | infty =>
    simp only [valuation_log_at, linear_map_preserves_reduction, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [valuation_log_at, linear_map_preserves_reduction, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem ord_invariant_under_scalar (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    valuation_log_at b D (C c * q) = valuation_log_at b D q := by
  cases b with
  | infty => simp [valuation_log_at, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [valuation_log_at, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem coprime_implies_nonvanishing_at_some_point {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (max_nat_degree f g) f s ≠ 0 ∨ val (max_nat_degree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty_eq_coeff, val_infty_eq_coeff]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have kernel_nonzero := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [max_nat_degree]
    omega
  | coe v =>
    rw [spec_val_eq_phi (natDegree_le_fst f g), spec_val_eq_phi (natDegree_le_snd f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem valuation_at_infinity_degree_bound {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : max_nat_degree f g = D := by
  rw [val_infty_eq_coeff, val_infty_eq_coeff] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem a_ratio_property {c : k} (hc : c ≠ 0) (x y : k) : ratio_def (c * x) (c * y) = ratio_def x y := by
  by_cases hx : x = 0 <;> simp [ratio_def, hc, hx, mul_div_mul_left _ _ hc]

theorem valuation_proportional_decomposition {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * one_point_to_k (ratio_def x y) ∧ x = c * one_point_to_pair_snd (ratio_def x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [ratio_def, hx, one_point_to_k], by simp [ratio_def, hx, one_point_to_pair_snd]⟩
  · exact ⟨x, hx, by simp [ratio_def, hx, one_point_to_k, mul_div_cancel₀], by simp [ratio_def, hx, one_point_to_pair_snd]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

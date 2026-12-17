module
public import Proofs.weighted_local_contributions

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def four_point_cayley_matrix (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem phi_expand_low_degree (D : ℕ) (q : k[X]) (x y : A) :
    four_point_cayley_matrix D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [four_point_cayley_matrix, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem binary_form_additive (D : ℕ) (p q : k[X]) (x y : A) : four_point_cayley_matrix D (p + q) x y = four_point_cayley_matrix D p x y + four_point_cayley_matrix D q x y := by
  simp [four_point_cayley_matrix, homogenize_add]

theorem binary_form_subtractive (D : ℕ) (p q : k[X]) (x y : A) : four_point_cayley_matrix D (p - q) x y = four_point_cayley_matrix D p x y - four_point_cayley_matrix D q x y := by
  simp [four_point_cayley_matrix, homogenize_sub]

theorem binary_form_scalar_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    four_point_cayley_matrix D (C c * q) x y = algebraMap k A c * four_point_cayley_matrix D q x y := by simp [four_point_cayley_matrix, homogenize_C_mul]

theorem linear_combination_map_finsum {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    four_point_cayley_matrix D (∑ i ∈ s, q i) x y = ∑ i ∈ s, four_point_cayley_matrix D (q i) x y := by simp [four_point_cayley_matrix, homogenize_finsetSum]

theorem binary_form_one (D : ℕ) (x y : A) : four_point_cayley_matrix D (1 : k[X]) x y = y ^ D := by simp [four_point_cayley_matrix, homogenize_one]

theorem binary_form_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    four_point_cayley_matrix (D + E) (p * q) x y = four_point_cayley_matrix D p x y * four_point_cayley_matrix E q x y := by
  rw [four_point_cayley_matrix, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem nat_degree_pow_linear_le_n {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem eval_poly_pow_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    four_point_cayley_matrix n (L ^ n) x y = four_point_cayley_matrix 1 L x y ^ n := by
  induction n with
  | zero => simp [binary_form_one]
  | succ n ih => rw [pow_succ, binary_form_mul (nat_degree_pow_linear_le_n hL n) hL, ih, pow_succ]

theorem bilinear_form_linear_expansion (a b : k) (x y : A) :
    four_point_cayley_matrix 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [phi_expand_low_degree, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem bilinear_form_scalar_pullout_gl2_transform_polynomials (D : ℕ) (q : k[X]) (c x y : A) : four_point_cayley_matrix D q (c * x) (c * y) = c ^ D * four_point_cayley_matrix D q x y := by
  rw [phi_expand_low_degree, phi_expand_low_degree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem eval_poly_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : four_point_cayley_matrix D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem bilinear_form_eval_specialization {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : four_point_cayley_matrix D q v 1 = q.eval v := by
  rw [four_point_cayley_matrix, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem bilinear_form_coeff_extraction (D : ℕ) (q : k[X]) : four_point_cayley_matrix D q (1 : k) 0 = q.coeff D := by
  rw [phi_expand_low_degree, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem bilinear_form_degree_bound (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (four_point_cayley_matrix D q L L').natDegree ≤ D := by
  rw [phi_expand_low_degree]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (nat_degree_pow_linear_le_n hL i) (nat_degree_pow_linear_le_n hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem bilinear_form_composition_law (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    four_point_cayley_matrix D (four_point_cayley_matrix D q L L') x y = four_point_cayley_matrix D q (four_point_cayley_matrix 1 L x y) (four_point_cayley_matrix 1 L' x y) := by
  rw [phi_expand_low_degree D q L L', linear_combination_map_finsum, phi_expand_low_degree]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := binary_form_mul (nat_degree_pow_linear_le_n hL i) (nat_degree_pow_linear_le_n hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, binary_form_scalar_mul, hm, eval_poly_pow_linear hL, eval_poly_pow_linear hL', mul_assoc]

def one_point_to_k (s : OnePoint k) : k := s.elim 1 id
def one_point_to_pair_snd (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := four_point_cayley_matrix D q (one_point_to_k s) (one_point_to_pair_snd s)
def linear_combination_of_evaluations (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegree_le_fst (f g : k[X]) : f.natDegree ≤ max_nat_degree f g := le_max_left _ _

theorem natDegree_le_snd (f g : k[X]) : g.natDegree ≤ max_nat_degree f g := le_max_right _ _

theorem val_infty_eq_coeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := bilinear_form_coeff_extraction D q

theorem val_finite_eq_eval {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := bilinear_form_eval_specialization hq v

theorem one_point_poly_degree_le_one (s : OnePoint k) : (linear_combination_of_evaluations s).natDegree ≤ 1 := by
  cases s with | infty => simp [linear_combination_of_evaluations] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem swap_neg_nonzero (s : OnePoint k) : linear_combination_of_evaluations s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem one_point_poly_vanishes (s : OnePoint k) : val 1 (linear_combination_of_evaluations s) s = 0 := by
  cases s with
  | infty => rw [val_infty_eq_coeff]; simp [linear_combination_of_evaluations, coeff_one]
  | coe v => rw [val_finite_eq_eval (one_point_poly_degree_le_one _)]; simp [linear_combination_of_evaluations]

theorem linear_vanishing_implies_scalar_multiple {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * linear_combination_of_evaluations s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [val_infty_eq_coeff, linear_combination_of_evaluations]⟩
  | coe v =>
    rw [val_finite_eq_eval hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [linear_combination_of_evaluations]
    ring

theorem val_nonzero_implies_coprime {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (linear_combination_of_evaluations s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_finite_eq_eval hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem as_bilinear_form_gl2_transform_polynomials (l : OnePoint k) (f g : k[X]) : linear_combination_at_point l f g = four_point_cayley_matrix 1 (linear_combination_of_evaluations l) g f := by
  cases l with
  | infty => show f = four_point_cayley_matrix 1 (1 : k[X]) g f; rw [binary_form_one, pow_one]
  | coe v =>
    rw [show linear_combination_of_evaluations (v : OnePoint k) = C 1 * X + C (-v) by simp [linear_combination_of_evaluations, sub_eq_add_neg], bilinear_form_linear_expansion]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem val_decomposition_gl2_transform_polynomials (f g : k[X]) (s : OnePoint k) :
    reduce_modulo_place f g s = growth_factor_growth_sequence_moments (val (max_nat_degree f g) f s) (val (max_nat_degree f g) g s) := by
  cases s with
  | infty => rw [val_infty_eq_coeff, val_infty_eq_coeff]; rfl
  | coe v => rw [val_finite_eq_eval (natDegree_le_fst f g), val_finite_eq_eval (natDegree_le_snd f g)]; rfl

theorem order_divisibility_characterization {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ neg_log_valuation b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = linear_combination_of_evaluations b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem order_scalar_invariance (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    neg_log_valuation b D (C c * q) = neg_log_valuation b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem coprime_coeff_contradiction {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (max_nat_degree f g) = 0)
    (hg : g.coeff (max_nat_degree f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [max_nat_degree, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem bezout_nonvanishing_at_point {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (max_nat_degree f g) f s ≠ 0 ∨ val (max_nat_degree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty_eq_coeff, val_infty_eq_coeff]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact coprime_coeff_contradiction h e hc.1 hc.2
    · have e' : max_nat_degree g f = max_nat_degree f g := max_comm _ _
      exact coprime_coeff_contradiction h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [val_finite_eq_eval (natDegree_le_fst f g), val_finite_eq_eval (natDegree_le_snd f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem bezout_degree_bound_gl2_transform_polynomials {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : max_nat_degree f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [val_infty_eq_coeff] at h <;> simp [max_nat_degree, le_natDegree_of_ne_zero h]

private theorem homogeneous_coord_zero_first (y : k) : growth_factor_growth_sequence_moments 0 y = OnePoint.infty := by simp [growth_factor_growth_sequence_moments]
private theorem homogeneous_coord_nonzero_first {x : k} (hx : x ≠ 0) (y : k) : growth_factor_growth_sequence_moments x y = ((y / x : k) : OnePoint k) := by
  simp [growth_factor_growth_sequence_moments, hx]

theorem homogeneous_coord_scale_invariant {c : k} (hc : c ≠ 0) (x y : k) : growth_factor_growth_sequence_moments (c * x) (c * y) = growth_factor_growth_sequence_moments x y := by
  by_cases hx : x = 0 <;> simp [growth_factor_growth_sequence_moments, hx, hc, mul_div_mul_left]

theorem homogeneous_coord_decomposition {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * one_point_to_k (growth_factor_growth_sequence_moments x y) ∧ x = c * one_point_to_pair_snd (growth_factor_growth_sequence_moments x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [homogeneous_coord_zero_first]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [homogeneous_coord_nonzero_first hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

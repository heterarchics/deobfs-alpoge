import Proofs.witt_vector_filtration_12

noncomputable section

namespace bounded_height_framework.witt_vector_valuation_filtration

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def degree_at_least_ideal (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem mem_degree_at_least_zero (p : MvPolynomial ι A) : p ∈ degree_at_least_ideal 0 :=
  fun _ _ => Nat.zero_le _

private theorem degree_at_least_anti_mono {m n : ℕ} (h : m ≤ n) :
    (degree_at_least_ideal n : Ideal (MvPolynomial ι A)) ≤ degree_at_least_ideal m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem degree_at_least_mul {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ degree_at_least_ideal m)
    (hq : q ∈ degree_at_least_ideal n) : p * q ∈ degree_at_least_ideal (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem variable_mem_degree_at_least_one (j : ι) : (X j : MvPolynomial ι A) ∈ degree_at_least_ideal 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeff_zero_below_degree_bound {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ degree_at_least_ideal n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem degree_at_least_mul_approx {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ degree_at_least_ideal β) (hx' : x' ∈ degree_at_least_ideal α) (hx : x - x' ∈ degree_at_least_ideal (n + α - 1))
    (hy' : y - y' ∈ degree_at_least_ideal (n + β - 1)) : x * y - x' * y' ∈ degree_at_least_ideal (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (degree_at_least_anti_mono ?_ (degree_at_least_mul hx hy))
    (degree_at_least_anti_mono ?_ (degree_at_least_mul hx' hy')) <;> omega

private theorem degree_at_least_pow {x : MvPolynomial ι A} (hx : x ∈ degree_at_least_ideal 1) (e : ℕ) :
    x ^ e ∈ degree_at_least_ideal e := by
  induction e with
  | zero => exact mem_degree_at_least_zero _
  | succ e ih => rw [pow_succ]; exact degree_at_least_mul ih hx

private theorem degree_at_least_pow_diff {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ degree_at_least_ideal 1)
    (hy : y ∈ degree_at_least_ideal 1) (hxy : x - y ∈ degree_at_least_ideal n) (e : ℕ) :
    x ^ e - y ^ e ∈ degree_at_least_ideal (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact degree_at_least_mul_approx (α := e) (β := 1) hx (degree_at_least_pow hy e) ih (by simpa using hxy)

private theorem prod_pow_in_ideal_bound {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ degree_at_least_ideal 1)
    (boolean_component_weight : ∀ i, v i ∈ degree_at_least_ideal 1) (huv : ∀ i, u i - v i ∈ degree_at_least_ideal n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ degree_at_least_ideal (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ degree_at_least_ideal (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using mem_degree_at_least_zero 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨degree_at_least_mul (degree_at_least_pow (hu i) _) ih.1,
      degree_at_least_mul_approx ih.1 (degree_at_least_pow (boolean_component_weight i) _) (degree_at_least_pow_diff (hu i) (boolean_component_weight i) (huv i) _)
        ih.2⟩

private theorem aeval_expand_sum_witt_vector_valuation_filtration_3 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem aeval_preserves_ideal {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ degree_at_least_ideal 1)
    {p : MvPolynomial ι A} (hp : p ∈ degree_at_least_ideal k) : aeval u p ∈ degree_at_least_ideal k := by
  rw [aeval_expand_sum_witt_vector_valuation_filtration_3]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (prod_pow_in_ideal_bound (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact degree_at_least_anti_mono (hp a ha) this

private theorem aeval_difference_ideal_bound {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ degree_at_least_ideal 1) (boolean_component_weight : ∀ i, v i ∈ degree_at_least_ideal 1) (huv : ∀ i, u i - v i ∈ degree_at_least_ideal n)
    {p : MvPolynomial ι A} (hp : p ∈ degree_at_least_ideal k) :
    aeval u p - aeval v p ∈ degree_at_least_ideal (n + k - 1) := by
  rw [aeval_expand_sum_witt_vector_valuation_filtration_3, aeval_expand_sum_witt_vector_valuation_filtration_3, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (degree_at_least_anti_mono ?_ (prod_pow_in_ideal_bound hu boolean_component_weight huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem aeval_composition_law_directional_derivative_aeval (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def matrix_linear_apply (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem matrix_linear_apply_mul (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    matrix_linear_apply M (matrix_linear_apply N y) i = matrix_linear_apply (M * N) y i := by
  simp only [matrix_linear_apply, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem matrix_linear_apply_one [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    matrix_linear_apply 1 y i = y i := by
  simp [matrix_linear_apply, Matrix.one_apply]

private theorem matrix_linear_apply_sub (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    matrix_linear_apply M y i - matrix_linear_apply M z i = matrix_linear_apply M (fun j => y j - z j) i := by
  simp [matrix_linear_apply, mul_sub, Finset.sum_sub_distrib]

private theorem matrix_linear_apply_mem_ideal {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : matrix_linear_apply M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem aeval_matrix_linear_apply_X (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (matrix_linear_apply M X i) = matrix_linear_apply M g i := by
  simp [matrix_linear_apply, algebraMap_eq]

private theorem matrix_linear_apply_X_coeff_single (M : Matrix ι ι A) (i j : ι) :
    (matrix_linear_apply M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [matrix_linear_apply, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem matrix_linear_apply_X_coeff_degree (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (matrix_linear_apply M X i).coeff a = 0 := by
  classical
  simp only [matrix_linear_apply, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def linear_part_matrix_witt_vector_valuation_filtration_3 (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def higher_order_remainder (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - matrix_linear_apply (linear_part_matrix_witt_vector_valuation_filtration_3 h) X i

private theorem linear_plus_higher_order_decomposition (h : ι → MvPolynomial ι A) (i : ι) :
    h i = matrix_linear_apply (linear_part_matrix_witt_vector_valuation_filtration_3 h) X i + higher_order_remainder h i := by
  simp [higher_order_remainder]

private theorem coeff_zero_of_h_implies_membership {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    higher_order_remainder h i ∈ degree_at_least_ideal 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [higher_order_remainder, coeff_sub, h0, matrix_linear_apply_X_coeff_degree _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [higher_order_remainder, coeff_sub, matrix_linear_apply_X_coeff_single, linear_part_matrix_witt_vector_valuation_filtration_3, Matrix.of_apply, sub_self]

end Matrix

private def filtered_degree_condition (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ degree_at_least_ideal k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem arith_split_degree_sum {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have eval_rename_sum_inr_eq_aeval_map : 3 * c * d = 3 * (c * d) := by ring
  have bounded_rational_projection_from_linear_map : 2 * c * k = 2 * (c * k) := by ring
  have bounded_height_and_index_main_implication : 3 * c * e = 3 * (c * e) := by ring
  have nonzero_weight_existence_main_implication_chains_2 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2]
  omega

private theorem arith_bound_with_degree {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem step_equals_read {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem filtered_degree_condition.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : filtered_degree_condition Φ c k f)
    (hg : filtered_degree_condition Φ c l g) : filtered_degree_condition Φ c (k + l) (f * g) := by
  refine ⟨degree_at_least_mul hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← arith_split_degree_sum (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem filtered_degree_condition.approx_prod {u : ι → MvPolynomial ι A}
    (hu : ∀ i, filtered_degree_condition Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    filtered_degree_condition Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have house_one_le_one_house_function_and_theta_polynomials : filtered_degree_condition Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨mem_degree_at_least_zero 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have house_pow_le_pow_house : ∀ i n, filtered_degree_condition Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
    | succ n ih => rw [pow_succ]; exact filtered_degree_condition.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using house_one_le_one_house_function_and_theta_polynomials
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact filtered_degree_condition.mul hmul (house_pow_le_pow_house i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem coeff_in_phi_c (j : ι) (b : ι →₀ ℕ) : (higher_order_remainder h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (higher_order_remainder h j).support
  · have := coeff_zero_of_h_implies_membership h0 j b hb
    rw [higher_order_remainder, coeff_sub, matrix_linear_apply_X_coeff_degree _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem coeff_diff_in_phi {g : ι → MvPolynomial ι A}
    (hg : ∀ i, filtered_degree_condition Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (higher_order_remainder h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [aeval_expand_sum_witt_vector_valuation_filtration_3, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := coeff_zero_of_h_implies_membership h0 j b hb
    have hP := filtered_degree_condition.approx_prod h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (arith_bound_with_degree hb2 (hP.1 a ha))
        (hmul _ _ _ _ (coeff_in_phi_c h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def matrix_linear_map_witt_vector_valuation_filtration_3 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  matrix_linear_apply B (fun j => X j - aeval g (higher_order_remainder h j)) i

include hmono h1 h0 hc in
private theorem matrix_map_preserves_condition {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, filtered_degree_condition Φ c 1 (g i)) (i : ι) :
    filtered_degree_condition Φ c 1 (matrix_linear_map_witt_vector_valuation_filtration_3 h B g i) := by
  have add_order_eq_n : matrix_linear_map_witt_vector_valuation_filtration_3 h B g i ∈ degree_at_least_ideal 1 :=
    matrix_linear_apply_mem_ideal B (fun j => sub_mem (variable_mem_degree_at_least_one j) (degree_at_least_anti_mono (by norm_num)
      (aeval_preserves_ideal (fun l => (hg l).1) (coeff_zero_of_h_implies_membership h0 j)))) i
  refine ⟨add_order_eq_n, fun a => ?_⟩
  by_cases ha : a ∈ (matrix_linear_map_witt_vector_valuation_filtration_3 h B g i).support
  · have hd := add_order_eq_n a ha
    rw [matrix_linear_map_witt_vector_valuation_filtration_3, matrix_linear_apply, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (step_equals_read hd)
      (hmul _ _ _ _ (hB i j) (coeff_diff_in_phi hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem iterate_matrix_map_properties {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, filtered_degree_condition Φ c 1 ((matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n] 0 i)) ∧
      ∀ i, (matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n + 1] 0 i - (matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n] 0 i ∈ degree_at_least_ideal (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, filtered_degree_condition Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (matrix_map_preserves_condition hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n + 1] 0 = matrix_linear_map_witt_vector_valuation_filtration_3 h B ((matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := matrix_map_preserves_condition hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [matrix_linear_map_witt_vector_valuation_filtration_3, matrix_linear_map_witt_vector_valuation_filtration_3, matrix_linear_apply_sub]
    refine matrix_linear_apply_mem_ideal B (fun j => ?_) i
    have := aeval_difference_ideal_bound (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (coeff_zero_of_h_implies_membership h0 j)
    have e : X j - aeval (matrix_linear_map_witt_vector_valuation_filtration_3 h B s) (higher_order_remainder h j) - (X j - aeval s (higher_order_remainder h j)) =
        -(aeval (matrix_linear_map_witt_vector_valuation_filtration_3 h B s) (higher_order_remainder h j) - aeval s (higher_order_remainder h j)) := by ring
    rw [e]
    exact neg_mem (degree_at_least_anti_mono (by omega) this)

end Bounds

private theorem existence_of_inverse_polynomials [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (h_alg_indep_basis : B * linear_part_matrix_witt_vector_valuation_filtration_3 h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, filtered_degree_condition Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ degree_at_least_ideal (t + 1)) ∧
      ∀ i, g i - matrix_linear_apply B X i ∈ degree_at_least_ideal 2 := by
  have h_log_le_2 : linear_part_matrix_witt_vector_valuation_filtration_3 h * B = 1 := mul_eq_one_comm.1 h_alg_indep_basis
  obtain ⟨hbs, hdiff⟩ := iterate_matrix_map_properties hmono h1 hmul h0 hc hB t
  refine ⟨(matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[t + 1] 0, (iterate_matrix_map_properties hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (matrix_linear_map_witt_vector_valuation_filtration_3 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := matrix_map_preserves_condition hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h_linear_map_2 : matrix_linear_apply (linear_part_matrix_witt_vector_valuation_filtration_3 h) (matrix_linear_map_witt_vector_valuation_filtration_3 h B s) i = X i - aeval s (higher_order_remainder h i) := by
      rw [show matrix_linear_map_witt_vector_valuation_filtration_3 h B s = matrix_linear_apply B (fun j => X j - aeval s (higher_order_remainder h j)) from rfl,
        matrix_linear_apply_mul, h_log_le_2, matrix_linear_apply_one]
    rw [linear_plus_higher_order_decomposition h i, map_add, aeval_matrix_linear_apply_X, h_linear_map_2]
    have := aeval_difference_ideal_bound (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (coeff_zero_of_h_implies_membership h0 i)
    have e : X i - aeval s (higher_order_remainder h i) + aeval (matrix_linear_map_witt_vector_valuation_filtration_3 h B s) (higher_order_remainder h i) - X i =
        aeval (matrix_linear_map_witt_vector_valuation_filtration_3 h B s) (higher_order_remainder h i) - aeval s (higher_order_remainder h i) := by ring
    rw [e]
    exact degree_at_least_anti_mono (by omega) this
  · rw [matrix_linear_map_witt_vector_valuation_filtration_3, matrix_linear_apply_sub]
    refine matrix_linear_apply_mem_ideal B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aeval_preserves_ideal (fun l => (hbs l).1) (coeff_zero_of_h_implies_membership h0 j))

theorem formal_inverse_function_existence_main : implicit_function_invertibility := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB h_alg_indep_basis
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have h_mul_eq_one : B * linear_part_matrix_witt_vector_valuation_filtration_3 h = 1 := h_alg_indep_basis
  obtain ⟨g, hgb, h_log_height_bound_7, inverse_poly_exists⟩ := existence_of_inverse_polynomials Φ c t h B hmono h1 hmul h0 hc hB h_mul_eq_one
  have h_linear_part : linear_part_matrix_witt_vector_valuation_filtration_3 g = B := by
    ext i j
    have := coeff_zero_below_degree_bound (inverse_poly_exists i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, matrix_linear_apply_X_coeff_single, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeff_zero_below_degree_bound (hgb i).1 (by simp)
  obtain ⟨k, diophantine_approximation_property_holds_integral_extension_auto, hgk, -⟩ := existence_of_inverse_polynomials (fun _ => (⊤ : AddSubgroup A)) 0 t g (linear_part_matrix_witt_vector_valuation_filtration_3 h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [h_linear_part]; exact mul_eq_one_comm.1 h_mul_eq_one)
  have hg1 : ∀ i, g i ∈ degree_at_least_ideal 1 := fun i => (hgb i).1
  have from_membership : ∀ i, k i ∈ degree_at_least_ideal 1 := fun i => (diophantine_approximation_property_holds_integral_extension_auto i).1
  have norm_le_one_2 : ∀ i, h i ∈ degree_at_least_ideal 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ degree_at_least_ideal (t + 1) := by
    intro i
    have aeval_in_ideal : ∀ j, aeval k (g j) ∈ degree_at_least_ideal 1 := fun j => aeval_preserves_ideal from_membership (hg1 j)
    have e1 := aeval_difference_ideal_bound aeval_in_ideal variable_mem_degree_at_least_one hgk (norm_le_one_2 i)
    rw [aeval_X_left_apply, ← aeval_composition_law_directional_derivative_aeval] at e1
    have e2 := aeval_preserves_ideal from_membership (h_log_height_bound_7 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => h_log_height_bound_7 i a ha, fun a ha => ?_⟩⟩
  have eval_rename_sum_inr_eq_aeval_map := aeval_difference_ideal_bound norm_le_one_2 from_membership hhk (hg1 i)
  have := add_mem eval_rename_sum_inr_eq_aeval_map (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ degree_at_least_ideal (t + 1)) a ha

end bounded_height_framework.witt_vector_valuation_filtration

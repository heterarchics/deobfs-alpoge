import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace value_group_mk_and_polynomial_valuation

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma gamma_mk_ne_zero (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma real_part_mk (r : ℝ) (k : ℤ) : log_cubed_bound (mk r k) = r := by
  simp [log_cubed_bound, mk]

lemma int_part_mk (r : ℝ) (k : ℤ) : valuation_int_part (mk r k) = -k := by
  simp [valuation_int_part, mk]


lemma eq_mk_of_ne_zero {γ : Γ} (h : γ ≠ 0) : γ = mk (log_cubed_bound γ) (-valuation_int_part γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma gamma_mk_mul_gamma_ordered_group_construction (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation : mk 0 0 = 1 := rfl

lemma one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by rw [← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, int_part_mk]; rfl

lemma log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by rw [← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, real_part_mk]

lemma mk_le_mk_iff_gamma_order_cross_ratio (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, gamma_mk_mul_gamma_ordered_group_construction, int_part_mk, int_part_mk, int_part_mk]; ring

lemma first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, gamma_mk_mul_gamma_ordered_group_construction, real_part_mk, real_part_mk, real_part_mk]

lemma residue_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma valuation_pow_gamma_ordered_group_construction {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma log_valuation_inv {a : Γ} (ha : a ≠ 0) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  have h := second_component_multiplicative (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [one_valuation_int_part_algebraic_laws] at h
  omega

lemma le_one_iff_when_fst_zero {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a = 0) : a ≤ 1 ↔ 0 ≤ valuation_int_part a := by
  have e := eq_mk_of_ne_zero ha
  rw [hl] at e
  rw [e, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, mk_le_mk_iff_gamma_order_cross_ratio, int_part_mk]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma lt_one_iff_log_val_pos {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a = 0) : a < 1 ↔ 0 < valuation_int_part a := by
  have e := eq_mk_of_ne_zero ha
  rw [hl] at e
  rw [← not_le, e, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, mk_le_mk_iff_gamma_order_cross_ratio, int_part_mk]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma valuation_neg_group_hom_implies_lt_one {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a < 0) : a < 1 := by
  have e := eq_mk_of_ne_zero ha
  rw [← not_le, e, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, mk_le_mk_iff_gamma_order_cross_ratio]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma neg_valuation_below_one {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : valuation_int_part a = 0) : log_cubed_bound a < 0 := by
  have e := eq_mk_of_ne_zero ha
  rw [ho] at e
  rw [e, ← mk_zero_zero_eq_one_value_group_mk_and_polynomial_valuation, ← not_le, mk_le_mk_iff_gamma_order_cross_ratio] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma valuation_unit_implies_one {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a = 0) (ho : valuation_int_part a = 0) : a = 1 := by
  rw [eq_mk_of_ne_zero ha, hl, ho]; rfl

end value_group_mk_and_polynomial_valuation

namespace value_group_mk_and_polynomial_valuation
variable {K : Type} [Field K]

lemma valuation_embedding_unit {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  valuation_unit_implies_one (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (boolean_component_weight.1 _) (boolean_component_weight.2 c)

lemma trivial_val_on_monomial {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, valuation_embedding_unit boolean_component_weight hc, one_mul]

lemma trivial_val_polynomial_bound {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivial_val_on_monomial boolean_component_weight hc]; exact pow_le_one' hX n

lemma trivial_val_polynomial_nonvanishing {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact valuation_embedding_unit boolean_component_weight hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (trivial_val_polynomial_bound boolean_component_weight hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma alg_closed_root_near_val [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra kernel_nonzero_3
  push Not at kernel_nonzero_3
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    valuation_embedding_unit boolean_component_weight (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact kernel_nonzero_3 b ((mem_roots hp).1 hb)

lemma gauss_val_polynomial_bound {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [trivial_val_on_monomial boolean_component_weight hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma gauss_val_polynomial_exact {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := trivial_val_on_monomial boolean_component_weight (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (gauss_val_polynomial_bound boolean_component_weight hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma valuation_degree_formula_value_group_mk_and_polynomial_valuation {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : valuation_int_part (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * valuation_int_part (v RatFunc.X) := by
  rw [gauss_val_polynomial_exact boolean_component_weight hX hp, residue_pow (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma derivation_X_image (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma derivation_quotient_rule_value_group_mk_and_polynomial_valuation {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma wronskian_degree_bound_value_group_mk_and_polynomial_valuation (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end value_group_mk_and_polynomial_valuation

namespace value_group_mk_and_polynomial_valuation
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma derivation_valuation_bound_value_group_mk_and_polynomial_valuation (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (boolean_component_weight : theory_with_continuous_lub K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ valuation_int_part (v g) → 2 * -valuation_int_part (v RatFunc.X) ≤ valuation_int_part (v (D g))) ∧
      -valuation_int_part (v RatFunc.X) ≤ valuation_int_part (v (D g)) - valuation_int_part (v g) := by
  have h_log_height_nonneg_3 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : valuation_int_part (v RatFunc.X) < 0 := by
    have := mt (le_one_iff_when_fst_zero h_log_height_nonneg_3 (boolean_component_weight.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have h_pow_bound_2 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have h_valuation_bound_7 := derivation_quotient_rule_value_group_mk_and_polynomial_valuation D (a := algebraMap K[X] (RatFunc K) p) h_pow_bound_2
  rw [derivation_X_image D hD, derivation_X_image D hD, ← map_mul, ← map_mul, ← map_sub] at h_valuation_bound_7
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_valuation_bound_7
    exact hg ((mul_eq_zero.1 h_valuation_bound_7).resolve_right (pow_ne_zero _ h_pow_bound_2))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have h_d_ne_zero_2 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have h_val_pos : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 h_pow_bound_2
  have e1 := congrArg (fun z => valuation_int_part (v z)) h_valuation_bound_7
  simp only [map_mul, map_pow] at e1
  rw [second_component_multiplicative h_d_ne_zero_2 (pow_ne_zero _ h_val_pos), residue_pow h_val_pos, valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX hq, valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX hr0] at e1
  have injective_power_product : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) h_pow_bound_2)
  have e2 : valuation_int_part (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      valuation_int_part (v (algebraMap K[X] (RatFunc K) q)) = valuation_int_part (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← second_component_multiplicative injective_power_product h_val_pos, ← map_mul, div_mul_cancel₀ _ h_pow_bound_2]
  rw [valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX hq, valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := wronskian_degree_bound_value_group_mk_and_polynomial_valuation p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := valuation_int_part (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have total_coeff_degree : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left total_coeff_degree hp hlc)
        have h2 := wronskian_degree_bound_value_group_mk_and_polynomial_valuation p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma coprime_quadruple_derivative_nonzero [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (kernel_nonzero_3 i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have h_j_eq_comp : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have h_coset_prop : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (kernel_nonzero_3 j)
  have e := derivation_quotient_rule_value_group_mk_and_polynomial_valuation D (a := algebraMap K[X] (RatFunc K) (u i0)) h_coset_prop
  rw [h0, zero_mul, derivation_X_image D hD, derivation_X_image D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (kernel_nonzero_3 i0)).2 hb
  obtain ⟨s, hs, theorem_aux⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (kernel_nonzero_3 i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have bounded_rational_projection_from_linear_map : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 bounded_rational_projection_from_linear_map with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have quadratic_form_bound_by_rank : s.eval b ≠ 0 := fun h' => theorem_aux (dvd_iff_isRoot.2 h')
    have from_membership : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero h_j_eq_comp (mul_ne_zero from_membership quadratic_form_bound_by_rank) this

end value_group_mk_and_polynomial_valuation

namespace value_group_mk_and_polynomial_valuation

lemma finite_set_construction_valuation_residue_and_edge_descent {F : Type} [Field F] (N : ℕ) (L : List F) : (bounded_integer_span_derivation_valuation_complex N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma unit_graph_submodule {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : derivation_valuation_complex.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', coroot_commutes_with_other_e⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ coroot_commutes_with_other_e
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, approximation_bound_transfer, hsum⟩ := h1 x
    have rational_in_zmultiples_implies_zero : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (approximation_bound_transfer d)
    have := single_le_finsum d hfin rational_in_zmultiples_implies_zero
    have := hnn d
    have := approximation_bound_transfer d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have cubic_diophantine_bound_for_helper_fn : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (cubic_diophantine_bound_for_helper_fn _ (C.conn x0)) d0) h4.ne'

end value_group_mk_and_polynomial_valuation

namespace value_group_mk_and_polynomial_valuation
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma valuation_sum_bound_value_group_mk_and_polynomial_valuation (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (h_param_9 : choice_nonneg_extended) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (total_coeff_degree : ∃ i, (u i).natDegree = d)
    (h_deriv_degree_le : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (log_height_division_bound : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (boolean_component_weight : theory_with_continuous_lub K v)
    (h_etale_chart : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → n ≤ valuation_int_part (v (D g))) ∧ n - 1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ bounded_height_framework.valuation_dichotomy_main.closure_set D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * valuation_int_part (w (algebraMap K[X] (RatFunc K) m)) ∧
      (valuation_int_part (v RatFunc.X) < 0 →
        0 < valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * valuation_int_part (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have h_tendsto : ∀ g ∈ bounded_height_framework.valuation_dichotomy_main.closure_set D δ U, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have h_log_height_nonneg_3 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (kernel_nonzero_3 i))
  have norm_bound_2 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : valuation_int_part (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, le_one_iff_when_fst_zero h_log_height_nonneg_3 (boolean_component_weight.1 _)]; omega
    set k := -valuation_int_part (v RatFunc.X) with hk
    have transition_matrix_existence : 0 < k := by omega
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := total_coeff_degree
    have hnA : norm_sup v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [gauss_val_polynomial_exact boolean_component_weight hX1 (kernel_nonzero_3 i)]
        apply pow_le_pow_right₀ hX1.le
        rcases h_deriv_degree_le i with h | h <;> omega
      · rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ← gauss_val_polynomial_exact boolean_component_weight hX1 (kernel_nonzero_3 i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have add_order_eq_n : ∀ i, to_fin_conversion v U i = 0 ∨ k * t ≤ to_fin_conversion v U i := by
      intro i
      have e : to_fin_conversion v U i = k * (d - (u i).natDegree) := by
        simp only [to_fin_conversion]
        rw [hnA, residue_pow h_log_height_nonneg_3, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX1 (kernel_nonzero_3 i), hk]
        ring
      rw [e]
      rcases h_deriv_degree_le i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ transition_matrix_existence.le
        omega
    have hE := h_param_9 K (RatFunc K) D U h_solution_exists w δ v (2 * k) k (k * t) boolean_component_weight transition_matrix_existence.le
      (mul_nonneg transition_matrix_existence.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := derivation_valuation_bound_value_group_mk_and_polynomial_valuation D hD boolean_component_weight hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ add_order_eq_n h_tendsto
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : valuation_int_part (v M) = -(k * m.natDegree) := by
      rw [hM, valuation_degree_formula_value_group_mk_and_polynomial_valuation boolean_component_weight hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 transition_matrix_existence.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (le_one_iff_when_fst_zero h_log_height_nonneg_3 (boolean_component_weight.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ valuation_int_part (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (le_one_iff_when_fst_zero (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (boolean_component_weight.1 _)).1
        (trivial_val_polynomial_bound boolean_component_weight hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := alg_closed_root_near_val boolean_component_weight (kernel_nonzero_3 i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, trivial_val_polynomial_nonvanishing boolean_component_weight hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (trivial_val_polynomial_bound boolean_component_weight hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : norm_sup v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => trivial_val_polynomial_bound boolean_component_weight hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := valuation_int_part (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have add_order_eq_n : ∀ i, to_fin_conversion v U i = 0 ∨ max (7 - μ) 0 ≤ to_fin_conversion v U i := by
      intro i
      have e : to_fin_conversion v U i = valuation_int_part (v (U i)) := by simp only [to_fin_conversion, hnA, one_valuation_int_part_algebraic_laws, sub_zero]
      rw [e]
      have h0 := hpos (u i) (kernel_nonzero_3 i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have h_valuation_bound_10 : v (U i) < 1 := (lt_one_iff_log_val_pos (hvU i) (boolean_component_weight.1 _)).2 h
        obtain ⟨b, corollary_Q, hb⟩ := alg_closed_root_near_val boolean_component_weight (kernel_nonzero_3 i) h_valuation_bound_10
        obtain ⟨s, hs⟩ := log_height_division_bound i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 corollary_Q)
        have hs0 : s ≠ 0 := by rintro rfl; simp [kernel_nonzero_3 i, hm] at hs
        have h_witness_32 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [h_witness_32]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (lt_one_iff_log_val_pos hb1 (boolean_component_weight.1 _)).1 hb
        have e2 := congrArg (fun z => valuation_int_part (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← h_witness_32] at e2
        rw [second_component_multiplicative (hvU i) norm_bound_2, second_component_multiplicative (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), residue_pow hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have ratio_bilinear_derivation_difference : valuation_int_part (v (U i)) + μ = 7 * valuation_int_part (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          valuation_int_part (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < valuation_int_part (v (U i)) := h
        omega
    have hE := h_param_9 K (RatFunc K) D U h_solution_exists w δ v n 1 (max (7 - μ) 0) boolean_component_weight zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using h_etale_chart g hg) hδ add_order_eq_n h_tendsto
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end value_group_mk_and_polynomial_valuation

theorem value_group_mk_and_polynomial_valuation : implication_to_padic_alg_cl := by
  intro h_theta_diff h_bilinear_bound_2 hG
  obtain ⟨⟨⟨root_height_eq, -, -, -⟩, -, h_intro_26, -, -, -⟩, -, -, -, -, h_nested_component, h_indep_pair_5, h_param_9, -, h_param_6⟩ :=
    hG
  intro u m d r hsum kernel_nonzero_3 hoff hcop hd total_coeff_degree h_deriv_degree_le hm log_height_division_bound
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := h_theta_diff 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (kernel_nonzero_3 i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := total_coeff_degree
      exact value_group_mk_and_polynomial_valuation.coprime_quadruple_derivative_nonzero D hDX u kernel_nonzero_3 hcop (i0 := i0) (kernel_preservation_bounded_height_polynomials_and_eigenform_exi ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := bounded_height_framework.valuation_dichotomy_main.le_base U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => bounded_height_framework.valuation_dichotomy_main.closure_set D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun nat_log_eval : Fin 4 × Fin 4 => U nat_log_eval.1 + U nat_log_eval.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have h_support_finite_2 : ∀ δ, (T δ).Finite := fun δ =>
    (value_group_mk_and_polynomial_valuation.finite_set_construction_valuation_residue_and_edge_descent _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf h_support_finite_2
  have h2 : ∀ x, (C.S x).base_valuation 2 < 1 := fun x => by simpa using (C.S x).small
  have h_derivation_kernel : ∀ x generator_difference, (C.S x).w generator_difference 2 < 1 := by
    intro x generator_difference
    have h0 : (C.S x).base_valuation 2 ≠ 0 := ((C.S x).base_valuation).ne_zero_iff.2 two_ne_zero
    have moller_character_formula : (C.S x).w generator_difference 2 ≠ 0 := ((C.S x).w generator_difference).ne_zero_iff.2 two_ne_zero
    exact value_group_mk_and_polynomial_valuation.valuation_neg_group_hom_implies_lt_one moller_character_formula
      (by rw [(C.S x).size generator_difference 2]; exact value_group_mk_and_polynomial_valuation.neg_valuation_below_one h0 (h2 x) ((C.S x).valuation_int_zero 2))
  have h_nonzero_points_sum : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t) ∧ q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧
        ∀ generator_difference, q_add_mul_structure ((C.S x).w generator_difference) ((C.S x).δ generator_difference) (q generator_difference) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := h_bilinear_bound_2 (PadicAlgCl 2) D (C.S x) hDX (hdisc.bounded_degree_polynomial_representation_height_integrality_etal x)
    obtain ⟨q0, zero_character_bounded_denominator⟩ := root_height_eq (PadicAlgCl 2) _ D U h_solution_exists _ _ t (h2 x) (C.S x).alpha_idempotent_on_projection ht.1
    have hq : ∀ generator_difference, ∃ q, q_add_mul_structure ((C.S x).w generator_difference) ((C.S x).δ generator_difference) q := fun generator_difference => by
      obtain ⟨t', ht'⟩ := hdir generator_difference
      exact root_height_eq (PadicAlgCl 2) _ D U h_solution_exists _ _ t' (h_derivation_kernel x generator_difference) ((C.S x).ap generator_difference) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, zero_character_bounded_denominator, hq⟩
  choose q0 q zero_char_bound zero_character_bounded_denominator hq using h_nonzero_points_sum
  have hcont := fun x =>
    h_intro_26 (PadicAlgCl 2) _ D U h_solution_exists (C.S x) (q0 x) (q x) (zero_char_bound x) (zero_character_bounded_denominator x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * valuation_int_part ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    log_cubed_bound (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S x).base_valuation (C.S x).δ0 U) + 14 * log_cubed_bound ((C.S x).base_valuation M)
  have hL : ∀ x generator_difference, L x = log_cubed_bound (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S x).w generator_difference) ((C.S x).δ generator_difference) U) +
      14 * log_cubed_bound ((C.S x).w generator_difference M) := by
    intro x generator_difference; simp only [L]; rw [hcont x generator_difference, (C.S x).size generator_difference M]
  have h_log_bound_5 : ∀ x generator_difference (n : ℤ), 0 ≤ n → (C.S x).punctured_disk_root_topology (T ((C.S x).δ generator_difference)) n generator_difference →
      0 ≤ s ⟨x, generator_difference⟩ ∧ (n = 2 → 0 < s ⟨x, generator_difference⟩) := by
    rintro x generator_difference n hn ⟨v, hlg, hc, h_etale_chart, hδ, h_moller_condition⟩
    have hb := value_group_mk_and_polynomial_valuation.valuation_sum_bound_value_group_mk_and_polynomial_valuation D hDX h_param_9 u m d r h_solution_exists kernel_nonzero_3 hcop total_coeff_degree h_deriv_degree_le hm log_height_division_bound hlt
      ((C.S x).w generator_difference) ((C.S x).δ generator_difference) v n hn ⟨hlg, hc⟩ h_etale_chart hδ h_moller_condition
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (h_etale_chart RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, value_group_mk_and_polynomial_valuation.one_valuation_int_part_algebraic_laws, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ generator_difference, s ⟨x, generator_difference⟩ ≤ f generator_difference) ∧
      ∑ᶠ generator_difference, f generator_difference ≤ 0 := by
    intro x
    obtain ⟨f, hf, approximation_bound_transfer, hsum'⟩ :=
      h_nested_component (PadicAlgCl 2) _ D U h_solution_exists (C.S x) (q0 x) (q x) (zero_char_bound x) (zero_character_bounded_denominator x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun generator_difference => 14 * valuation_int_part ((C.S x).w generator_difference M)).Finite :=
      hfin.subset (fun generator_difference iterated_deriv_eq => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at iterated_deriv_eq; exact iterated_deriv_eq.2)
    refine ⟨fun generator_difference => f generator_difference + 14 * valuation_int_part ((C.S x).w generator_difference M), ?_, fun generator_difference => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro generator_difference iterated_deriv_eq
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at iterated_deriv_eq
    · have := approximation_bound_transfer generator_difference
      simp only [ratio_mod_p] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun generator_difference => valuation_int_part ((C.S x).w generator_difference M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, h_cutoff_estimate, r_expression, h_g_exists_2⟩ := (h_param_6 (PadicAlgCl 2) _ D U h_solution_exists ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl h_cutoff_estimate)
    obtain ⟨-, height_2_decomposition, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, h_g_exists_2, r_expression, l1, height_2_decomposition]
    push_cast
    ring
  have h3 : ∀ x generator_difference, (¬ ∃ e', C.Edge ⟨x, generator_difference⟩ e') → 0 ≤ s ⟨x, generator_difference⟩ := by
    intro x generator_difference hne'
    rcases C.kinds x generator_difference with he | hfr | ⟨n, hn, lift_zeros_mod_nilpotent⟩
    · exact absurd he hne'
    · have h0 := (h_indep_pair_5 (PadicAlgCl 2) _ D U h_solution_exists (C.S x) (q0 x) (q x) (zero_char_bound x) (zero_character_bounded_denominator x) (hq x)
        generator_difference B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, valuation_compat⟩ := hfr
      have h_integral := hR M (Or.inr rfl)
      have a1 := (valuation_compat M h_integral.1).2.2
      have a2 := (valuation_compat _ h_integral.2).2.2
      have omega1_relation : (C.S x).w generator_difference M ≠ 0 :=
        ((C.S x).w generator_difference).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, value_group_mk_and_polynomial_valuation.log_valuation_inv omega1_relation] at a2
      simp only [ratio_mod_p] at h0
      simp only [s]
      omega
    · exact (h_log_bound_5 x generator_difference n hn lift_zeros_mod_nilpotent).1
  exact value_group_mk_and_polynomial_valuation.unit_graph_submodule C L s h1 h2' h3 (hdisc.up C.root)
    ((h_log_bound_5 _ _ 2 (by norm_num) hdisc.top).2 rfl)

end bounded_height_framework.valuation_dichotomy_main

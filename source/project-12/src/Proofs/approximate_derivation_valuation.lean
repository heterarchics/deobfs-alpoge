import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

namespace approximate_derivation_valuation_extension

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem gamma_mk_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem gamma_mk_mul_gamma_ordered_group_construction (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem gamma_mk_le_iff_gamma_ordered_group_construction {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem eq_mk_of_ne_zero {γ : Γ} (h : γ ≠ 0) : γ = mk (log_cubed_bound γ) (-valuation_int_part γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, log_cubed_bound, valuation_int_part]

theorem extend_family_with_omega {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : approximation_sequence p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : approximation_sequence p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp

end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem valuation_on_algebraic_closure (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [eq_mk_of_ne_zero h0, hn, hr, neg_zero]

theorem valuation_p_bound (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have uniformizer_prop : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [uniformizer_prop, valuation_on_algebraic_closure v hr hn hx, valuation_on_algebraic_closure v hr hn hp0, valuation_on_algebraic_closure v hr hn ht, gamma_mk_mul_gamma_ordered_group_construction, gamma_mk_le_iff_gamma_ordered_group_construction]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem integral_convergence_criterion (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : approximation_sequence p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (norm_nonneg_z : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, approximation_sequence p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
      ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
  classical
  let δ : F → F := fun g => if hg : ∃ t, algebraMap (PadicAlgCl p) F t = g then
      algebraMap _ F (hg.choose * l hg.choose)
    else if g = z - algebraMap _ F a then 0 else δ' g
  have hcst : ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
    intro t
    have hg : ∃ s, algebraMap (PadicAlgCl p) F s = algebraMap _ F t := ⟨t, rfl⟩
    have hs : hg.choose = t := (algebraMap (PadicAlgCl p) F).injective hg.choose_spec
    simp [δ]
  have hnot : ¬ ∃ t, algebraMap (PadicAlgCl p) F t = z - algebraMap _ F a := by
    rintro ⟨t, ht⟩
    apply hz
    have : z = algebraMap (PadicAlgCl p) F (t + a) := by
      rw [map_add, ht]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have h_extra_28 : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, extend_family_with_omega v δ δ' h ?_ ?_, h_extra_28, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [h_extra_28, zero_sub, Valuation.map_neg]
        exact norm_nonneg_z
      · simp [δ, hg, hg2]
  · have uniformizer_prop : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [uniformizer_prop, hcst, ← map_sub]
    rw [← uniformizer_prop]
    have := valuation_p_bound v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← uniformizer_prop] at this
    exact this

end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

abbrev padic_alg_cl_abbrev (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) : (padic_alg_cl_abbrev p)[X] := P.comp (X + C a)

def weighted_support_sup {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def near_logarithm_conditions (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖

def taylor_twist_by_linear_map {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) : (padic_alg_cl_abbrev p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem norm_add_le_max_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] (x y : padic_alg_cl_abbrev p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_le_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → padic_alg_cl_abbrev p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem taylor_add {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem taylor_sub {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem taylor_mul_2 {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem taylor_twist_coeff {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p)
    (P : (padic_alg_cl_abbrev p)[X]) (n : ℕ) :
    (ex b (taylor_twist_by_linear_map l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (taylor_twist_by_linear_map l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, taylor_twist_by_linear_map, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem taylor_twist_constant {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b c : padic_alg_cl_abbrev p) :
    taylor_twist_by_linear_map l b (C c) = C (c * l c) := by
  simp only [taylor_twist_by_linear_map, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem mk_mono_approximate_derivation_valuation_extension {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mk_mul_approximate_derivation_valuation_extension (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem taylor_weight_const {p : ℕ} [Fact p.Prime] (b c : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    weighted_support_sup b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [weighted_support_sup, ex, C_comp, Polynomial.support_C hc]

theorem taylor_weight_lower_bound_coeff {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ weighted_support_sup b true s k P := by
  unfold weighted_support_sup
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem taylor_weight_upper_bound {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    weighted_support_sup b true s k P ≤ T := by
  unfold weighted_support_sup
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem mk_mul_ineq_with_p {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : padic_alg_cl_abbrev p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mk_mul_approximate_derivation_valuation_extension, zero_add]
  apply mk_mono_approximate_derivation_valuation_extension
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem nonzero_of_norm_le_mul {p : ℕ} [Fact p.Prime] {e a : padic_alg_cl_abbrev p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem taylor_twist_sum_error_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) {ι : Type*}
    (s : Finset ι) (f : ι → padic_alg_cl_abbrev p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_le_approximate_derivation_valuation_extension s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem additive_error_bound_polynomial {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (A B : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup b true s k (taylor_twist_by_linear_map l b (A + B) - taylor_twist_by_linear_map l b A - taylor_twist_by_linear_map l b B) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * max (weighted_support_sup b true s k A) (weighted_support_sup b true s k B) := by
  refine taylor_weight_upper_bound b s k _ _ fun n hn => ?_
  have hc : (ex b (taylor_twist_by_linear_map l b (A + B) - taylor_twist_by_linear_map l b A - taylor_twist_by_linear_map l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [taylor_sub, coeff_sub, taylor_twist_coeff, taylor_add, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := nonzero_of_norm_le_mul hn hb
    refine (mk_mul_ineq_with_p s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((taylor_weight_lower_bound_coeff b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := nonzero_of_norm_le_mul hn hb
    refine (mk_mul_ineq_with_p s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((taylor_weight_lower_bound_coeff b s k A n hA).trans (le_max_left _ _)) _

theorem additive_error_bound_antidiagonal {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l)
    (a h : ℕ → padic_alg_cl_abbrev p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : padic_alg_cl_abbrev p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le ?_ ?_)
  · exact taylor_twist_sum_error_bound l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_le_approximate_derivation_valuation_extension S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem multiplicative_error_bound_polynomial {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (A H : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup b true s k (taylor_twist_by_linear_map l b (A * H) - A * taylor_twist_by_linear_map l b H - taylor_twist_by_linear_map l b A * H) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * (weighted_support_sup b true s k A * weighted_support_sup b true s k H) := by
  refine taylor_weight_upper_bound b s k _ _ fun n hn => ?_
  have hc : (ex b (taylor_twist_by_linear_map l b (A * H) - A * taylor_twist_by_linear_map l b H - taylor_twist_by_linear_map l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [taylor_sub, coeff_sub, taylor_twist_coeff, taylor_mul_2, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := additive_error_bound_antidiagonal l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_subgroup_le : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := nonzero_of_norm_le_mul hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_subgroup_le
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_subgroup_le
  refine (mk_mul_ineq_with_p s k n _ _ hn h_subgroup_le hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mk_mul_approximate_derivation_valuation_extension, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (taylor_weight_lower_bound_coeff b s k A _ hA) (taylor_weight_lower_bound_coeff b s k H _ hH)

end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem valuation_of_aeval_bound {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = weighted_support_sup a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ h_comp_eq_rho]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.iterated_derivation_evaluation a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold weighted_support_sup
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, valuation_on_algebraic_closure (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem valuation_of_p_bound {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, valuation_on_algebraic_closure _ (H.real a ρ) (H.norm a ρ) hp0]

def delta_zero_at_zero (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (taylor_twist_by_linear_map l a P)

theorem additive_error_bound_aeval {l : PadicAlgCl p → PadicAlgCl p} (hl : log_approximation_properties p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (delta_zero_at_zero l a z (A + B) - delta_zero_at_zero l a z A - delta_zero_at_zero l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : delta_zero_at_zero l a z (A + B) - delta_zero_at_zero l a z A - delta_zero_at_zero l a z B =
      aeval z (taylor_twist_by_linear_map l a (A + B) - taylor_twist_by_linear_map l a A - taylor_twist_by_linear_map l a B) := by
    simp [delta_zero_at_zero, map_sub]
  rw [e, valuation_of_aeval_bound H hA, valuation_of_aeval_bound H hA, valuation_of_aeval_bound H hA, valuation_of_p_bound H a ρ]
  exact additive_error_bound_polynomial l hl a _ 0 A B

theorem multiplicative_error_bound_aeval {l : PadicAlgCl p → PadicAlgCl p} (hl : log_approximation_properties p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (delta_zero_at_zero l a z (A * B) - aeval z A * delta_zero_at_zero l a z B - delta_zero_at_zero l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : delta_zero_at_zero l a z (A * B) - aeval z A * delta_zero_at_zero l a z B - delta_zero_at_zero l a z A * aeval z B =
      aeval z (taylor_twist_by_linear_map l a (A * B) - A * taylor_twist_by_linear_map l a B - taylor_twist_by_linear_map l a A * B) := by
    simp [delta_zero_at_zero, map_sub, map_mul]
  rw [e, valuation_of_aeval_bound H hA, valuation_of_aeval_bound H hA, valuation_of_aeval_bound H hA, valuation_of_p_bound H a ρ]
  exact multiplicative_error_bound_polynomial l hl a _ 0 A B

theorem frobenius_lift_constant (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    delta_zero_at_zero l a z (C t) = algebraMap _ F (t * l t) := by
  simp [delta_zero_at_zero, taylor_twist_constant]

end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

abbrev ratfunc_over_padic_algcl (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem valuation_of_p_in_ratfunc {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) :
    w (p : ratfunc_over_padic_algcl p) = mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 := by
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ratfunc_over_padic_algcl p) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C (p : padic_alg_cl_abbrev p)) := by simp
  rw [e, hw, taylor_weight_const b _ s k hp]


def frobenius_lift_quotient_rule {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) : ratfunc_over_padic_algcl p :=
  (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b g.num) -
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b g.denom)) /
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ^ 2

def frobenius_lift_quotient_polynomials {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) : ratfunc_over_padic_algcl p :=
  (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b A) -
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b B)) /
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B ^ 2

theorem quotient_rule_consistency {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) :
    frobenius_lift_quotient_rule l b g = frobenius_lift_quotient_polynomials l b g.num g.denom := rfl

theorem valuation_division_inequality_approximate_derivation_valuation_extension {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem quotient_difference_identity_approximate_derivation_valuation_extension {F : Type*} [Field F] (x y h standard_derivative_on_ratfunc vanishing_on_invertible_R_matrices polynomial_hom_add_variable x_val y_val : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * x_val - x * h * y_val) / (y * h) ^ 2 - (y * standard_derivative_on_ratfunc - x * vanishing_on_invertible_R_matrices) / y ^ 2 =
      (x_val - x * polynomial_hom_add_variable - standard_derivative_on_ratfunc * h) / (y * h) - x * (y_val - y * polynomial_hom_add_variable - vanishing_on_invertible_R_matrices * h) / (y * (y * h)) := by
  field_simp
  ring

theorem valuation_approx_quotient_mul {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P)
    (X Y H : (padic_alg_cl_abbrev p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (frobenius_lift_quotient_polynomials l b (X * H) (Y * H) - frobenius_lift_quotient_polynomials l b X Y) ≤
      w (p : ratfunc_over_padic_algcl p) *
        w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y) := by
  have hY' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y ≠ 0 := by simpa using hY
  have h_apply_3 : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H ≠ 0 := by simpa using hH
  have hm := multiplicative_error_bound_polynomial l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold frobenius_lift_quotient_polynomials
  rw [map_mul, map_mul, quotient_difference_identity_approximate_derivation_valuation_extension _ _ _ _ _ _ _ _ hY' h_apply_3]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)
      _ _ ?_ (by field_simp)
    rw [valuation_of_p_in_ratfunc b s k w hw, map_mul]
    exact hm X H
  · refine valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X *
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) _ _ ?_ (by field_simp)
    rw [valuation_of_p_in_ratfunc b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X) * (mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 *
          (w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y) *
            w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem valuation_divide_by_common {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y derivation_pair_in_closure total_scale : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = derivation_pair_in_closure) (h2 : t2 / y = total_scale) :
    v (e / y) ≤ c * max (v derivation_pair_in_closure) (v total_scale) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (valuation_division_inequality_approximate_derivation_valuation_extension v c e t2 y total_scale h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (valuation_division_inequality_approximate_derivation_valuation_extension v c e t1 y derivation_pair_in_closure h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem valuation_approx_quotient {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) (A B : (padic_alg_cl_abbrev p)[X]) (hB : B ≠ 0) :
    w (frobenius_lift_quotient_polynomials l b A B -
        frobenius_lift_quotient_rule l b (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)) ≤
      w (p : ratfunc_over_padic_algcl p) *
        w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B ≠ 0 := by simpa using hB
  have h_nonneg_product_5 := RatFunc.num_div_denom
    (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)
  set g := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B with hg
  have hM' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hM
  have h_shift_degree_eq : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_nonneg_product_5
    exact h_nonneg_product_5.symm
  have e : frobenius_lift_quotient_polynomials l b A B - frobenius_lift_quotient_rule l b g =
      -(frobenius_lift_quotient_polynomials l b (A * g.denom) (B * g.denom) - frobenius_lift_quotient_polynomials l b A B) +
        (frobenius_lift_quotient_polynomials l b (g.num * B) (g.denom * B) - frobenius_lift_quotient_polynomials l b g.num g.denom) := by
    rw [quotient_rule_consistency, h_shift_degree_eq, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact valuation_approx_quotient_mul l hl b s k w hw A B g.denom hB hM
  · have := valuation_approx_quotient_mul l hl b s k w hw g.num g.denom B hM hB
    rwa [h_nonneg_product_5] at this

theorem algebraic_fraction_decomposition_approximate_derivation_valuation_extension {F : Type*} [Field F] (a tower_function_growth_tower_construction c e derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity derivation_lift_to_poly de singletons_iInf h_field_elem_2 w_fraction_term h_val_ext : F)
    (hb : tower_function_growth_tower_construction ≠ 0) (he : e ≠ 0) :
    ((tower_function_growth_tower_construction * e) * singletons_iInf - (a * e + c * tower_function_growth_tower_construction) * h_val_ext) / (tower_function_growth_tower_construction * e) ^ 2 - (tower_function_growth_tower_construction * derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden - a * fourier_transform_sum_b_identity) / tower_function_growth_tower_construction ^ 2 -
        (e * derivation_lift_to_poly - c * de) / e ^ 2 =
      (singletons_iInf - h_field_elem_2 - w_fraction_term) / (tower_function_growth_tower_construction * e) + (h_field_elem_2 - a * de - derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden * e) / (tower_function_growth_tower_construction * e) +
        (w_fraction_term - c * fourier_transform_sum_b_identity - derivation_lift_to_poly * tower_function_growth_tower_construction) / (tower_function_growth_tower_construction * e) -
        (a * e + c * tower_function_growth_tower_construction) * (h_val_ext - tower_function_growth_tower_construction * de - fourier_transform_sum_b_identity * e) / ((tower_function_growth_tower_construction * e) * (tower_function_growth_tower_construction * e)) := by
  field_simp
  ring

theorem algebraic_fraction_decomposition_product {F : Type*} [Field F] (a tower_function_growth_tower_construction c e derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity derivation_lift_to_poly de h_14 h_val_ext : F)
    (hb : tower_function_growth_tower_construction ≠ 0) (he : e ≠ 0) :
    ((tower_function_growth_tower_construction * e) * h_14 - (a * c) * h_val_ext) / (tower_function_growth_tower_construction * e) ^ 2 - a / tower_function_growth_tower_construction * ((e * derivation_lift_to_poly - c * de) / e ^ 2) -
        c / e * ((tower_function_growth_tower_construction * derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden - a * fourier_transform_sum_b_identity) / tower_function_growth_tower_construction ^ 2) =
      (h_14 - a * derivation_lift_to_poly - derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden * c) / (tower_function_growth_tower_construction * e) -
        (a * c) * (h_val_ext - tower_function_growth_tower_construction * de - fourier_transform_sum_b_identity * e) / ((tower_function_growth_tower_construction * e) * (tower_function_growth_tower_construction * e)) := by
  field_simp
  ring

theorem valuation_frobenius_Leibniz_error {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) (x : ratfunc_over_padic_algcl p) (X H : (padic_alg_cl_abbrev p)[X]) :
    w (x * (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (X * H)) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b H) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b X) * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) ≤
      w (p : ratfunc_over_padic_algcl p) *
        w (x * (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) := by
  have hm := multiplicative_error_bound_polynomial l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [valuation_of_p_in_ratfunc b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 *
        (w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X) *
          w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X)]
      exact mul_left_comm _ _ _

theorem valuation_frobenius_additive_error {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) (X H : (padic_alg_cl_abbrev p)[X]) :
    w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (X + H)) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b X) - algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b H)) ≤
      w (p : ratfunc_over_padic_algcl p) * max (w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X))
        (w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) := by
  have ha := additive_error_bound_polynomial l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [valuation_of_p_in_ratfunc b s k w hw]

theorem valuation_frobenius_additive {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) (g h : ratfunc_over_padic_algcl p) :
    w (frobenius_lift_quotient_rule l b (g + h) - frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l b h) ≤
      w (p : ratfunc_over_padic_algcl p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hB
  have h_k_exists : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := valuation_approx_quotient l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : frobenius_lift_quotient_rule l b (g + h) - frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l b h =
      -(frobenius_lift_quotient_polynomials l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - frobenius_lift_quotient_rule l b (g + h)) +
        (frobenius_lift_quotient_polynomials l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          frobenius_lift_quotient_polynomials l b g.num g.denom - frobenius_lift_quotient_polynomials l b h.num h.denom) := by
    rw [quotient_rule_consistency l b g, quotient_rule_consistency l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [frobenius_lift_quotient_polynomials]
  rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.denom h.denom,
    map_add (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.denom,
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) h.num g.denom,
    algebraic_fraction_decomposition_approximate_derivation_valuation_extension _ _ _ _ _ _ _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (g.num * h.denom)))
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (h.num * g.denom))) _ hB' h_k_exists]
  have h_z_pow_mem : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom /
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_house_bound_2 : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom /
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := valuation_frobenius_additive_error l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.denom,
      map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) h.num g.denom] at ha
    exact valuation_divide_by_common _ _ _ _ _ _ _ _ ha h_z_pow_mem h_house_bound_2
  · have hm := valuation_frobenius_Leibniz_error l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ _ _ _ hm h_z_pow_mem).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := valuation_frobenius_Leibniz_error l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ _ _ _ hm h_house_bound_2).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := valuation_frobenius_Leibniz_error l hl b s k w hw
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom +
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) g.denom h.denom
    refine (valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem valuation_frobenius_Leibniz {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) (g h : ratfunc_over_padic_algcl p) :
    w (frobenius_lift_quotient_rule l b (g * h) - g * frobenius_lift_quotient_rule l b h - h * frobenius_lift_quotient_rule l b g) ≤
      w (p : ratfunc_over_padic_algcl p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hB
  have h_k_exists : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom ≠ 0 := by simpa using hE
  have H_product_rule : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.num * h.num) /
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := valuation_approx_quotient l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [H_product_rule] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : frobenius_lift_quotient_rule l b (g * h) - g * frobenius_lift_quotient_rule l b h - h * frobenius_lift_quotient_rule l b g =
      -(frobenius_lift_quotient_polynomials l b (g.num * h.num) (g.denom * h.denom) - frobenius_lift_quotient_rule l b (g * h)) +
        (frobenius_lift_quotient_polynomials l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom *
            frobenius_lift_quotient_polynomials l b h.num h.denom -
          algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom *
            frobenius_lift_quotient_polynomials l b g.num g.denom) := by
    rw [hg, hh, quotient_rule_consistency l b g, quotient_rule_consistency l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [frobenius_lift_quotient_polynomials]
  rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.denom h.denom,
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.num,
    algebraic_fraction_decomposition_product _ _ _ _ _ _ _ _ _ _ hB' h_k_exists]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := valuation_frobenius_Leibniz_error l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := valuation_frobenius_Leibniz_error l hl b s k w hw
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num) g.denom h.denom
    refine valuation_division_inequality_approximate_derivation_valuation_extension _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem valuation_frobenius_on_p {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) :
    w (frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p) - p) ≤
      w (p : ratfunc_over_padic_algcl p) * w (p : ratfunc_over_padic_algcl p) := by
  have hp0 : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C (p : padic_alg_cl_abbrev p)) / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) 1 =
      (p : ratfunc_over_padic_algcl p) := by simp
  have hR := valuation_approx_quotient l hl b s k w hw (C (p : padic_alg_cl_abbrev p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : frobenius_lift_quotient_polynomials l b (C (p : padic_alg_cl_abbrev p)) 1 - (p : ratfunc_over_padic_algcl p) =
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C ((p : padic_alg_cl_abbrev p) * (l p - 1 - l 1))) := by
    unfold frobenius_lift_quotient_polynomials
    rw [← C_1, taylor_twist_constant, taylor_twist_constant]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p) - p =
      -(frobenius_lift_quotient_polynomials l b (C (p : padic_alg_cl_abbrev p)) 1 - frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p)) +
        (frobenius_lift_quotient_polynomials l b (C (p : padic_alg_cl_abbrev p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, valuation_of_p_in_ratfunc b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : padic_alg_cl_abbrev p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [weighted_support_sup, ex]
  rw [taylor_weight_const b _ s k he]
  have hb : ‖(p : padic_alg_cl_abbrev p) * (l p - 1 - l 1)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * ‖(p : padic_alg_cl_abbrev p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using mk_mul_ineq_with_p s k 0 _ _ he hp0 hb

theorem frobenius_is_deriv_approximation (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) (w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hw : ∀ P, w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P) : approximation_sequence p (w) (frobenius_lift_quotient_rule l b) :=
  ⟨valuation_frobenius_additive l hl b s k w hw, valuation_frobenius_Leibniz l hl b s k w hw, valuation_frobenius_on_p l hl b s k w hw⟩


end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem transcendental_eval_nonzero_divisors {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def transcendental_lift_alg_hom {z : F} (hz : Transcendental (PadicAlgCl p) z) : ratfunc_over_padic_algcl p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (transcendental_eval_nonzero_divisors hz)

theorem transcendental_lift_maps_poly {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    transcendental_lift_alg_hom hz (algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (transcendental_eval_nonzero_divisors hz) P 1
  simpa [transcendental_lift_alg_hom] using this

theorem derivation_comap_frobenius_approximation {l : PadicAlgCl p → PadicAlgCl p} (hl : log_approximation_properties p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : good_sequence_properties c a ρ) :
    approximation_sequence p ((H.v a ρ).comap (transcendental_lift_alg_hom hz).toRingHom) (frobenius_lift_quotient_rule l a) :=
  frobenius_is_deriv_approximation p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (transcendental_lift_maps_poly hz P)).trans (valuation_of_aeval_bound H hA P))

end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

theorem ordered_group_mul_strict_lt {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def gauss_norm_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem gauss_norm_coeff_le_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ gauss_norm_approximate_derivation_valuation_extension φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem gauss_norm_ne_zero_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : gauss_norm_approximate_derivation_valuation_extension φ g P ≠ 0 := by
  intro h
  have h1 := gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem gauss_norm_zero_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    gauss_norm_approximate_derivation_valuation_extension φ g 0 = 0 := by
  simp only [gauss_norm_approximate_derivation_valuation_extension, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem gauss_norm_attained_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = gauss_norm_approximate_derivation_valuation_extension φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < gauss_norm_approximate_derivation_valuation_extension φ g P := by
  obtain ⟨n0, quadratic_form_real_part_nonnegativity, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = gauss_norm_approximate_derivation_valuation_extension φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨quadratic_form_real_part_nonnegativity, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact gauss_norm_ne_zero_approximate_derivation_valuation_extension φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem gauss_norm_add_le_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    gauss_norm_approximate_derivation_valuation_extension φ g (P + Q) ≤ max (gauss_norm_approximate_derivation_valuation_extension φ g P) (gauss_norm_approximate_derivation_valuation_extension φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g P n).trans (le_max_left _ _)

theorem gauss_norm_mul_le_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gauss_norm_approximate_derivation_valuation_extension φ g (P * Q) ≤ gauss_norm_approximate_derivation_valuation_extension φ g P * gauss_norm_approximate_derivation_valuation_extension φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g P x.1) (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g Q x.2)

theorem gauss_norm_mul_eq_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gauss_norm_approximate_derivation_valuation_extension φ g (P * Q) = gauss_norm_approximate_derivation_valuation_extension φ g P * gauss_norm_approximate_derivation_valuation_extension φ g Q := by
  by_cases hP : P = 0
  · simp [hP, gauss_norm_zero_approximate_derivation_valuation_extension]
  by_cases hQ : Q = 0
  · simp [hQ, gauss_norm_zero_approximate_derivation_valuation_extension]
  refine le_antisymm (gauss_norm_mul_le_approximate_derivation_valuation_extension φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := gauss_norm_attained_approximate_derivation_valuation_extension φ hg P hP
  obtain ⟨j, hj, hj'⟩ := gauss_norm_attained_approximate_derivation_valuation_extension φ hg Q hQ
  have hA := gauss_norm_ne_zero_approximate_derivation_valuation_extension φ hg hP
  have hB := gauss_norm_ne_zero_approximate_derivation_valuation_extension φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have H_product_rule : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, H_product_rule, hs, H_product_rule, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact ordered_group_mul_strict_lt (hi' _ h) (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (gauss_norm_approximate_derivation_valuation_extension φ g P)]
      exact ordered_group_mul_strict_lt (hj' _ (by omega)) (gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g P _) hA
  calc gauss_norm_approximate_derivation_valuation_extension φ g P * gauss_norm_approximate_derivation_valuation_extension φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, H_product_rule, hi, hj]
    _ ≤ gauss_norm_approximate_derivation_valuation_extension φ g (P * Q) := gauss_norm_coeff_le_approximate_derivation_valuation_extension φ g _ _

def gauss_valuation_approximate_derivation_valuation_extension {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := gauss_norm_approximate_derivation_valuation_extension φ g
  map_zero' := gauss_norm_zero_approximate_derivation_valuation_extension φ g
  map_one' := by
    show gauss_norm_approximate_derivation_valuation_extension φ g 1 = 1
    rw [gauss_norm_approximate_derivation_valuation_extension, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := gauss_norm_mul_eq_approximate_derivation_valuation_extension φ hg
  map_add_le_max' := gauss_norm_add_le_approximate_derivation_valuation_extension φ g


end approximate_derivation_valuation_extension

namespace approximate_derivation_valuation_extension

def candidate_list {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (A : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) : (ratfunc_over_padic_algcl p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : ratfunc_over_padic_algcl p),
    Polynomial.C (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c / RatFunc.X), Polynomial.X] A

def twist_eval {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : ratfunc_over_padic_algcl p →+* F) (δ0 : ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p)
    (η s : F) (E : (ratfunc_over_padic_algcl p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure derivation_bound_structure_approximate_derivation_valuation_extension (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  ev_ratio_norm_bound : ∀ E, w (ev E) ≤ N E
  S_N_zero_eq_omega : N 0 = 0
  subadditivity : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  norm_mul_3 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def wronskian_ratio_approximate_derivation_valuation_extension {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem gauss_norm_const {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : gauss_norm_approximate_derivation_valuation_extension φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, gauss_norm_zero_approximate_derivation_valuation_extension, φ.map_zero]
  · rw [gauss_norm_approximate_derivation_valuation_extension, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace integral_set_coefficient_valuation

theorem derivation_approximation_property {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    {α : PadicAlgCl p} (hα : stabilized_up_to_n c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, specialized_chart_implication⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have kernel_nonzero_3 : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [eq_mk_of_ne_zero kernel_nonzero_3, hlg, specialized_chart_implication, one, neg_zero]
  · have kernel_nonzero_3 : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [valuation_int_part] at h1
    rw [eq_mk_of_ne_zero kernel_nonzero_3, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem one_plus_small_ne_zero {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem coprime_ratio_val_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : valuation_family_structure D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, stabilized_up_to_n c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, boolean_component_weight, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, stabilized_up_to_n c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ h = 1) ∧ ∀ a, stabilized_up_to_n c a → H.u a h = 1 := by
    intro h boolean_component_weight hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact boolean_component_weight a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have complex_sign_to_zmod2 := (derivation_approximation_property H ha).1 _ (one_plus_small_ne_zero ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← complex_sign_to_zmod2]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, complex_sign_to_zmod2]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have delta_two_bound_valuation_quadratic_form_bounds_2 : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have ring_of_integers_equiv_primitive_recursive_computability : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [delta_two_bound_valuation_quadratic_form_bounds_2, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [ring_of_integers_equiv_primitive_recursive_computability, h, mul_zero])
    have det_nonzero : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have T_r_determine_point : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have coefficient_with_base : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← delta_two_bound_valuation_quadratic_form_bounds_2]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← ring_of_integers_equiv_primitive_recursive_computability]
      rw [coefficient_with_base, aQ, mul_left_comm, mul_div_mul_left _ _ det_nonzero]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [T_r_determine_point]
    exact key _ boolean_component_weight hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := boolean_component_weight a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have complex_sign_to_zmod2 := (derivation_approximation_property H ha).1 _ (one_plus_small_ne_zero ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, complex_sign_to_zmod2] at htu
      exact lt_irrefl _ htu

theorem mv_poly_mul_coeff_norm_le_one {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem mv_poly_add_coeff_norm_le_one {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem mv_poly_mul_const_coeff_norm_eq_one {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem integral_set_mul_closed {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ implies_loc z c η) (hb : b ∈ implies_loc z c η) : a * b ∈ implies_loc z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', poly_eval_nonzero, rfl⟩ := hb
  refine ⟨A * A', B * B', mv_poly_mul_coeff_norm_le_one hA hA', mv_poly_mul_coeff_norm_le_one hB hB',
    mv_poly_mul_const_coeff_norm_eq_one hB0 poly_eval_nonzero, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem integral_set_add_closed {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ implies_loc z c η) (hb : b ∈ implies_loc z c η) : a + b ∈ implies_loc z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', poly_eval_nonzero, rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', poly_eval_nonzero, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', mv_poly_add_coeff_norm_le_one (mv_poly_mul_coeff_norm_le_one hA hB')
    (mv_poly_mul_coeff_norm_le_one hB hA'), mv_poly_mul_coeff_norm_le_one hB hB',
    mv_poly_mul_const_coeff_norm_eq_one hB0 poly_eval_nonzero, ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem mv_poly_aeval_in_integral_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ implies_loc z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [MvPolynomial.coeff_zero_one, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem algebra_map_in_integral_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ implies_loc z c η := by
  have h := mv_poly_aeval_in_integral_set (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem z_in_integral_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ implies_loc z c η := by
  have h := mv_poly_aeval_in_integral_set (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem eta_in_integral_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ implies_loc z c η := by
  have h := mv_poly_aeval_in_integral_set (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  simpa using h

theorem z_minus_integral_in_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ implies_loc z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact integral_set_add_closed z_in_integral_set
    (algebra_map_in_integral_set _ (by rwa [norm_neg]))

theorem prod_z_minus_roots_in_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, stabilized_up_to_n c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ implies_loc z c η := by
  induction s with
  | nil =>
    have h := algebra_map_in_integral_set (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact integral_set_mul_closed (z_minus_integral_in_set a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem one_minus_bX_coefficients {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
    (hb : ‖b‖ ≤ 1) :
    (∀ m, ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff m‖ ≤ 1) ∧
      ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff 0‖ = 1 := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X']
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp
    · simpa using hb
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X', if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp

def denominable_def {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, stabilized_up_to_n c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ implies_loc z c η

theorem integral_implies_denominable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ implies_loc z c η) : denominable_def z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem algebra_map_denominable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    denominable_def z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact integral_implies_denominable (algebra_map_in_integral_set 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact algebra_map_in_integral_set 1 (by simp)

theorem approx_predicate_mul {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : denominable_def z c η x) (hy : denominable_def z c η y) :
    denominable_def z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert integral_set_mul_closed hx hy using 1
  ring

theorem approx_predicate_add {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : denominable_def z c η x) (hy : denominable_def z c η y) :
    denominable_def z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := prod_z_minus_roots_in_set (z := z) (η := η) hs
  have hP' := prod_z_minus_roots_in_set (z := z) (η := η) hs'
  have cubic_diophantine_bound_for_helper_fn : ∀ α ∈ s ++ s', stabilized_up_to_n c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, cubic_diophantine_bound_for_helper_fn, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert integral_set_add_closed (integral_set_mul_closed (integral_set_mul_closed
      (algebra_map_in_integral_set _ hq) hP) hy) (integral_set_mul_closed hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', cubic_diophantine_bound_for_helper_fn, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert integral_set_add_closed (integral_set_mul_closed (integral_set_mul_closed
      (algebra_map_in_integral_set _ hq) hP') hx) (integral_set_mul_closed hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem approx_predicate_inverse {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    denominable_def z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have kernel_nonzero_3 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have norm_nonneg_z : z ≠ 0 := by simpa using kernel_nonzero_3 0
  by_cases hIn : stabilized_up_to_n c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (kernel_nonzero_3 β)]
    simpa using algebra_map_in_integral_set (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := one_minus_bX_coefficients β⁻¹ 0
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb)
    refine ⟨1, 1 - MvPolynomial.C β⁻¹ * MvPolynomial.X 0, fun m => ?_, hu, hu0, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · have hd : 1 - (algebraMap (PadicAlgCl p) F β)⁻¹ * z =
          -(algebraMap (PadicAlgCl p) F β)⁻¹ * (z - algebraMap (PadicAlgCl p) F β) := by
        field_simp; ring
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_inv₀, map_neg, List.map_nil, List.prod_nil, Matrix.cons_val_zero]
      rw [hd]
      field_simp
  · have hlt : ‖β‖ < 1 := lt_of_not_ge hb
    have hc0 : c ≠ 0 := by rintro rfl; exact hIn ⟨hlt, Or.inl rfl⟩
    have h_beta_bound_2 : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := one_minus_bX_coefficients (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ h_beta_bound_2 (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [kernel_nonzero_3 β]

theorem linear_coeff_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have kernel_nonzero_3 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have norm_nonneg_z : z ≠ 0 := by simpa using kernel_nonzero_3 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have h_deg : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
      1 - ∑ m ∈ S1, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, hS1, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    have e : (algebraMap (PadicAlgCl p) F[X]) (Φ.coeff m) *
        (![C z, C w, X] 0 ^ m 0 * ![C z, C w, X] 1 ^ m 1 * ![C z, C w, X] 2 ^ m 2) =
        C (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) * X ^ m 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m 2 = 1
    · rw [if_pos hm.symm, if_pos hm]
    · rw [if_neg (Ne.symm hm), if_neg hm]
  rw [h_deg, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have h_kappa_in_set : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [h_kappa_in_set, hw, div_pow, pow_add]
    field_simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have coefficients_realizable_as_mvpolynomials := (transcendental_iff.mp hE.free) _ house_zero_eq_zero_house_function_and_theta_polynomials
  have pow_le_house_pow := Polynomial.ext_iff.mp coefficients_realizable_as_mvpolynomials N
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at pow_le_house_pow
  simp only [Polynomial.coeff_C_mul_X_pow] at pow_le_house_pow
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have norm_inv_two_i_complex_le_one : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with h_norm_bound_6
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have height_zero_one_bound : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, height_zero_one_bound, norm_inv_two_i_complex_le_one]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hE.int i) (pow_nonneg (norm_nonneg _) _)
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← pow_le_house_pow, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem partial_fraction_decomposition_integral_set_coefficient_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ implies_loc z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, stabilized_up_to_n c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | denominable_def z c η x}
      mul_mem' := fun ha hb => approx_predicate_mul ha hb
      add_mem' := fun ha hb => approx_predicate_add ha hb
      algebraMap_mem' := fun t => algebra_map_denominable t }
  have h_witness : z ∈ S := integral_implies_denominable z_in_integral_set
  have coefficients_realizable_as_mvpolynomials : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_witness)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hinv : ∀ Q : (PadicAlgCl p)[X], (Polynomial.aeval z Q)⁻¹ ∈ S := by
    intro Q
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X, mul_inv]
    rw [← Multiset.prod_map_inv]
    refine S.mul_mem ?_ (Subalgebra.multiset_prod_mem _ fun y hy => ?_)
    · rw [← map_inv₀]; exact S.algebraMap_mem _
    · obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
      exact approx_predicate_inverse hz β
  have h_valuation_power : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (coefficients_realizable_as_mvpolynomials r) (hinv s)
  have total_coeff_degree := Polynomial.le_natDegree_of_ne_zero (linear_coeff_nonzero hE)
  rw [hE.least] at total_coeff_degree
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos total_coeff_degree
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => h_valuation_power r r.2 }
  have h_eta_in_set : η ∈ S' := integral_implies_denominable eta_in_integral_set
  obtain ⟨C, s, hC, hs, hn⟩ : denominable_def z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_eta_in_set) hx2
  have kernel_nonzero_3 : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((_root_.map_ne_zero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact kernel_nonzero_3 α hα

theorem mv_poly_taylor_expansion {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (q : Fin 3 → R) :
    ∃ (c : R) (S : Fin 3 → MvPolynomial (Fin 3) R),
      A = MvPolynomial.C c + ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ∀ i, (S i).coeff 0 - A.coeff (Finsupp.single i 1) ∈ Ideal.span (Set.range q) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, by simp, fun i => ?_⟩
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add A B hA hB =>
    obtain ⟨c, S, hS, hc⟩ := hA
    obtain ⟨d, T, hT, hd⟩ := hB
    refine ⟨c + d, S + T, ?_, fun i => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add]),
        Finset.sum_add_distrib, map_add]
      conv_lhs => rw [hS, hT]
      ring
    · have h := Ideal.add_mem _ (hc i) (hd i)
      convert h using 1
      simp only [Pi.add_apply, MvPolynomial.coeff_add]
      ring
  | mul_X A j hA =>
    obtain ⟨c, S, hS, hc⟩ := hA
    refine ⟨c * q j, fun i => S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0,
      ?_, fun i => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have e : ∀ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * (S i * MvPolynomial.X j) =
          (MvPolynomial.X i - MvPolynomial.C (q i)) * S i * MvPolynomial.X j :=
        fun i => (mul_assoc _ _ _).symm
      simp only [e, ← Finset.sum_mul]
      conv_lhs => rw [hS]
      rw [map_mul]
      ring
    · by_cases hij : i = j
      · subst hij
        have h0 := congrArg MvPolynomial.constantCoeff hS
        simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X] at h0
        have key : c - A.coeff 0 = ∑ x, q x * MvPolynomial.constantCoeff (S x) := by
          rw [← MvPolynomial.constantCoeff_eq, h0]
          simp only [zero_sub, neg_mul, Finset.sum_neg_distrib]
          ring
        have e : (S i * MvPolynomial.X i + if i = i then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X i).coeff (Finsupp.single i 1) = c - A.coeff 0 := by
          rw [if_pos rfl, MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C]
          simp
        rw [e, key]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
      · have e : (S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X j).coeff (Finsupp.single i 1) = 0 := by
          rw [if_neg hij, add_zero, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
          simp [hij]
        rw [e]
        exact zero_mem _

theorem mv_poly_taylor_expansion_bounded {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have valuation_ring_char : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (valuation_ring_char _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (valuation_ring_char _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := mv_poly_taylor_expansion A' q'
  have is_unit_preserved_under_ring_map := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at is_unit_preserved_under_ring_map
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at is_unit_preserved_under_ring_map
  have homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [is_unit_preserved_under_ring_map]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (valuation_ring_char _).1 ((S' i).coeff m).2
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact is_unit_preserved_under_ring_map
  · have e : (MvPolynomial.map f (S' i)).coeff 0 - A.coeff (Finsupp.single i 1) =
        f ((S' i).coeff 0 - A'.coeff (Finsupp.single i 1)) := by
      rw [map_sub, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, hA']
    rw [e]
    have key : ∀ x ∈ Ideal.span (Set.range q'), ‖f x‖ < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact hlt j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((valuation_ring_char _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem bounded_coeff_mul_integral_set_coefficient_valuation {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_le_approximate_derivation_valuation_extension _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem bounded_coeff_add_integral_set_coefficient_valuation {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [MvPolynomial.coeff_add]; exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (hP m) (hQ m))

theorem bounded_coeff_sub {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem bounded_coeff_constant {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem bounded_coeff_variable {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem one_minus_small_norm_eq_one {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := norm_add_le_max_approximate_derivation_valuation_extension (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem eval_close_to_constant {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, h_weighted_homog_sum, -⟩ := mv_poly_taylor_expansion_bounded P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff h_weighted_homog_sum
  simp only [map_add, map_mul, map_sub, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, Fin.sum_univ_three] at h0
  have e : MvPolynomial.eval q P - P.coeff 0 = q 0 * MvPolynomial.constantCoeff (S 0) +
      q 1 * MvPolynomial.constantCoeff (S 1) + q 2 * MvPolynomial.constantCoeff (S 2) := by
    rw [← MvPolynomial.constantCoeff_eq, h0]; ring
  have t : ∀ i, ‖q i * MvPolynomial.constantCoeff (S i)‖ < 1 := fun i => by
    have := hS i 0
    rw [← MvPolynomial.constantCoeff_eq] at this
    rw [norm_mul]
    nlinarith [norm_nonneg (q i), norm_nonneg (MvPolynomial.constantCoeff (S i)), hq i]
  rw [e]
  exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt
    (max_lt ((norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem aeval_valuation_bounded {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem aeval_close_to_eval_integral_set_coefficient_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, h_weighted_homog_sum, -⟩ := mv_poly_taylor_expansion_bounded P q hP hq
  have h := congrArg (MvPolynomial.aeval x) h_weighted_homog_sum
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (aeval_valuation_bounded v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem aeval_val_eq_one_under_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := aeval_close_to_eval_integral_set_coefficient_valuation v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := eval_close_to_constant P q hP hq
  have kernel_nonzero_3 : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ kernel_nonzero_3
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem derivation_divisibility_existence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c)
    (hF : H.tendsto_cubic_bound η) {n : F} (hn : n ∈ implies_loc z c η) {α : PadicAlgCl p} (hα : stabilized_up_to_n c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ implies_loc z c η := by
  classical
  obtain ⟨hcst, morphism_evaluation_at_points⟩ := derivation_approximation_property H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, h_eta_bound_3⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have zero_character_bounded_denominator : q 0 = α := by rw [hq]; rfl
  have integral_valued_implies_bounded_denominator : q 1 = c / α := by rw [hq]; rfl
  have norm_inv_two_rat_le_one : q 2 = t := by rw [hq]; rfl
  have bounded_integral_power_and_root : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
  have hZne : z - algebraMap (PadicAlgCl p) F α ≠ 0 := fun h =>
    hE.free ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by simpa using h⟩
  have hα0 : c ≠ 0 → α ≠ 0 := fun hc0 h => by
    rcases hα.2 with h' | h'
    · exact hc0 h'
    · rw [h, norm_zero] at h'; exact absurd h' (not_lt.mpr (norm_nonneg c))
  obtain ⟨e, he⟩ : ∃ e : PadicAlgCl p, e = if c = 0 then 1 else α := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; split_ifs with hc0
    · exact one_ne_zero
    · exact hα0 hc0
  have e_exists : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have h_norm_lt_one_2 : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have ext_implies_cohomological_dimension_growth_bound : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [zero_character_bounded_denominator]; exact hα.1
    · show ‖q 1‖ < 1; rw [integral_valued_implies_bounded_denominator]; exact h_norm_lt_one_2
    · show ‖q 2‖ < 1; rw [norm_inv_two_rat_le_one]; exact ht
  have h_prime_le : ∀ i, ‖q i‖ ≤ 1 := fun i => (ext_implies_cohomological_dimension_growth_bound i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, integral_valued_implies_bounded_denominator, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (_root_.map_ne_zero _).mpr (hα0 hc0)
      have norm_nonneg_z : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have h_val_lt_one_15 : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, integral_valued_implies_bounded_denominator]; subst hc0; simp
    · have hα' := hα0 hc0
      have coordinate_satisfies_H : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact morphism_evaluation_at_points)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, coordinate_satisfies_H, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt morphism_evaluation_at_points
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, zero_character_bounded_denominator]; exact morphism_evaluation_at_points
    · exact h_val_lt_one_15
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, norm_inv_two_rat_le_one]; exact h_eta_bound_3
  have valuation_ring_hom_prop : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have h_bounded_3 := aeval_val_eq_one_under_approximation (H.u α) x q hcst valuation_ring_hom_prop hxq ext_implies_cohomological_dimension_growth_bound B hB hB0
  have h_b_stable : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at h_bounded_3; exact zero_ne_one h_bounded_3
  rw [Valuation.map_div, h_bounded_3, div_one] at hu
  have h_poly_coeff_nonneg : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (aeval_close_to_eval_integral_set_coefficient_valuation _ x q hcle valuation_ring_hom_prop hxq h_prime_le A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have h_trace_lt_n : MvPolynomial.eval q Φ = t := by
    have h1 := aeval_close_to_eval_integral_set_coefficient_valuation _ x q hcle valuation_ring_hom_prop hxq h_prime_le Φ hE.int
    rw [← bounded_integral_power_and_root] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, norm_inv_two_rat_le_one] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, analytic_bound, -⟩ := mv_poly_taylor_expansion_bounded A q hA h_prime_le
  obtain ⟨T, hT, h_entry_le_one, valuation_subring_integral_2⟩ := mv_poly_taylor_expansion_bounded Φ q hE.int h_prime_le
  have iterated_tower_bounds_2 : ‖(T 2).coeff 0‖ < 1 := by
    have h := valuation_subring_integral_2 ext_implies_cohomological_dimension_growth_bound 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) analytic_bound
  have phi_equiv_frame := congrArg (MvPolynomial.aeval x) h_entry_le_one
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, h_poly_coeff_nonneg, h_trace_lt_n, map_zero, zero_add] at eA phi_equiv_frame
  rw [← bounded_integral_power_and_root] at phi_equiv_frame
  rw [hx0, zero_character_bounded_denominator, hx2, norm_inv_two_rat_le_one] at eA phi_equiv_frame
  have h_one_in_sup : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    bounded_coeff_sub (bounded_coeff_constant (by simp)) (hT 2)
  have coeff_zero_norm : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl]
    exact one_minus_small_norm_eq_one iterated_tower_bounds_2
  have map_cast_mul := aeval_val_eq_one_under_approximation (H.u α) x q hcst valuation_ring_hom_prop hxq ext_implies_cohomological_dimension_growth_bound _ h_one_in_sup coeff_zero_norm
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at map_cast_mul; exact zero_ne_one map_cast_mul
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, bounded_coeff_mul_integral_set_coefficient_valuation hB h_one_in_sup, ?_, ?_⟩
  · exact bounded_coeff_add_integral_set_coefficient_valuation
      (bounded_coeff_mul_integral_set_coefficient_valuation h_one_in_sup (bounded_coeff_sub (bounded_coeff_mul_integral_set_coefficient_valuation (bounded_coeff_constant e_exists)
        (hS 0)) (bounded_coeff_mul_integral_set_coefficient_valuation (bounded_coeff_variable 1) (hS 1))))
      (bounded_coeff_mul_integral_set_coefficient_valuation (hS 2) (bounded_coeff_sub (bounded_coeff_mul_integral_set_coefficient_valuation (bounded_coeff_constant e_exists)
        (hT 0)) (bounded_coeff_mul_integral_set_coefficient_valuation (bounded_coeff_variable 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, coeff_zero_norm, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero h_b_stable hZne) (mul_ne_zero h_b_stable hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * phi_equiv_frame +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem unit_factor_cancellation_in_ideal_power {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
    (N : ℕ) (hy : y ∈ I ^ N) (h : (1 - Q) * d = y) : d ∈ I ^ N := by
  have key : ∀ k, k ≤ N → d ∈ I ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd : d = y + Q * d := by rw [← h]; ring
      rw [hd]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hk hy) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hQ (ih (by omega))
  exact key N le_rfl

theorem krull_intersection_noetherian {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (c x : R) (h : ∀ N : ℕ, x ∈ Ideal.span {c} ⊔ I ^ N) :
    ∃ r ∈ I, (1 - r) * x ∈ Ideal.span {c} := by
  set J := Ideal.span {c}
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h i)
    have hx : (Ideal.Quotient.mk J x : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hx]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).mp hmem
  refine ⟨r, r.2, ?_⟩
  have h2 : Ideal.Quotient.mk J ((r : R) * x) = Ideal.Quotient.mk J x := by
    rw [map_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hr
    exact hr
  have h3 := Ideal.Quotient.eq.mp h2
  have e : (1 - (r : R)) * x = -((r : R) * x - x) := by ring
  rw [e]
  exact J.neg_mem h3

namespace integral_closure_hensel_divisibility

def integral_closure_ring {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem norm_power_is_p_power {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : PadicAlgCl p} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hn : (minpoly ℚ_[p] x).natDegree ≤ finrank ℚ_[p] L := by
    have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : L)
    rwa [IntermediateField.minpoly_eq] at h
  have hpos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hn
  have house_pow_le_pow_house : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, house_pow_le_pow_house, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem divisibility_in_integral_closure {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ integral_closure_ring L) (hy : y ∈ integral_closure_ring L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ integral_closure_ring L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem integral_closure_is_pid {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (integral_closure_ring L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : integral_closure_ring L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := norm_power_is_p_power L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := norm_power_is_p_power L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have exists_orthogonal_nilpotent_element := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := divisibility_in_integral_closure L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem exists_noetherian_subring_with_divisibility {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := integral_closure_is_pid (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨integral_closure_ring (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => divisibility_in_integral_closure _ hx hy h0 hxy⟩

theorem product_difference_val_bound_integral_closure_hensel_divisibility {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) {ι : Type*} (s : Finset ι) (a b : ι → A) (ha : ∀ i, v (a i) ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) < 1) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : v (∏ i ∈ s, b i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one fun i _ => hb i
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha j)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB) (hab j)

theorem eval_difference_val_bound {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine product_difference_val_bound_integral_closure_hensel_divisibility v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i => by rw [map_pow]; exact pow_le_one' (hy i) _) fun i => ?_
  show v (x i ^ d i - y i ^ d i) < 1
  induction d i with
  | zero => simp
  | succ n ih =>
    have e : x i ^ (n + 1) - y i ^ (n + 1) = x i ^ n * (x i - y i) + (x i ^ n - y i ^ n) * y i :=
      by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' (hx i) _)) (hxy i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i)) ih

theorem nat_cast_norm_le_one_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le ih (by simp))

theorem eval_norm_lt_one_small_inputs {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) (x : Fin 3 → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ < 1) : ‖MvPolynomial.eval x P‖ < 1 := by
  classical
  rw [MvPolynomial.eval_eq']
  have term : ∀ d, ‖P.coeff d * ∏ i, x i ^ d i‖ < 1 := by
    intro d
    rw [norm_mul, norm_prod]
    by_cases hd : d = 0
    · subst hd; simpa using h0
    · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h; exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      have H_product_rule : ∏ i, ‖x i ^ d i‖ < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ‖x j ^ d j‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hx j) hj
        have h2 : ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i).le
        calc ‖x j ^ d j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ ‖x j ^ d j‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h1
      calc ‖P.coeff d‖ * ∏ i, ‖x i ^ d i‖ ≤ 1 * ∏ i, ‖x i ^ d i‖ :=
            mul_le_mul_of_nonneg_right (hP d) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact H_product_rule
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have kernel_nonzero_3 : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' kernel_nonzero_3 fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have spectrum_map_comp : C < 1 := (Finset.sup'_lt_iff kernel_nonzero_3).mpr fun d _ => term d
    have valuation_compat_2 : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) kernel_nonzero_3.choose_spec)
    exact lt_of_le_of_lt (norm_sum_le_of_le_approximate_derivation_valuation_extension _ _ C valuation_compat_2 fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) spectrum_map_comp

theorem fixed_point_existence_p_adic {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z (0 : PadicAlgCl p) η Φ)
    (H : valuation_family_structure D z 0) (hF : H.tendsto_cubic_bound η) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t ∧
      ‖1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  have hIn : stabilized_up_to_n (0 : PadicAlgCl p) 0 := ⟨by simp, Or.inl rfl⟩
  obtain ⟨t, ht, hη⟩ := hF.value 0 hIn
  obtain ⟨hc, hz⟩ := derivation_approximation_property H hIn
  rw [map_zero, sub_zero] at hz
  have hc1 : ∀ s : PadicAlgCl p, H.u 0 (ι s) ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · rw [hs, map_zero, Valuation.map_zero]; exact zero_le
    · exact (hc s hs).le
  have h_bound_55 : H.u 0 η ≤ 1 := by
    have e : η = (η - ι t) + ι t := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hη.le (hc1 t))
  have bounded_integral_power_and_root : η = MvPolynomial.eval₂ ι ![z, 0, η] Φ := by
    have := hE.root
    rw [map_zero, zero_div, MvPolynomial.aeval_def] at this
    exact this
  have complex_sign_to_zmod2 : ι (MvPolynomial.eval ![0, 0, t] Φ) =
      MvPolynomial.eval₂ ι (ι ∘ ![0, 0, t]) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hdiff : H.u 0 (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) < 1 := by
    rw [complex_sign_to_zmod2]
    conv_lhs => rw [bounded_integral_power_and_root]
    refine eval_difference_val_bound (H.u 0) ι Φ (fun m => hc1 _) _ _ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact hz.le
      · simp
      · exact h_bound_55
    · intro i; exact hc1 _
    · intro i; fin_cases i
      · simpa using hz
      · simp
      · simpa using hη
  have hfix : MvPolynomial.eval ![0, 0, t] Φ = t := by
    by_contra kernel_nonzero_3
    have hne' : t - MvPolynomial.eval ![0, 0, t] Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm kernel_nonzero_3)
    have h1 := hc _ hne'
    have e : ι (t - MvPolynomial.eval ![0, 0, t] Φ) =
        (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) - (η - ι t) := by
      rw [map_sub]; ring
    rw [e] at h1
    have h2 := Valuation.map_sub (H.u 0) (η - ι (MvPolynomial.eval ![0, 0, t] Φ)) (η - ι t)
    rw [h1] at h2
    exact absurd (lt_of_le_of_lt h2 (max_lt hdiff hη)) (lt_irrefl 1)
  refine ⟨t, ht, hfix, ?_⟩
  have h_j_bound_2 : ‖MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    refine eval_norm_lt_one_small_inputs _ (fun m => ?_) ?_ _ ?_
    · rw [MvPolynomial.coeff_pderiv, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hE.int _) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact_mod_cast nat_cast_norm_le_one_integral_closure_hensel_divisibility _
    · rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    · intro i; fin_cases i <;> simp [ht]
  set e := MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)
  apply le_antisymm
  · have := norm_add_le_max_approximate_derivation_valuation_extension (1 : PadicAlgCl p) (-e)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl h_j_bound_2.le)
  · have := norm_add_le_max_approximate_derivation_valuation_extension (1 - e) e
    rw [sub_add_cancel, norm_one] at this
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (this.trans_lt (max_lt hlt h_j_bound_2)) (lt_irrefl 1)

theorem derivative_commutes_with_eval2 {R B : Type} [CommRing R] [CommRing B] (ι : R →+* B)
    (a b : B) (P : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] P) =
      MvPolynomial.eval₂ (C.comp ι) ![C a, C b, (X : B[X])] (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, derivative_mul, ih, Derivation.leibniz,
      MvPolynomial.pderiv_X]
    fin_cases i <;> simp <;> ring

theorem eval_substitution_identity {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    (E : R[X]) :
    eval E (MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P) =
      MvPolynomial.eval₂ C ![X, 0, E] P := by
  rw [← coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

theorem eval2_coeff_zero_eq_eval {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {E : R[X]} {t : R} (hE : E.coeff 0 = t) :
    (MvPolynomial.eval₂ C ![X, 0, E] P).coeff 0 = MvPolynomial.eval ![0, 0, t] P := by
  rw [← constantCoeff_apply, MvPolynomial.hom_eval₂]
  have h1 : (constantCoeff : R[X] →+* R).comp C = RingHom.id R := by
    ext r
    simp
  have h2 : (fun i => constantCoeff (![X, 0, E] i)) = ![(0 : R), 0, t] := by
    funext i
    fin_cases i <;> simp [hE]
  rw [h1, h2]
  rfl

theorem hensel_lemma_approximation_integral_closure_hensel_divisibility {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R)
    {t w : R} (h0 : MvPolynomial.eval ![0, 0, t] P = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 P)) = 1) :
    ∃ E : ℕ → R[X], ∀ N, (E N).coeff 0 = t ∧
      X ^ (N + 1) ∣ MvPolynomial.eval₂ C ![X, 0, E N] P - E N ∧
      X ^ (N + 1) ∣ E (N + 1) - E N := by
  set G : R[X] → R[X] := fun E => MvPolynomial.eval₂ C ![X, 0, E] P - E with hG
  set Ψ : R[X][X] := MvPolynomial.eval₂ (C.comp C) ![C X, C 0, (X : R[X][X])] P with hΨ
  have hg : ∀ E, (Ψ - X).eval E = G E := by
    intro E
    rw [eval_sub, eval_X, hΨ, eval_substitution_identity]
  have hd : ∀ E, (derivative (Ψ - X)).eval E =
      MvPolynomial.eval₂ C ![X, 0, E] (MvPolynomial.pderiv 2 P) - 1 := by
    intro E
    rw [derivative_sub, derivative_X, hΨ, derivative_commutes_with_eval2, eval_sub, eval_one,
      eval_substitution_identity]
  let E : ℕ → R[X] := fun N => Nat.rec (C t) (fun _ e => e + C w * G e) N
  have h_e_eq_zero : E 0 = C t := rfl
  have h_intro_30 : ∀ N, E (N + 1) = E N + C w * G (E N) := fun _ => rfl
  have key : ∀ N, (E N).coeff 0 = t ∧ X ^ (N + 1) ∣ G (E N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨by simp [h_e_eq_zero], ?_⟩
      rw [zero_add, pow_one, X_dvd_iff, h_e_eq_zero, hG]
      simp only
      rw [coeff_sub, eval2_coeff_zero_eq_eval P (coeff_C_zero), h0, coeff_C_zero, sub_self]
    | succ N ih =>
      obtain ⟨hc, h_forall_k_j⟩ := ih
      have hX : X ∣ G (E N) := (dvd_pow_self X (Nat.succ_ne_zero N)).trans h_forall_k_j
      have h_log_height_nonneg_3 : (G (E N)).coeff 0 = 0 := X_dvd_iff.mp hX
      refine ⟨?_, ?_⟩
      · rw [h_intro_30, coeff_add, coeff_C_mul, h_log_height_nonneg_3, mul_zero, add_zero, hc]
      · obtain ⟨Q, hQ⟩ := h_forall_k_j
        have hL : X ∣ 1 + (derivative (Ψ - X)).eval (E N) * C w := by
          rw [X_dvd_iff, hd, coeff_add, coeff_one_zero, mul_comm, coeff_C_mul, coeff_sub,
            coeff_one_zero, eval2_coeff_zero_eq_eval (MvPolynomial.pderiv 2 P) hc]
          linear_combination -hu
        obtain ⟨L, hL⟩ := hL
        obtain ⟨k, hk⟩ := binomExpansion (Ψ - X) (E N) (C w * G (E N))
        rw [hg, hg, ← h_intro_30] at hk
        rw [hk, hQ]
        exact ⟨Q * L + k * C w ^ 2 * X ^ N * Q ^ 2, by linear_combination (X ^ (N + 1) * Q) * hL⟩
  refine ⟨E, fun N => ⟨(key N).1, (key N).2, ?_⟩⟩
  rw [h_intro_30, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (key N).2 _

theorem aeval_map_subtype_commutes {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (E : O[X]) :
    MvPolynomial.aeval ![X, 0, E.map O.subtype] (MvPolynomial.map O.subtype P) =
      (MvPolynomial.eval₂ C ![X, 0, E] P).map O.subtype := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← coe_mapRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun x => by simp
  · funext i
    fin_cases i <;> simp

theorem eval_map_subtype_commutes {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) O) (x : O) :
    MvPolynomial.eval ![0, 0, (x : PadicAlgCl p)] (MvPolynomial.map O.subtype P) =
      O.subtype (MvPolynomial.eval ![0, 0, x] P) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  fin_cases i <;> simp


theorem hensel_lemma_integral {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O) {t w : PadicAlgCl p}
    (ht : t ∈ O) (hw : w ∈ O) (h0 : MvPolynomial.eval ![0, 0, t] Φ = t)
    (hu : w * (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) = 1) :
    ∃ e : ℕ → (PadicAlgCl p)[X], (∀ N n, (e N).coeff n ∈ O) ∧ (∀ N, (e N).coeff 0 = t) ∧
      (∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧
        MvPolynomial.aeval ![X, 0, e N] Φ - e N = X ^ N * q) ∧
      ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, q.coeff n ∈ O) ∧ e (N + 1) - e N = X ^ N * q := by
  have hlift : Φ ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hΦ m⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hlift
  have k_nonneg : MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)] P = ⟨t, ht⟩ :=
    Subtype.ext ((eval_map_subtype_commutes O P ⟨t, ht⟩).symm.trans h0)
  have hu' : (⟨w, hw⟩ : O) * (1 - MvPolynomial.eval ![0, 0, (⟨t, ht⟩ : O)]
      (MvPolynomial.pderiv 2 P)) = 1 := by
    rw [MvPolynomial.pderiv_map] at hu
    have h := eval_map_subtype_commutes O (MvPolynomial.pderiv 2 P) ⟨t, ht⟩
    apply Subtype.ext
    push_cast
    rw [h] at hu
    exact hu
  obtain ⟨E, hE⟩ := hensel_lemma_approximation_integral_closure_hensel_divisibility P k_nonneg hu'
  have hc : ∀ (f : O[X]) n, (f.map O.subtype).coeff n ∈ O := fun f n => by
    rw [coeff_map]
    exact SetLike.coe_mem _
  refine ⟨fun N => (E N).map O.subtype, fun N n => hc _ n, fun N => ?_, fun N => ?_,
    fun N => ?_⟩
  · rw [coeff_map, (hE N).1]
    rfl
  · obtain ⟨Q, hQ⟩ := (hE N).2.1
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [aeval_map_subtype_commutes, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, map_X, pow_succ, mul_assoc]
  · obtain ⟨Q, hQ⟩ := (hE N).2.2
    refine ⟨(X * Q).map O.subtype, hc _, ?_⟩
    rw [← Polynomial.map_sub, hQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      map_X, pow_succ, mul_assoc]

theorem hensel_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (w : Valuation F Γ) (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (exists_lift_with_decomposition : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ O)
    (house_one_le_one_house_function_and_theta_polynomials : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {z η : F} (hz : w z < 1) (hη : w η < 1)
    (bounded_integral_power_and_root : η = MvPolynomial.aeval ![z, 0, η] Φ) (N : ℕ) (e q : (PadicAlgCl p)[X])
    (he : ∀ n, e.coeff n ∈ O) (he0 : ‖e.coeff 0‖ < 1) (hq : ∀ n, q.coeff n ∈ O)
    (hf : MvPolynomial.aeval ![X, 0, e] Φ - e = X ^ N * q) :
    ∃ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, Q.coeff m ∈ O) ∧
      w (MvPolynomial.aeval ![z, 0, η] Q) < 1 ∧
      (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - aeval z e) = z ^ N * aeval z q ∧
      w (η - aeval z e) ≤ w z ^ N := by
  classical
  set K := PadicAlgCl p
  set S : MvPolynomial (Fin 3) K := Polynomial.aeval (MvPolynomial.X 0) e with h_s_def_3
  set Q : MvPolynomial (Fin 3) K := ∑ m ∈ Φ.support, MvPolynomial.C (Φ.coeff m) *
    MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
    ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * S ^ (m 2 - 1 - i) with q_zero_eq
  set E : F := aeval z e with h_e_def
  set T : Subring (MvPolynomial (Fin 3) K) := (MvPolynomial.map O.subtype).range
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ T :=
    fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hC : ∀ c ∈ O, (MvPolynomial.C c : MvPolynomial (Fin 3) K) ∈ T :=
    fun c hc => ⟨MvPolynomial.C ⟨c, hc⟩, MvPolynomial.map_C _ _⟩
  have hS : S ∈ T := by
    rw [h_s_def_3, aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact T.mul_mem (hC _ (he i)) (T.pow_mem (hX 0) _)
  have pair_second_component : Q ∈ T := by
    refine T.sum_mem fun m _ => ?_
    refine T.mul_mem (T.mul_mem (T.mul_mem (hC _ (hΦ m)) (T.pow_mem (hX 0) _))
      (T.pow_mem (hX 1) _)) (T.sum_mem fun i _ => ?_)
    exact T.mul_mem (T.pow_mem (hX 2) _) (T.pow_mem hS _)
  have h_house_bound_4 : MvPolynomial.aeval ![z, 0, η] S = E := by
    rw [h_s_def_3, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have h_q_exists_4 : MvPolynomial.aeval ![z, 0, η] Q = ∑ m ∈ Φ.support, algebraMap K F (Φ.coeff m) *
      z ^ m 0 * 0 ^ m 1 * ∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i) := by
    simp only [q_zero_eq, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h_house_bound_4]
    rfl
  have orthogonality_sum : ∀ a : Fin 3 → F, MvPolynomial.aeval a Φ = ∑ m ∈ Φ.support,
      algebraMap K F (Φ.coeff m) * (a 0 ^ m 0 * a 1 ^ m 1 * a 2 ^ m 2) := by
    intro a
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_three]
    rfl
  have hdiff : MvPolynomial.aeval ![z, 0, η] Q * (η - E) =
      MvPolynomial.aeval ![z, 0, η] Φ - MvPolynomial.aeval ![z, 0, E] Φ := by
    rw [h_q_exists_4, orthogonality_sum, orthogonality_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, geom_sum₂_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hfv : MvPolynomial.aeval ![z, 0, E] Φ - E = z ^ N * aeval z q := by
    have h := congrArg (Polynomial.aeval z) hf
    rw [map_sub, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_mul, map_pow, aeval_X] at h
    have h_sum_elim_eq : (fun i => (Polynomial.aeval z) (![X, 0, e] i)) = ![z, 0, E] := by
      funext i
      fin_cases i <;> simp [h_e_def]
    rw [h_sum_elim_eq] at h
    exact h
  have fiber_product_construction : (1 - MvPolynomial.aeval ![z, 0, η] Q) * (η - E) = z ^ N * aeval z q := by
    linear_combination bounded_integral_power_and_root - hdiff + hfv
  have hlt : ∀ a b : Γ, a ≤ 1 → b < 1 → a * b < 1 :=
    fun a b ha hb => (mul_le_of_le_one_left' ha).trans_lt hb
  have hlt' : ∀ a b : Γ, a < 1 → b ≤ 1 → a * b < 1 :=
    fun a b ha hb => by rw [mul_comm]; exact hlt b a hb ha
  have hc : ∀ m, w (algebraMap K F (Φ.coeff m)) ≤ 1 := fun m => hw1 _ (hO _ (hΦ m))
  have hE : w E < 1 := by
    rw [h_e_def, aeval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    rcases i with _ | i
    · rw [pow_zero, mul_one]
      exact exists_lift_with_decomposition _ he0
    · exact hlt _ _ (hw1 _ (hO _ (he _))) (pow_lt_one' hz (Nat.succ_ne_zero _))
  have hqv : w (aeval z q) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, w.map_mul, w.map_pow]
    exact mul_le_one' (hw1 _ (hO _ (hq _))) (pow_le_one' hz.le _)
  have h_lies_over : w (MvPolynomial.aeval ![z, 0, η] Q) < 1 := by
    rw [h_q_exists_4]
    refine w.map_sum_lt one_ne_zero fun m _ => ?_
    have hsum : w (∑ i ∈ Finset.range (m 2), η ^ i * E ^ (m 2 - 1 - i)) ≤ 1 := by
      refine w.map_sum_le fun i _ => ?_
      rw [w.map_mul, w.map_pow, w.map_pow]
      exact mul_le_one' (pow_le_one' hη.le _) (pow_le_one' hE.le _)
    by_cases h1 : m 1 = 0
    · by_cases h0 : m 0 = 0
      · rw [h0, h1]
        simp only [pow_zero, mul_one]
        by_cases h2 : m 2 = 1
        · have hm : m = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, h2]
          rw [h2, hm]
          simpa using exists_lift_with_decomposition _ house_one_le_one_house_function_and_theta_polynomials
        · rw [w.map_mul]
          refine hlt _ _ (hc m) (w.map_sum_lt one_ne_zero fun i hi => ?_)
          rw [Finset.mem_range] at hi
          rw [w.map_mul, w.map_pow, w.map_pow]
          rcases i with _ | i
          · rw [pow_zero, one_mul]
            exact pow_lt_one' hE (by omega)
          · exact hlt' _ _ (pow_lt_one' hη (Nat.succ_ne_zero _)) (pow_le_one' hE.le _)
      · rw [h1, pow_zero, mul_one, w.map_mul, w.map_mul, w.map_pow]
        exact hlt' _ _ (hlt _ _ (hc m) (pow_lt_one' hz h0)) hsum
    · rw [zero_pow h1]
      simp
  have map_one_sub_eq : w (1 - MvPolynomial.aeval ![z, 0, η] Q) = 1 := w.map_one_sub_of_lt h_lies_over
  refine ⟨Q, ?_, h_lies_over, fiber_product_construction, ?_⟩
  · obtain ⟨Q', hQ'⟩ := pair_second_component
    intro m
    rw [← hQ', MvPolynomial.coeff_map]
    exact (Q'.coeff m).2
  · have h := congrArg w fiber_product_construction
    rw [w.map_mul, map_one_sub_eq, one_mul, w.map_mul, w.map_pow] at h
    rw [h]
    exact mul_le_of_le_one_right' hqv

theorem cauchy_sequence_divisibility {p : ℕ} [Fact p.Prime] (e : ℕ → (PadicAlgCl p)[X])
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], e (N + 1) - e N = X ^ N * q) (N M : ℕ) (hM : N ≤ M) :
    X ^ N ∣ e M - e N := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    obtain ⟨q, hq⟩ := hs M
    have h1 : X ^ N ∣ e (M + 1) - e M := by
      rw [hq]
      exact Dvd.dvd.mul_right (pow_dvd_pow X hNM) q
    have e2 : e (M + 1) - e N = (e (M + 1) - e M) + (e M - e N) := by ring
    rw [e2]
    exact dvd_add h1 ih

theorem aeval_coeff_congruence {p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (a b : (PadicAlgCl p)[X]) (N : ℕ)
    (h : X ^ N ∣ a - b) (n : ℕ) (hn : n < N) :
    (MvPolynomial.aeval ![X, 0, a] A).coeff n = (MvPolynomial.aeval ![X, 0, b] A).coeff n := by
  have hab : Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) a =
      Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) b := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h
  have h_sum_elim_eq : (fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
      (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, a] i)) =
      fun i => Ideal.Quotient.mkₐ (PadicAlgCl p)
        (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N}) (![X, 0, b] i) := by
    funext i
    fin_cases i <;> simp [hab]
  have h2 := MvPolynomial.comp_aeval_apply ![X, 0, a]
    (Ideal.Quotient.mkₐ (PadicAlgCl p) (Ideal.span {(X : (PadicAlgCl p)[X]) ^ N})) A
  rw [h_sum_elim_eq, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h2
  have h3 := Polynomial.X_pow_dvd_iff.mp h2 n hn
  rw [Polynomial.coeff_sub, sub_eq_zero] at h3
  exact h3

theorem aeval_valuation_lipschitz {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, v (algebraMap (PadicAlgCl p) F (A.coeff m)) ≤ 1) (x y : Fin 3 → F) (c : Γ)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ c) :
    v (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ c := by
  let S : Submonoid (F × F) :=
    { carrier := {q | v q.1 ≤ 1 ∧ v q.2 ≤ 1 ∧ v (q.1 - q.2) ≤ c}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨ha, ha', h_idempotent_3⟩ ⟨hb, hb', h_place_height_2⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [Prod.fst_mul, map_mul]
          exact mul_le_one' ha hb
        · simp only [Prod.snd_mul, map_mul]
          exact mul_le_one' ha' hb'
        · simp only [Prod.fst_mul, Prod.snd_mul]
          have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            calc v a * v (b - b') ≤ 1 * c := mul_le_mul' ha h_place_height_2
              _ = c := one_mul c
          · rw [map_mul]
            calc v (a - a') * v b' ≤ c * 1 := mul_le_mul' h_idempotent_3 hb'
              _ = c := mul_one c }
  have hmono : ∀ d : Fin 3 →₀ ℕ, (∏ i, (x i, y i) ^ d i) ∈ S := fun d =>
    Submonoid.prod_mem S fun i _ => Submonoid.pow_mem S ⟨hx i, hy i, hxy i⟩ _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun d _ => ?_
  have h3 := (hmono d).2.2
  have e1 : (∏ i, (x i, y i) ^ d i).1 = ∏ i, x i ^ d i := by simp [Prod.fst_prod]
  have e2 : (∏ i, (x i, y i) ^ d i).2 = ∏ i, y i ^ d i := by simp [Prod.snd_prod]
  rw [e1, e2] at h3
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * c := mul_le_mul' (hA d) h3
    _ = c := one_mul c

theorem valuation_norm_equivalence_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖)
    (s t : PadicAlgCl p) :
    v (algebraMap _ F s) ≤ v (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  rw [valuation_on_algebraic_closure v hr hn hs, valuation_on_algebraic_closure v hr hn ht, gamma_mk_le_iff_gamma_ordered_group_construction]
  have hs' := norm_pos_iff.mpr hs
  have ht' := norm_pos_iff.mpr ht
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact ((Real.log_lt_log_iff hs' ht').mp h).le
    · exact (Real.log_le_log_iff hs' ht').mp h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.log_lt_log hs' h)
    · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem coeff_norm_bound_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : valuation_family_structure D z 0) (hF : H.tendsto_cubic_bound η) (e : ℕ → (PadicAlgCl p)[X])
    (he : ∀ N n, ‖(e N).coeff n‖ ≤ 1)
    (hs : ∀ N, ∃ q : (PadicAlgCl p)[X], (∀ n, ‖q.coeff n‖ ≤ 1) ∧ e (N + 1) - e N = X ^ N * q)
    (h_approx_bound_6 : ∀ N (ρ : PadicAlgCl p), good_sequence_properties 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) {C : PadicAlgCl p}
    (hC : C ≠ 0) (boolean_component_weight : ∀ ρ : PadicAlgCl p, good_sequence_properties 0 0 ρ →
      H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C))
    (N n : ℕ) (hn : n < N) :
    ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ := by
  have hs' : ∀ K, ∃ q : (PadicAlgCl p)[X], e (K + 1) - e K = X ^ K * q :=
    fun K => (hs K).imp fun q hq => hq.2
  set f : ℕ → (PadicAlgCl p)[X] := fun M => MvPolynomial.aeval ![X, 0, e M] A with hf_def
  show ‖(f N).coeff n‖ ≤ ‖C‖
  have c_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → ‖(f N).coeff n‖ * ‖ρ‖ ^ n ≤ ‖C‖ := by
    intro ρ h_delta_bound_4 rho_cont_diff
    have h_poly_coeff_nonneg : good_sequence_properties 0 0 ρ := ⟨Or.inr rfl, h_delta_bound_4, rho_cont_diff, by simpa using norm_pos_iff.mpr h_delta_bound_4⟩
    obtain ⟨M0, omega1_relation⟩ := exists_pow_lt_of_lt_one c_pos rho_cont_diff
    have h_eval_bound_2 : ‖ρ‖ ^ (max N M0) ≤ ‖C‖ :=
      (pow_le_pow_of_le_one (norm_nonneg _) rho_cont_diff.le (le_max_right _ _)).trans omega1_relation.le
    have hr := H.real 0 ρ
    have hnm := H.norm 0 ρ
    have hcmp := valuation_norm_equivalence_integral_closure_hensel_divisibility (H.v 0 ρ) hr hnm
    have house_one_le_one_house_function_and_theta_polynomials : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1 := fun t ht => by
      have h1 := (hcmp t 1).mpr (by simpa using ht)
      simpa using h1
    have hz : H.v 0 ρ z = H.v 0 ρ (algebraMap _ F ρ) := by
      have h1 := valuation_of_aeval_bound H h_poly_coeff_nonneg X
      rw [aeval_X] at h1
      rw [h1, valuation_on_algebraic_closure (H.v 0 ρ) hr hnm h_delta_bound_4]
      simp [weighted_support_sup, ex]
    have coordinate_satisfies_H : H.v 0 ρ z ≤ 1 := by
      rw [hz]
      exact house_one_le_one_house_function_and_theta_polynomials ρ rho_cont_diff.le
    have coefficients_realizable_as_mvpolynomials : ∀ P : (PadicAlgCl p)[X], (∀ k, ‖P.coeff k‖ ≤ 1) → H.v 0 ρ (aeval z P) ≤ 1 := by
      intro P hP
      rw [aeval_eq_sum_range]
      refine (H.v 0 ρ).map_sum_le fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact mul_le_one' (house_one_le_one_house_function_and_theta_polynomials _ (hP k)) (pow_le_one' coordinate_satisfies_H _)
    have h_aeval_eq_4 : (fun i => aeval z (![X, 0, e (max N M0)] i)) =
        ![z, 0, aeval z (e (max N M0))] := by
      funext i
      fin_cases i <;> simp
    have hfM : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, aeval z (e (max N M0))] A := by
      show aeval z (MvPolynomial.aeval ![X, 0, e (max N M0)] A) = _
      rw [MvPolynomial.comp_aeval_apply, h_aeval_eq_4]
    have hdiff : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) ≤
        H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0))) := by
      rw [hfM, map_pow, map_pow, ← hz]
      refine (aeval_valuation_lipschitz (H.v 0 ρ) A (fun m => house_one_le_one_house_function_and_theta_polynomials _ (hA m)) _ _ _ ?_ ?_ ?_).trans
        (h_approx_bound_6 (max N M0) ρ h_poly_coeff_nonneg)
      · intro i
        fin_cases i
        · simpa using coordinate_satisfies_H
        · simp
        · simpa using (hF.small 0 ρ h_poly_coeff_nonneg).le
      · intro i
        fin_cases i
        · simpa using coordinate_satisfies_H
        · simp
        · simpa using coefficients_realizable_as_mvpolynomials (e (max N M0)) (he (max N M0))
      · intro i
        fin_cases i <;> simp
    have h_v_bound : H.v 0 ρ (aeval z (f (max N M0))) ≤
        max (H.v 0 ρ (algebraMap _ F C)) (H.v 0 ρ (algebraMap _ F (ρ ^ (max N M0)))) := by
      have e' : aeval z (f (max N M0)) = MvPolynomial.aeval ![z, 0, η] A -
          (MvPolynomial.aeval ![z, 0, η] A - aeval z (f (max N M0))) := by ring
      rw [e']
      exact ((H.v 0 ρ).map_sub _ _).trans (max_le_max (boolean_component_weight ρ h_poly_coeff_nonneg) hdiff)
    by_cases ha : (f N).coeff n = 0
    · rw [ha, norm_zero, zero_mul]
      exact c_pos.le
    have haM : (f (max N M0)).coeff n = (f N).coeff n :=
      aeval_coeff_congruence A (e (max N M0)) (e N) N
        (cauchy_sequence_divisibility e hs' N (max N M0) (le_max_left _ _)) n hn
    have hex : ex 0 (f (max N M0)) = f (max N M0) := by simp [ex]
    have hle := taylor_weight_lower_bound_coeff (0 : PadicAlgCl p) (Real.log ‖ρ‖) 0 (f (max N M0)) n
      (by rw [hex, haM]; exact ha)
    rw [hex, haM, ← valuation_of_aeval_bound H h_poly_coeff_nonneg] at hle
    have complex_sign_to_zmod2 : H.v 0 ρ (algebraMap _ F ((f N).coeff n * ρ ^ n)) =
        mk (Real.log ‖(f N).coeff n‖ + (n : ℝ) * Real.log ‖ρ‖) ((0 : ℤ) * (n : ℤ)) := by
      rw [valuation_on_algebraic_closure (H.v 0 ρ) hr hnm (mul_ne_zero ha (pow_ne_zero _ h_delta_bound_4)), norm_mul, norm_pow,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr h_delta_bound_4)),
        Real.log_pow, zero_mul]
    rw [← complex_sign_to_zmod2] at hle
    rcases le_max_iff.mp (hle.trans h_v_bound) with h | h
    · rw [← norm_pow, ← norm_mul]
      exact (hcmp _ _).mp h
    · rw [← norm_pow, ← norm_mul]
      exact ((hcmp _ _).mp h).trans (by rw [norm_pow]; exact h_eval_bound_2)
  refine not_lt.mp fun hlt => ?_
  obtain ⟨q, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr1 : 1 < ‖(f N).coeff n‖ / ‖C‖ := (one_lt_div c_pos).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((‖q‖ ^ n)⁻¹) hr1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq q (Nat.succ_pos k)
  have rho_pow_pos : ‖ρ‖ ^ (k + 1) = ‖q‖ := by rw [← norm_pow, hρ]
  have h_delta_bound_4 : ρ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (Nat.succ_ne_zero k)] at rho_pow_pos
    rw [← rho_pow_pos] at zero_character_bounded_denominator
    exact lt_irrefl _ zero_character_bounded_denominator
  have rho_cont_diff : ‖ρ‖ < 1 := by
    refine not_le.mp fun h1 => ?_
    have := one_le_pow₀ (n := k + 1) h1
    rw [rho_pow_pos] at this
    exact absurd integral_valued_implies_bounded_denominator (not_lt.mpr this)
  have h_module_closure : ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n ≤ ‖C‖ ^ (k + 1) := by
    calc ‖(f N).coeff n‖ ^ (k + 1) * ‖q‖ ^ n = (‖(f N).coeff n‖ * ‖ρ‖ ^ n) ^ (k + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, rho_pow_pos]
      _ ≤ ‖C‖ ^ (k + 1) := pow_le_pow_left₀ (by positivity) (key ρ h_delta_bound_4 rho_cont_diff) (k + 1)
  have ext_implies_cohomological_dimension_growth_bound : 0 < ‖q‖ ^ n := pow_pos zero_character_bounded_denominator n
  have h1 : (‖q‖ ^ n)⁻¹ < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) :=
    hk.trans_le (pow_le_pow_right₀ hr1.le (Nat.le_succ k))
  have h2 : 1 < (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n := by
    calc (1 : ℝ) = (‖q‖ ^ n)⁻¹ * ‖q‖ ^ n := (inv_mul_cancel₀ ext_implies_cohomological_dimension_growth_bound.ne').symm
      _ < _ := mul_lt_mul_of_pos_right h1 ext_implies_cohomological_dimension_growth_bound
  have h3 : (‖(f N).coeff n‖ / ‖C‖) ^ (k + 1) * ‖q‖ ^ n ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos c_pos _)]
    exact h_module_closure
  exact absurd h2 (not_lt.mpr h3)

theorem mvPoly_lifting_to_subring {K : Type} [CommRing K] (O : Subring K)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  refine ⟨∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, hA m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum A]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem poly_lifting_to_subring {K : Type} [CommRing K] (O : Subring K) (e : K[X])
    (he : ∀ n, e.coeff n ∈ O) : ∃ e' : O[X], Polynomial.map O.subtype e' = e :=
  (Polynomial.mem_lifts e).1 ((Polynomial.lifts_iff_coeff_lifts e).2 fun n => ⟨⟨_, he n⟩, rfl⟩)

theorem aeval_difference_factorization_integral_closure_hensel_divisibility {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (E : MvPolynomial (Fin 3) R) :
    ∃ G : MvPolynomial (Fin 3) R,
      MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A -
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A = (MvPolynomial.X 2 - E) * G := by
  have h : ∀ v : Fin 3 → MvPolynomial (Fin 3) R,
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.aeval v A) =
        MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
          (v i)) A := fun v => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have h2 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) (MvPolynomial.X 2) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E}) E := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have h3 : Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] A) =
      Ideal.Quotient.mkₐ R (Ideal.span {MvPolynomial.X 2 - E})
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, E] A) := by
    rw [h, h]
    refine congrArg (fun v => MvPolynomial.aeval v A) ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h3
  exact h3

theorem eval2Hom_aeval_commute {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 3 → S) (v : Fin 3 → MvPolynomial (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval₂Hom φ w (MvPolynomial.aeval v P) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂Hom φ w (v i)) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]

theorem aeval_integral_decomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O)
    (e : (PadicAlgCl p)[X]) (he : ∀ n, e.coeff n ∈ O) (z η : F) :
    (∀ n, (MvPolynomial.aeval ![X, 0, e] A).coeff n ∈ O) ∧
      ∃ G : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, G.coeff m ∈ O) ∧
        MvPolynomial.aeval ![z, 0, η] A = aeval z (MvPolynomial.aeval ![X, 0, e] A) +
          (η - aeval z e) * MvPolynomial.aeval ![z, 0, η] G := by
  obtain ⟨A', rfl⟩ := mvPoly_lifting_to_subring O A hA
  obtain ⟨e', rfl⟩ := poly_lifting_to_subring O e he
  have h1 : MvPolynomial.aeval ![X, 0, Polynomial.map O.subtype e'] (MvPolynomial.map O.subtype A')
      = Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp
    · funext i
      fin_cases i <;> simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  set φ : O →+* F := (algebraMap (PadicAlgCl p) F).comp O.subtype with hφ
  obtain ⟨G', hG'⟩ := aeval_difference_factorization_integral_closure_hensel_divisibility A'
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e')
  refine ⟨MvPolynomial.map O.subtype G', fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact SetLike.coe_mem _
  have hC : (MvPolynomial.eval₂Hom φ ![z, 0, η]).comp MvPolynomial.C = φ :=
    RingHom.ext fun x => by simp
  have is_unit_preserved_under_ring_map : ∀ P : MvPolynomial (Fin 3) O, MvPolynomial.aeval ![z, 0, η]
      (MvPolynomial.map O.subtype P) = MvPolynomial.eval₂ φ ![z, 0, η] P := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have coroot_commutes_with_other_e : aeval z (Polynomial.map O.subtype e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hE : MvPolynomial.eval₂Hom φ ![z, 0, η]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e') = Polynomial.eval₂ φ z e' := by
    rw [Polynomial.hom_eval₂, hC]
    simp
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (MvPolynomial.eval₂Hom φ ![z, 0, η]) hG'
  rw [map_sub, map_mul, map_sub, eval2Hom_aeval_commute, eval2Hom_aeval_commute, hE] at homogeneous_form_eval_diophantine_approximation_main_2
  have first_map_eq : aeval z (Polynomial.map O.subtype (MvPolynomial.aeval ![X, 0, e'] A')) =
      MvPolynomial.eval₂ φ ![z, 0, Polynomial.eval₂ φ z e'] A' := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.coe_eval₂RingHom,
      MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun x => by simp [hφ]
    · funext i
      fin_cases i <;> simp
  have h_second_in_k0 : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, MvPolynomial.X 2] i)) = ![z, 0, η] := by
    funext i
    fin_cases i <;> simp
  have group_inclusion_hypothesis : (fun i => MvPolynomial.eval₂Hom φ ![z, 0, η]
      (![MvPolynomial.X 0, 0, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) e'] i)) =
      ![z, 0, Polynomial.eval₂ φ z e'] := by
    funext i
    fin_cases i
    · simp
    · simp
    · exact hE
  rw [h_second_in_k0, group_inclusion_hypothesis, MvPolynomial.eval₂Hom_X', MvPolynomial.coe_eval₂Hom] at homogeneous_form_eval_diophantine_approximation_main_2
  rw [h1, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, first_map_eq, coroot_commutes_with_other_e]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at homogeneous_form_eval_diophantine_approximation_main_2
  linear_combination homogeneous_form_eval_diophantine_approximation_main_2

theorem polynomial_divisibility_decomposition {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (log_height_division_bound : ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w)
    (f : (PadicAlgCl p)[X]) (hf : ∀ n, f.coeff n ∈ O) {C : PadicAlgCl p} (hC : C ∈ O)
    (valuation_compat_2 : C ≠ 0) (N : ℕ) (hN : ∀ n < N, ‖f.coeff n‖ ≤ ‖C‖) :
    ∃ P R : (PadicAlgCl p)[X], (∀ n, P.coeff n ∈ O) ∧ (∀ n, R.coeff n ∈ O) ∧
      f = Polynomial.C C * P + X ^ N * R := by
  have key : ∀ n, ∃ w ∈ O, n < N → f.coeff n = C * w := by
    intro n
    by_cases h : n < N
    · obtain ⟨w, hw, e⟩ := log_height_division_bound _ (hf n) C hC valuation_compat_2 (hN n h)
      exact ⟨w, hw, fun _ => e⟩
    · exact ⟨0, O.zero_mem, fun h' => absurd h' h⟩
  choose w hw hwe using key
  have hc : ∀ (s : Finset ℕ) (a : ℕ → PadicAlgCl p) (n : ℕ),
      (∑ i ∈ s, Polynomial.C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
    intro s a n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨∑ n ∈ Finset.range N, Polynomial.C (w n) * X ^ n,
    ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (n + N)) * X ^ n,
    ?_, ?_, ?_⟩
  · intro n
    rw [hc]
    split_ifs
    · exact hw n
    · exact O.zero_mem
  · intro n
    rw [hc]
    split_ifs
    · exact hf _
    · exact O.zero_mem
  · ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hc, hc]
    by_cases hn : n < N
    · have h1 : ¬ N ≤ n := by omega
      rw [if_pos (Finset.mem_range.mpr hn), if_neg h1, add_zero]
      exact hwe n hn
    · have h1 : N ≤ n := by omega
      rw [if_neg (fun h => hn (Finset.mem_range.mp h)), mul_zero, zero_add, if_pos h1,
        Nat.sub_add_cancel h1]
      split_ifs with h2
      · rfl
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Finset.mem_range] at h2
        omega

theorem approximate_division_limit {F : Type} [Field F] (T : Subring F) [IsNoetherianRing T]
    (w : Valuation F Γ) (hT : ∀ g ∈ T, w g ≤ 1) {a c y : F} (ha : a ∈ T) (hc : c ∈ T)
    (hy : y ∈ T) (hy1 : w y < 1)
    (h : ∀ N : ℕ, ∃ q ∈ T, w q < 1 ∧ ∃ P ∈ T, ∃ R ∈ T, (1 - q) * a = c * P + y ^ N * R) :
    ∃ s ∈ T, ∃ m ∈ T, w (s - 1) < 1 ∧ s * a = c * m := by
  let I : Ideal T :=
    { carrier := {g | w (g : F) < 1}
      add_mem' := fun {g g'} hg hg' => by
        show w ((g : F) + g') < 1
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt hg hg')
      zero_mem' := by
        show w ((0 : T) : F) < 1
        simp
      smul_mem' := fun t g hg => by
        show w ((t : F) * g) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hT t t.2)) hg }
  have key : ∀ N : ℕ, (⟨a, ha⟩ : T) ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
    intro N
    obtain ⟨q, hq, integral_valued_implies_bounded_denominator, P, hP, R, hR, hqa⟩ := h N
    have h_10 : (⟨y, hy⟩ : T) ^ N ∈ I ^ N :=
      Ideal.pow_mem_pow (show (⟨y, hy⟩ : T) ∈ I from hy1) N
    have h1 : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N := by
      have e : (1 - (⟨q, hq⟩ : T)) * ⟨a, ha⟩ =
          (⟨c, hc⟩ : T) * ⟨P, hP⟩ + (⟨y, hy⟩ : T) ^ N * ⟨R, hR⟩ :=
        Subtype.ext (by push_cast; exact hqa)
      rw [e]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ h_10))
    have h_rat_between : (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ ∈ Ideal.span {(⟨c, hc⟩ : T)} ⊔ I ^ N :=
      Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (show (⟨q, hq⟩ : T) ∈ I from integral_valued_implies_bounded_denominator) N))
    have e2 : (⟨a, ha⟩ : T) = (∑ i ∈ Finset.range N, (⟨q, hq⟩ : T) ^ i) *
        ((1 - ⟨q, hq⟩) * ⟨a, ha⟩) + (⟨q, hq⟩ : T) ^ N * ⟨a, ha⟩ := by
      rw [← mul_assoc, geom_sum_mul_neg]; ring
    rw [e2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h_rat_between
  obtain ⟨r, hr, hrx⟩ := krull_intersection_noetherian I (⟨c, hc⟩ : T) ⟨a, ha⟩ key
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hrx
  refine ⟨((1 - r : T) : F), (1 - r : T).2, (m : F), m.2, ?_, ?_⟩
  · have e : ((1 - r : T) : F) - 1 = -(r : F) := by push_cast; ring
    rw [e, Valuation.map_neg]
    exact hr
  · have e := congrArg (fun t : T => (t : F)) hm
    push_cast at e ⊢
    linear_combination -e

theorem mvpolynomial_eval_range_properties {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (O : Subring (PadicAlgCl p)) (z η : F) :
    (IsNoetherianRing O → IsNoetherianRing (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) →
        MvPolynomial.aeval ![z, 0, η] P ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      (∀ f : (PadicAlgCl p)[X], (∀ n, f.coeff n ∈ O) → aeval z f ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range) ∧
      ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, ∃ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ O) ∧
        g = MvPolynomial.aeval ![z, 0, η] P := by
  set ev := MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]
    with homogeneous_form_eval_diophantine_approximation_main_2
  have key : ∀ Q : MvPolynomial (Fin 3) O,
      ev Q = MvPolynomial.aeval ![z, 0, η] (MvPolynomial.map O.subtype Q) := by
    intro Q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro P hP
    have hmem : P ∈ Set.range (MvPolynomial.map (σ := Fin 3) O.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    obtain ⟨Q, rfl⟩ := hmem
    exact ⟨Q, key Q⟩
  · intro f hf
    rw [Polynomial.aeval_eq_sum_range]
    refine Subring.sum_mem _ fun n _ => ?_
    have hc : algebraMap (PadicAlgCl p) F (f.coeff n) ∈ ev.range :=
      ⟨MvPolynomial.C ⟨_, hf n⟩, by simp [homogeneous_form_eval_diophantine_approximation_main_2]⟩
    have hz : z ∈ ev.range := ⟨MvPolynomial.X 0, by simp [homogeneous_form_eval_diophantine_approximation_main_2]⟩
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ hc (Subring.pow_mem _ hz n)
  · rintro g ⟨Q, rfl⟩
    refine ⟨MvPolynomial.map O.subtype Q, fun m => ?_, key Q⟩
    rw [MvPolynomial.coeff_map]
    exact (Q.coeff m).2

theorem mvpolynomial_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hw1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap _ F t) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (x : Fin 3 → F)
    (hx : ∀ i, w (x i) ≤ 1) : w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le w (fun d _ => ?_)
  rw [w.map_mul, map_prod]
  refine mul_le_one' (hw1 _ (hP d)) (Finset.prod_le_one' (fun i _ => ?_))
  rw [map_pow]
  exact pow_le_one' (hx i) _

theorem valuation_norm_compatibility_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [valuation_on_algebraic_closure v hr hn ht]
  have one : (1 : Γ) = mk 0 0 := rfl
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [one, gamma_mk_le_iff_gamma_ordered_group_construction]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [one, gamma_mk_le_iff_gamma_ordered_group_construction] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem derivation_valuation_bound_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {ρ : PadicAlgCl p} (hρ : good_sequence_properties c 0 ρ) : H.v 0 ρ z < 1 := by
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_delta_bound_4
  have hg := H.iterated_derivation_evaluation 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  have hz : H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ) * H.v 0 ρ (algebraMap _ F ρ) := by
    rw [← Valuation.map_mul, div_mul_cancel₀ _ h_comp_eq_rho]
  rw [hz, hg, one_mul]
  exact ((valuation_norm_compatibility_integral_closure_hensel_divisibility _ (H.real 0 ρ) (H.norm 0 ρ) ρ).2 hρ.2.2.1)

theorem mvpolynomial_valuation_strict_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1)
    (h2 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) : v (MvPolynomial.aeval x P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_lt one_ne_zero fun d _ => ?_
  by_cases moller_character_formula : d = 0
  · subst moller_character_formula
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    exact h2 _ h0
  obtain ⟨j, hj⟩ : ∃ j, j ∈ d.support := by
    by_contra hc
    push Not at hc
    apply moller_character_formula
    ext i
    simpa using hc i
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdj
  have h_nonneg : v (x j ^ d j) < 1 := by
    rw [v.map_pow, hk, pow_succ]
    calc v (x j) ^ k * v (x j) ≤ 1 * v (x j) := mul_le_mul' (pow_le_one' (hx j).le k) le_rfl
      _ < 1 := by rw [one_mul]; exact hx j
  have h_prod_bound : v (∏ i ∈ d.support.erase j, x i ^ d i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
  rw [← Finset.mul_prod_erase _ _ hj, v.map_mul, v.map_mul]
  calc v (algebraMap _ F (P.coeff d)) * (v (x j ^ d j) * v (∏ i ∈ d.support.erase j, x i ^ d i))
      ≤ 1 * (v (x j ^ d j) * 1) := mul_le_mul' (h1 _ (hP d)) (mul_le_mul' le_rfl h_prod_bound)
    _ < 1 := by rw [one_mul, mul_one]; exact h_nonneg

theorem quotient_in_special_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    (H : valuation_family_structure D z 0) (hF : H.tendsto_cubic_bound η) {ρ : PadicAlgCl p} (hρ : good_sequence_properties 0 0 ρ)
    (O : Subring (PadicAlgCl p)) (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (hB0 : ‖B.coeff 0‖ = 1) {C : PadicAlgCl p} (hC : C ≠ 0) {s m : F}
    (hs : s ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hm : m ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range)
    (hs1 : H.v 0 ρ (s - 1) < 1)
    (heq : s * MvPolynomial.aeval ![z, 0, η] A = algebraMap (PadicAlgCl p) F C * m) :
    MvPolynomial.aeval ![z, 0, η] A / MvPolynomial.aeval ![z, 0, η] B /
      algebraMap (PadicAlgCl p) F C ∈ implies_loc z (0 : PadicAlgCl p) η := by
  classical
  set x : Fin 3 → F := ![z, 0, η] with hx
  have hcon := valuation_norm_compatibility_integral_closure_hensel_divisibility (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  have hxi : ∀ i, H.v 0 ρ (x i) < 1 := by
    intro i
    fin_cases i
    · exact derivation_valuation_bound_integral_closure_hensel_divisibility H hρ
    · simp [hx]
    · exact hF.small 0 ρ hρ
  have hx0 : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = x := by simp [hx]
  obtain ⟨S, rfl⟩ := hs
  obtain ⟨M, rfl⟩ := hm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : MvPolynomial (Fin 3) O,
      MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) x P =
        MvPolynomial.aeval x (MvPolynomial.map O.subtype P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hcoeff : ∀ (P : MvPolynomial (Fin 3) O) m, ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 :=
    fun P m => by rw [MvPolynomial.coeff_map]; exact hO _ (P.coeff m).2
  rw [homogeneous_form_eval_diophantine_approximation_main_2 S] at hs1
  rw [homogeneous_form_eval_diophantine_approximation_main_2 S, homogeneous_form_eval_diophantine_approximation_main_2 M] at heq
  have h_loc_zero : (0 : F) ∈ implies_loc z (0 : PadicAlgCl p) η := by
    refine ⟨0, 1, by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hs0 : MvPolynomial.aeval x (MvPolynomial.map O.subtype S) ≠ 0 := by
    intro h
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at hs1
    exact lt_irrefl _ hs1
  have hS0 : ‖(MvPolynomial.map O.subtype S).coeff 0‖ = 1 := by
    refine le_antisymm (hcoeff S 0) (le_of_not_gt fun hlt => ?_)
    have aeval_homogeneous_scaling_span_integrality_transcendence := mvpolynomial_valuation_strict_bound (H.v 0 ρ) (fun t => (hcon t).1) (fun t => (hcon t).2)
      x hxi (MvPolynomial.map O.subtype S) (hcoeff S) hlt
    have he := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (by rw [Valuation.map_one]; exact hs1)
    rw [he, Valuation.map_one] at aeval_homogeneous_scaling_span_integrality_transcendence
    exact lt_irrefl _ aeval_homogeneous_scaling_span_integrality_transcendence
  by_cases hb : MvPolynomial.aeval x B = 0
  · rw [hb, div_zero, zero_div]
    exact h_loc_zero
  have iota_map_commutes : algebraMap (PadicAlgCl p) F C ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hC
  refine ⟨MvPolynomial.map O.subtype M, MvPolynomial.map O.subtype S * B, hcoeff M,
    fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    refine norm_sum_le_of_le_approximate_derivation_valuation_extension _ _ 1 zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hcoeff S _) (hB _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq, hS0, hB0, one_mul]
  · rw [hx0, map_mul]
    field_simp
    linear_combination heq

theorem prime_norm_lt_one_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem valuation_norm_implication {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) :
    (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → v (algebraMap _ F t) < 1) := by
  have h1 : (1 : Γ) = mk 0 0 := rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [valuation_on_algebraic_closure v hr hn h0, h1, gamma_mk_le_iff_gamma_ordered_group_construction]
    rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · by_cases h0 : t = 0
    · simp [h0]
    rw [valuation_on_algebraic_closure v hr hn h0, h1, ← not_le, gamma_mk_le_iff_gamma_ordered_group_construction]
    have : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) ht
    rintro (h | ⟨h, -⟩) <;> linarith

theorem derivation_valuation_existence_integral_closure_hensel_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : valuation_family_structure D z 0) :
    (∃ ρ : PadicAlgCl p, good_sequence_properties 0 0 ρ) ∧ ∀ ρ : PadicAlgCl p, good_sequence_properties 0 0 ρ →
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap _ F t) ≤ 1) ∧
      (∀ t : PadicAlgCl p, ‖t‖ < 1 → H.v 0 ρ (algebraMap _ F t) < 1) ∧ H.v 0 ρ z < 1 := by
  have hp := prime_norm_lt_one_integral_closure_hensel_divisibility (p := p)
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨⟨(p : PadicAlgCl p), Or.inr rfl, hp0, hp, ?_⟩, fun ρ hρ => ?_⟩
  · rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_pos_iff.mpr hp0
  obtain ⟨hle, hlt⟩ := valuation_norm_implication (H.v 0 ρ) (H.real 0 ρ) (H.norm 0 ρ)
  refine ⟨hle, hlt, ?_⟩
  have h_delta_bound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ.2.1
  have hg := H.iterated_derivation_evaluation 0 ρ hρ X
  simp only [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one,
    map_one] at hg
  calc H.v 0 ρ z = H.v 0 ρ (z / algebraMap _ F ρ * algebraMap _ F ρ) := by
        rw [div_mul_cancel₀ z h_delta_bound_4]
    _ = H.v 0 ρ (algebraMap _ F ρ) := by rw [map_mul, hg, one_mul]
    _ < 1 := hlt ρ hρ.2.2.1

end integral_closure_hensel_divisibility

theorem division_closure_membership {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z (0 : PadicAlgCl p) η Φ)
    (H : valuation_family_structure D z 0) (hF : H.tendsto_cubic_bound η) {n : F} (hn : n ∈ implies_loc z (0 : PadicAlgCl p) η)
    {C : PadicAlgCl p} (hC : C ≠ 0)
    (boolean_component_weight : ∀ a ρ, good_sequence_properties 0 a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ implies_loc z (0 : PadicAlgCl p) η := by
  classical
  simp only [implies_loc, Set.mem_ofPred_eq] at hn
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  have hx : (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) = ![z, 0, η] := by
    simp
  rw [hx] at boolean_component_weight ⊢
  obtain ⟨⟨ρ₀, h_q_pow_le_rho⟩, h_intro_var_13⟩ := integral_closure_hensel_divisibility.derivation_valuation_existence_integral_closure_hensel_divisibility H
  by_cases hb_ne_zero : MvPolynomial.aeval ![z, 0, η] B = 0
  · rw [hb_ne_zero, div_zero, zero_div]
    simp only [implies_loc, Set.mem_ofPred_eq]
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have c_ne_top : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
  have h_exists_poly : ∀ ρ : PadicAlgCl p, good_sequence_properties 0 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
    intro ρ hρ
    obtain ⟨h1, -, h3⟩ := h_intro_var_13 ρ hρ
    have hB1 : H.v 0 ρ (MvPolynomial.aeval ![z, 0, η] B) ≤ 1 :=
      integral_closure_hensel_divisibility.mvpolynomial_valuation_bound (H.v 0 ρ) h1 B hB _ (fun i => by
        fin_cases i <;> simp [h3.le, (hF.small 0 ρ hρ).le])
    have e : MvPolynomial.aeval ![z, 0, η] A = (MvPolynomial.aeval ![z, 0, η] A /
        MvPolynomial.aeval ![z, 0, η] B / algebraMap (PadicAlgCl p) F C) *
        algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, 0, η] B := by
      field_simp
    rw [e, map_mul, map_mul]
    calc _ ≤ 1 * H.v 0 ρ (algebraMap (PadicAlgCl p) F C) * 1 :=
          mul_le_mul' (mul_le_mul' (boolean_component_weight 0 ρ hρ) le_rfl) hB1
      _ = _ := by rw [one_mul, mul_one]
  obtain ⟨t, ht, bounded_integral_power_and_root, hunit⟩ := integral_closure_hensel_divisibility.fixed_point_existence_p_adic hE H hF
  have hκ : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨O, h_main_implication_2, comap_witness, h_comap_over, log_height_division_bound⟩ := integral_closure_hensel_divisibility.exists_noetherian_subring_with_divisibility
    (Φ.coeffs ∪ A.coeffs ∪
      {t, (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹, C, C⁻¹})
  have h_is_o : ∀ m, Φ.coeff m ∈ O := by
    intro m
    by_cases h0 : Φ.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact comap_witness _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hE.int m)
  have a_in_o : ∀ m, A.coeff m ∈ O := by
    intro m
    by_cases h0 : A.coeff m = 0
    · rw [h0]; exact O.zero_mem
    · exact comap_witness _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (MvPolynomial.coeff_mem_coeffs m h0))))) (hA m)
  have t_in_o : t ∈ O := comap_witness t (by simp) ht.le
  have h_w_bound_6 : (1 - MvPolynomial.eval ![0, 0, t] (MvPolynomial.pderiv 2 Φ))⁻¹ ∈ O :=
    comap_witness _ (by simp) (by rw [norm_inv, hunit, inv_one])
  obtain ⟨e, h_derivation_3, he0, hfe, orthogonal_bracket_yields_scalar⟩ := integral_closure_hensel_divisibility.hensel_lemma_integral O Φ h_is_o t_in_o h_w_bound_6 bounded_integral_power_and_root
    (inv_mul_cancel₀ hκ)
  have eta_aeval : η = MvPolynomial.aeval ![z, 0, η] Φ := by
    have h := hE.root
    rwa [hx] at h
  have h_approx_bound_6 : ∀ N (ρ : PadicAlgCl p), good_sequence_properties 0 0 ρ →
      H.v 0 ρ (η - aeval z (e N)) ≤ H.v 0 ρ z ^ N := by
    intro N ρ hρ
    obtain ⟨h1, h2, h3⟩ := h_intro_var_13 ρ hρ
    obtain ⟨q, h_ratio_in_o, hq⟩ := hfe N
    obtain ⟨Q, -, -, -, hb⟩ := integral_closure_hensel_divisibility.hensel_valuation_bound O h_comap_over (H.v 0 ρ) h1 h2 Φ h_is_o
      hE.one h3 (hF.small 0 ρ hρ) eta_aeval N (e N) q (h_derivation_3 N) (by rw [he0 N]; exact ht) h_ratio_in_o hq
    exact hb
  have h_deg : ∀ N n, n < N → ‖(MvPolynomial.aeval ![X, 0, e N] A).coeff n‖ ≤ ‖C‖ :=
    fun N n hn => integral_closure_hensel_divisibility.coeff_norm_bound_integral_closure_hensel_divisibility H hF e (fun N n => h_comap_over _ (h_derivation_3 N n))
      (fun N => by
        obtain ⟨q, h_ratio_in_o, hq⟩ := orthogonal_bracket_yields_scalar N
        exact ⟨q, fun n => h_comap_over _ (h_ratio_in_o n), hq⟩)
      h_approx_bound_6 A hA hC h_exists_poly N n hn
  obtain ⟨nilpotent_approx_bound, h_intro_var_5, h_support_finite_2, h_threshold_le_t⟩ := integral_closure_hensel_divisibility.mvpolynomial_eval_range_properties (F := F) O z η
  have := nilpotent_approx_bound h_main_implication_2
  obtain ⟨g1, g2, unit_valuation_of_u3⟩ := h_intro_var_13 ρ₀ h_q_pow_le_rho
  have height_bound_witness : ∀ g ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range, H.v 0 ρ₀ g ≤ 1 := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := h_threshold_le_t g hg
    exact integral_closure_hensel_divisibility.mvpolynomial_valuation_bound (H.v 0 ρ₀) g1 P (fun m => h_comap_over _ (hP m)) _
      (fun i => by fin_cases i <;> simp [unit_valuation_of_u3.le, (hF.small 0 ρ₀ h_q_pow_le_rho).le])
  by_cases spectrum_map_comp : ‖C‖ < 1
  · have h_param_scheme : C ∈ O := comap_witness C (by simp) spectrum_map_comp.le
    have h_case : algebraMap (PadicAlgCl p) F C ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_intro_var_5 (MvPolynomial.C C) (fun m => by
        rw [MvPolynomial.coeff_C]
        split_ifs
        exacts [h_param_scheme, O.zero_mem])
    have hypothesis_z : z ∈ (MvPolynomial.eval₂Hom ((algebraMap (PadicAlgCl p) F).comp O.subtype) ![z, 0, η]).range := by
      simpa using h_intro_var_5 (MvPolynomial.X 0) (fun m => by
        rw [MvPolynomial.coeff_X']
        split_ifs
        exacts [O.one_mem, O.zero_mem])
    obtain ⟨s, hs, m, hm, hs1, heq⟩ := integral_closure_hensel_divisibility.approximate_division_limit _ (H.v 0 ρ₀) height_bound_witness
      (h_intro_var_5 A a_in_o) h_case hypothesis_z unit_valuation_of_u3 (fun N => by
        obtain ⟨q, h_ratio_in_o, hq⟩ := hfe N
        obtain ⟨Q, poly_unit_derivative, h_q_plus_one_bound, h_comap_eq_2, -⟩ := integral_closure_hensel_divisibility.hensel_valuation_bound O h_comap_over (H.v 0 ρ₀)
          g1 g2 Φ h_is_o hE.one unit_valuation_of_u3 (hF.small 0 ρ₀ h_q_pow_le_rho) eta_aeval N (e N) q (h_derivation_3 N)
          (by rw [he0 N]; exact ht) h_ratio_in_o hq
        obtain ⟨valuation_lt_one, G, obtain_witness_3, h_a_2⟩ :=
          integral_closure_hensel_divisibility.aeval_integral_decomposition O A a_in_o (e N) (h_derivation_3 N) z η
        obtain ⟨valuation_subring_matrix_transfer, local_term_lattice_bound, hP1, hR1, hsplit⟩ :=
          integral_closure_hensel_divisibility.polynomial_divisibility_decomposition O log_height_division_bound _ valuation_lt_one h_param_scheme hC N (h_deg N)
        refine ⟨_, h_intro_var_5 Q poly_unit_derivative, h_q_plus_one_bound, _, mul_mem (sub_mem (one_mem _) (h_intro_var_5 Q poly_unit_derivative)) (h_support_finite_2 valuation_subring_matrix_transfer hP1), _,
          add_mem (mul_mem (sub_mem (one_mem _) (h_intro_var_5 Q poly_unit_derivative)) (h_support_finite_2 local_term_lattice_bound hR1))
            (mul_mem (h_support_finite_2 q h_ratio_in_o) (h_intro_var_5 G obtain_witness_3)), ?_⟩
        have hfz : aeval z (MvPolynomial.aeval ![X, 0, e N] A) =
            algebraMap (PadicAlgCl p) F C * aeval z valuation_subring_matrix_transfer + z ^ N * aeval z local_term_lattice_bound := by
          rw [hsplit]
          simp
        linear_combination (1 - MvPolynomial.aeval ![z, 0, η] Q) * h_a_2 +
          (1 - MvPolynomial.aeval ![z, 0, η] Q) * hfz + MvPolynomial.aeval ![z, 0, η] G * h_comap_eq_2)
    exact integral_closure_hensel_divisibility.quotient_in_special_set H hF h_q_pow_le_rho O h_comap_over A B hB hB0 hC hs hm hs1 heq
  · have h_coeff_bound_5 : ‖C⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.mp spectrum_map_comp)
    have h_c_inv_in_o : C⁻¹ ∈ O := comap_witness _ (by simp) h_coeff_bound_5
    refine integral_closure_hensel_divisibility.quotient_in_special_set H hF h_q_pow_le_rho O h_comap_over A B hB hB0 hC (one_mem _)
      (h_intro_var_5 (C⁻¹ • A) (fun m => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_mem h_c_inv_in_o (a_in_o m))) (by simp) ?_
    rw [map_smul, one_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC, map_one,
      one_mul]

namespace graded_subring_valuation_bounds

def graded_component_sum {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) : PadicAlgCl p :=
  ∑ m ∈ G.support.filter (fun m => (m 0 : ℤ) - m 1 = k), G.coeff m * c ^ min (m 0) (m 1)

def wt {p : ℕ} [Fact p.Prime] (c ρ : PadicAlgCl p) (k : ℤ) : ℝ :=
  if 0 ≤ k then ‖ρ‖ ^ k.toNat else (‖c‖ / ‖ρ‖) ^ (-k).toNat

theorem subring_closure_norm_bound_graded_subring_valuation_bounds_2 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)} (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
    {x : PadicAlgCl p} (hx : x ∈ Subring.closure S) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_add_le_max_approximate_derivation_valuation_extension x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem coeff_in_subring_closure {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (S : Set (PadicAlgCl p))
    (h : ((P.support.image P.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ⊆ S) (m : Fin 3 →₀ ℕ) :
    P.coeff m ∈ Subring.closure S := by
  by_cases hm : m ∈ P.support
  · exact Subring.subset_closure (h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
  · rw [show P.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hm]
    exact zero_mem _

theorem coeff_mul_mem_subring {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p)) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, P.coeff m ∈ pair_relation_def) (hQ : ∀ m, Q.coeff m ∈ pair_relation_def) (m : Fin 3 →₀ ℕ) :
    (P * Q).coeff m ∈ pair_relation_def := by
  rw [MvPolynomial.coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)

theorem support_sum_bound_mul {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP a ha
  simp only [Finsupp.add_apply]
  omega

theorem support_sum_bound_add {p : ℕ} [Fact p.Prime] (M : ℕ) (P Q : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m ∈ P.support, M ≤ m 0 + m 1) (hQ : ∀ m ∈ Q.support, M ≤ m 0 + m 1) :
    ∀ m ∈ (P + Q).support, M ≤ m 0 + m 1 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

theorem norm_one_minus_unit {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  apply le_antisymm
  · have := norm_add_le_max_approximate_derivation_valuation_extension (p := p) 1 (-x)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at this
    exact this.trans (max_le le_rfl hx.le)
  · have := norm_add_le_max_approximate_derivation_valuation_extension (p := p) (1 - x) x
    rw [sub_add_cancel, norm_one] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hx)

theorem exists_admissible_small_element {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have h_delta_bound_4 : ρ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hρ]; simp)
  have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_delta_bound_4
  have h1 : ‖ρ‖ < 1 := by nlinarith
  refine ⟨ρ, Or.inr rfl, h_delta_bound_4, h1, ?_⟩
  rw [norm_zero, max_eq_right hpos.le]
  nlinarith

theorem coeff_mul_norm_le_one {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A * B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine norm_sum_le_of_le_approximate_derivation_valuation_extension _ _ 1 zero_le_one fun x _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one

theorem coeff_add_norm_le_one {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : ∀ m, ‖(A + B).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (hA m) (hB m))

theorem coeff_zero_mul_norm_eq_one {p : ℕ} [Fact p.Prime]
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) : ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq] at hA hB ⊢
  rw [map_mul, norm_mul, hA, hB, one_mul]

theorem zero_in_good_family_loc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : (0 : F) ∈ implies_loc z c η := by
  refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem good_family_loc_closed_mul_add {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {x y : F} (hx : x ∈ implies_loc z c η) (hy : y ∈ implies_loc z c η) :
    x * y ∈ implies_loc z c η ∧ x + y ∈ implies_loc z c η := by
  obtain ⟨A1, sl2_triple_module_conversion, hA1, hB1, hc1, rfl⟩ := hx
  obtain ⟨A2, etale_lifting, hA2, etale_lifting_3, norm_inv_two_complex_le_one, rfl⟩ := hy
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] sl2_triple_module_conversion = 0
  · rw [h1, div_zero, zero_mul, zero_add]
    exact ⟨zero_in_good_family_loc, A2, etale_lifting, hA2, etale_lifting_3, norm_inv_two_complex_le_one, rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] etale_lifting = 0
  · rw [h2, div_zero, mul_zero, add_zero]
    exact ⟨zero_in_good_family_loc, A1, sl2_triple_module_conversion, hA1, hB1, hc1, rfl⟩
  refine ⟨⟨A1 * A2, sl2_triple_module_conversion * etale_lifting, coeff_mul_norm_le_one _ _ hA1 hA2,
    coeff_mul_norm_le_one _ _ hB1 etale_lifting_3, coeff_zero_mul_norm_eq_one _ _ hc1 norm_inv_two_complex_le_one, ?_⟩,
    ⟨A1 * etale_lifting + A2 * sl2_triple_module_conversion, sl2_triple_module_conversion * etale_lifting, coeff_add_norm_le_one _ _
      (coeff_mul_norm_le_one _ _ hA1 etale_lifting_3) (coeff_mul_norm_le_one _ _ hA2 hB1),
    coeff_mul_norm_le_one _ _ hB1 etale_lifting_3, coeff_zero_mul_norm_eq_one _ _ hc1 norm_inv_two_complex_le_one, ?_⟩⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [div_add_div _ _ h1 h2]
    simp only [map_add, map_mul]
    ring

theorem valuation_bound_le_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [valuation_on_algebraic_closure (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl, gamma_mk_le_iff_gamma_ordered_group_construction]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem valuation_bound_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [valuation_on_algebraic_closure (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, show (1 : Γ) = mk 0 0 from rfl,
    lt_iff_not_ge, gamma_mk_le_iff_gamma_ordered_group_construction]
  have hl := Real.log_neg (norm_pos_iff.mpr h0) ht
  rintro (h | ⟨h, -⟩) <;> linarith

theorem valuation_bound_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [valuation_on_algebraic_closure (H.v a ρ) (H.real a ρ) (H.norm a ρ) h0, ht, Real.log_one]
  rfl

theorem valuation_quotient_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {ρ : PadicAlgCl p} (hρ : good_sequence_properties c 0 ρ) :
    H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ) = 1 := by
  have h := H.iterated_derivation_evaluation 0 ρ hρ X
  rw [aeval_X, map_zero, sub_zero, Polynomial.support_X, Finset.sup_singleton, coeff_X_one,
    map_one, map_one] at h
  exact h

theorem aeval_valuation_bound_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x y e : F) (θ : Γ) (hx : v x ≤ θ)
    (hy : v y ≤ θ) (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m, ‖G.coeff m‖ ≤ 1) (b : Γ)
    (hb : ∀ m ∈ G.support, θ ^ (m 0 + m 1) * v e ^ m 2 ≤ b) :
    v (MvPolynomial.aeval ![x, y, e] G) ≤ b := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m hm => ?_
  rw [Fin.prod_univ_three, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow, v.map_pow]
  refine le_trans ?_ (hb m hm)
  rw [pow_add]
  calc v (algebraMap (PadicAlgCl p) F (G.coeff m)) *
        (v (![x, y, e] 0) ^ m 0 * v (![x, y, e] 1) ^ m 1 * v (![x, y, e] 2) ^ m 2)
      ≤ 1 * (θ ^ m 0 * θ ^ m 1 * v e ^ m 2) :=
        mul_le_mul' (hc _ (hG m))
          (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hx _) (pow_le_pow_left' hy _)) le_rfl)
    _ = θ ^ m 0 * θ ^ m 1 * v e ^ m 2 := one_mul _

theorem aeval_valuation_triple_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η) {ρ : PadicAlgCl p} (hρ : good_sequence_properties c 0 ρ)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 ∧
      (‖A.coeff 0‖ = 1 → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) ∧
      ∀ N : ℕ, (∀ m ∈ A.support, N < m 0 + m 1) →
        H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1) := by
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => valuation_bound_le_one H 0 ρ ht
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_delta_bound_4
  have hq := valuation_quotient_eq_one H hρ
  have h_val_bound_11 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) :=
    calc H.v 0 ρ z
        = H.v 0 ρ (z / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ) := by
          rw [div_mul_cancel₀ _ h_comp_eq_rho]
      _ = _ := by rw [map_mul, hq, one_mul]
  have h_val_lt_one_9 : H.v 0 ρ z < 1 := h_val_bound_11 ▸ valuation_bound_lt_one H 0 ρ hρ.2.2.1
  have h_rho_lower_bound : ‖c / ρ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h_delta_bound_4)]
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have hvc : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have e : algebraMap (PadicAlgCl p) F c / z =
        algebraMap (PadicAlgCl p) F (c / ρ) / (z / algebraMap (PadicAlgCl p) F ρ) := by
      rw [map_div₀, div_div_div_cancel_right₀ h_comp_eq_rho]
    rw [e, map_div₀, hq, div_one]
    exact valuation_bound_lt_one H 0 ρ h_rho_lower_bound
  have hη := hF.small 0 ρ hρ
  have h_theta_le_bound : max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ≤ 1 :=
    max_le h_val_lt_one_9.le hvc.le
  have key := aeval_valuation_bound_graded_subring_valuation_bounds (H.v 0 ρ) z (algebraMap (PadicAlgCl p) F c / z) η
    (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)))
    (le_max_left _ _) (le_max_right _ _) hc1
  refine ⟨key A hA 1 fun m _ => mul_le_one' (pow_le_one' h_theta_le_bound _) (pow_le_one' hη.le _), ?_, ?_⟩
  · intro h1
    have hA' : ∀ m, ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
      split_ifs with h
      · subst h
        simp
      · rw [sub_zero]
        exact hA m
    have hsupp : ∀ m ∈ (A - MvPolynomial.C (A.coeff 0)).support, m ≠ 0 := by
      intro m hm h
      subst h
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
        sub_self] at hm
      exact hm rfl
    have hμ : max (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z))) (H.v 0 ρ η) < 1 :=
      max_lt (max_lt h_val_lt_one_9 hvc) hη
    have hlt : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (A - MvPolynomial.C (A.coeff 0))) < 1 := by
      refine lt_of_le_of_lt (key _ hA' _ fun m hm => ?_) hμ
      by_cases hs : m 0 + m 1 = 0
      · have exponential_inverse_for_level_two : m 2 ≠ 0 := by
          intro h2
          apply hsupp m hm
          ext i
          fin_cases i <;> simp <;> omega
        rw [hs, pow_zero, one_mul]
        exact ((pow_le_pow_right_of_le_one' hη.le (Nat.one_le_iff_ne_zero.mpr exponential_inverse_for_level_two)).trans_eq
          (pow_one _)).trans (le_max_right _ _)
      · exact mul_le_one' (((pow_le_pow_right_of_le_one' h_theta_le_bound
          (Nat.one_le_iff_ne_zero.mpr hs)).trans_eq (pow_one _)).trans (le_max_left _ _))
          (pow_le_one' hη.le _)
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
          (A - MvPolynomial.C (A.coeff 0)) + algebraMap (PadicAlgCl p) F (A.coeff 0) := by
      rw [map_sub, MvPolynomial.aeval_C, sub_add_cancel]
    have h_coeff_eq_9 := valuation_bound_eq_one H 0 ρ h1
    rw [hsplit, (H.v 0 ρ).map_add_eq_of_lt_right (hlt.trans_eq h_coeff_eq_9.symm), h_coeff_eq_9]
  · intro N hN
    exact key A hA _ fun m hm =>
      mul_le_one' (pow_le_pow_right_of_le_one' h_theta_le_bound (hN m hm)) (pow_le_one' hη.le _)

theorem prod_linear_coeff_one_le_coeff_zero {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (hs : ∀ r ∈ s, 1 ≤ ‖r‖) :
    ‖((s.map fun r => X - C r).prod).coeff 1‖ ≤ ‖((s.map fun r => X - C r).prod).coeff 0‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    set P := (s.map fun r => X - C r).prod
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_coeff_zero,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X_sub_C]
    have h0 : ‖P.coeff 0 * (X - C a).coeff 0‖ = ‖P.coeff 0‖ * ‖a‖ := by
      simp [norm_mul, norm_neg]
    rw [h0, sub_eq_add_neg]
    refine (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le ?_ ?_)
    · nlinarith [norm_nonneg (P.coeff 0)]
    · rw [norm_neg, norm_mul]
      nlinarith [norm_nonneg a]

theorem root_small_norm_from_coefficients {p : ℕ} [Fact p.Prime] (f : (PadicAlgCl p)[X])
    (h1 : ‖f.coeff 1‖ = 1) (h0 : ‖f.coeff 0‖ < 1) : ∃ r ∈ f.roots, ‖r‖ < 1 := by
  by_contra! hno
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p) (p := f))
  have hP := prod_linear_coeff_one_le_coeff_zero f.roots hno
  have e1 : f.coeff 1 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 1 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have e0 : f.coeff 0 = f.leadingCoeff * ((f.roots.map fun r => X - C r).prod).coeff 0 := by
    conv_lhs => rw [← hf]
    rw [coeff_C_mul]
  have : ‖f.coeff 1‖ ≤ ‖f.coeff 0‖ := by
    rw [e1, e0, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  linarith

def restrict_to_third_var {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (PadicAlgCl p)[X] :=
  ∑ d ∈ Φ.support, C (Φ.coeff d * 0 ^ d 0 * 0 ^ d 1) * X ^ d 2

theorem restrict_to_third_var_eval {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t : PadicAlgCl p) : (restrict_to_third_var Φ).eval t = MvPolynomial.eval ![0, 0, t] Φ := by
  rw [MvPolynomial.eval_eq', restrict_to_third_var, eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, mul_assoc]

theorem restrict_to_third_var_coeff {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (k : ℕ) : (restrict_to_third_var Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  rw [restrict_to_third_var, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Finsupp.single 2 k)]
  · simp
  · intro d _ hd
    split_ifs with hk
    · by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · exfalso
          apply hd
          ext i
          fin_cases i <;> simp [h0, h1, hk]
        · simp [zero_pow h1]
      · simp [zero_pow h0]
    · rfl
  · intro hk
    simp [MvPolynomial.notMem_support_iff.mp hk]

theorem fixed_point_small_norm {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ MvPolynomial.eval ![0, 0, t] Φ = t := by
  obtain ⟨r, hr, hr1⟩ := root_small_norm_from_coefficients (X - restrict_to_third_var Φ) (by
      rw [coeff_sub, coeff_X_one, restrict_to_third_var_coeff]
      exact norm_one_minus_unit h1) (by
      rw [coeff_sub, coeff_X_zero, restrict_to_third_var_coeff, Finsupp.single_zero, zero_sub,
        norm_neg]
      exact h0)
  refine ⟨r, hr1, ?_⟩
  have := (mem_roots'.mp hr).2
  rw [IsRoot, eval_sub, eval_X, restrict_to_third_var_eval, sub_eq_zero] at this
  exact this.symm

def subring_no_degree_in_third_var {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p)) :
    Subring (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | (∀ m, P.coeff m ∈ pair_relation_def) ∧ ∀ m ∈ P.support, m 2 = 0}
  mul_mem' {a b} ha hb := by
    refine ⟨coeff_mul_mem_subring pair_relation_def a b ha.1 hb.1, fun m hm => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    simp [ha.2 x hx, hb.2 y hy]
  one_mem' := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_one]
      split_ifs
      · exact pair_relation_def.one_mem
      · exact pair_relation_def.zero_mem
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h
      · rw [← h]; rfl
      · exact absurd rfl hm
  add_mem' {a b} ha hb := by
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.coeff_add]; exact pair_relation_def.add_mem (ha.1 m) (hb.1 m)
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha.2 m h
      · exact hb.2 m h
  zero_mem' := ⟨fun m => by simp [pair_relation_def.zero_mem], fun m hm => by simp at hm⟩
  neg_mem' {a} ha := ⟨fun m => by rw [MvPolynomial.coeff_neg]; exact pair_relation_def.neg_mem (ha.1 m),
    fun m hm => ha.2 m (by simpa using hm)⟩

theorem subring_no_degree_in_third_var_iff {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p))
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ subring_no_degree_in_third_var pair_relation_def ↔ (∀ m, P.coeff m ∈ pair_relation_def) ∧ ∀ m ∈ P.support, m 2 = 0 :=
  Iff.rfl

theorem constant_in_subring_no_degree_in_third_var {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p))
    {a : PadicAlgCl p} (ha : a ∈ pair_relation_def) : MvPolynomial.C a ∈ subring_no_degree_in_third_var pair_relation_def := by
  refine (subring_no_degree_in_third_var_iff pair_relation_def _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact pair_relation_def.zero_mem
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; rfl
    · exact absurd rfl hm

theorem variable_in_subring_no_degree_in_third_var {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p))
    (i : Fin 3) (hi : i ≠ 2) : MvPolynomial.X i ∈ subring_no_degree_in_third_var pair_relation_def := by
  refine (subring_no_degree_in_third_var_iff pair_relation_def _).mpr ⟨fun m => ?_, fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_X']
    split_ifs
    · exact pair_relation_def.one_mem
    · exact pair_relation_def.zero_mem
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    rw [hm, Finsupp.single_apply, if_neg hi]

theorem bind_preserves_subring_no_degree_in_third_var {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p))
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ pair_relation_def)
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) (he : e ∈ subring_no_degree_in_third_var pair_relation_def) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
      MvPolynomial.X 1, e] Φ ∈ subring_no_degree_in_third_var pair_relation_def := by
  rw [Φ.as_sum, map_sum]
  refine Subring.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine Subring.mul_mem _ (constant_in_subring_no_degree_in_third_var pair_relation_def (hΦ m))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  fin_cases i
  · exact variable_in_subring_no_degree_in_third_var pair_relation_def 0 (by decide)
  · exact variable_in_subring_no_degree_in_third_var pair_relation_def 1 (by decide)
  · exact he

theorem support_degree_sum_mul_lower_bound {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (P Q : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m ∈ P.support, a ≤ m 0 + m 1)
    (hQ : ∀ m ∈ Q.support, b ≤ m 0 + m 1) : ∀ m ∈ (P * Q).support, a + b ≤ m 0 + m 1 := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  have := hP x hx
  have := hQ y hy
  simp only [Finsupp.add_apply]
  omega

def ideal_first_two_variables (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 3)))

theorem ideal_first_two_variables_mem_iff {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ ideal_first_two_variables p ↔ ∀ m ∈ P.support, 1 ≤ m 0 + m 1 := by
  rw [ideal_first_two_variables, MvPolynomial.mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> omega
  · by_cases h0 : m 0 = 0
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨0, by simp, h0⟩

def to_polynomial_in_third_var {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p)) :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.X] Φ

def to_polynomial_eval_third_var {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    Polynomial (PadicAlgCl p) :=
  MvPolynomial.aeval ![0, 0, Polynomial.X] Φ

theorem eval_eq_bind1_subst {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (e : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (to_polynomial_in_third_var Φ).eval e = MvPolynomial.bind₁
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] Φ := by
  have h : (Polynomial.evalRingHom e).comp (MvPolynomial.aeval
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
        Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem eval_at_zero_zero_eq_eval {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s : PadicAlgCl p) :
    (to_polynomial_eval_third_var Φ).eval s = MvPolynomial.eval ![0, 0, s] Φ := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
      MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] Polynomial (PadicAlgCl p)).toRingHom =
      MvPolynomial.eval ![0, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  exact RingHom.congr_fun h Φ

theorem map_quotient_compat {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (to_polynomial_in_third_var Φ).map (Ideal.Quotient.mk (ideal_first_two_variables p)) =
      (to_polynomial_eval_third_var Φ).map
        ((Ideal.Quotient.mk (ideal_first_two_variables p)).comp MvPolynomial.C) := by
  have h0 : Ideal.Quotient.mk (ideal_first_two_variables p) (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp, rfl⟩)
  have h1 : Ideal.Quotient.mk (ideal_first_two_variables p) (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, by simp, rfl⟩)
  have h : (Polynomial.mapRingHom (Ideal.Quotient.mk (ideal_first_two_variables p))).comp
      (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.X] : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))).toRingHom =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk (ideal_first_two_variables p)).comp
        MvPolynomial.C)).comp (MvPolynomial.aeval ![0, 0, Polynomial.X] :
          MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
            Polynomial (PadicAlgCl p)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [h0, h1]
  exact RingHom.congr_fun h Φ

theorem eval_C_minus_eval_in_ideal {p : ℕ} [Fact p.Prime]
    (polynomial_evaluation_and_height : Polynomial (MvPolynomial (Fin 3) (PadicAlgCl p))) (φ : Polynomial (PadicAlgCl p))
    (h : polynomial_evaluation_and_height.map (Ideal.Quotient.mk (ideal_first_two_variables p)) =
      φ.map ((Ideal.Quotient.mk (ideal_first_two_variables p)).comp MvPolynomial.C))
    (s : PadicAlgCl p) :
    polynomial_evaluation_and_height.eval (MvPolynomial.C s) - MvPolynomial.C (φ.eval s) ∈ ideal_first_two_variables p := by
  rw [← Ideal.Quotient.eq]
  have h1 := Polynomial.eval₂_hom (p := polynomial_evaluation_and_height) (Ideal.Quotient.mk (ideal_first_two_variables p))
    (MvPolynomial.C s)
  have h2 := Polynomial.eval₂_hom (p := φ)
    ((Ideal.Quotient.mk (ideal_first_two_variables p)).comp MvPolynomial.C) s
  rw [← Polynomial.eval_map] at h1 h2
  rw [← h1, h]
  exact h2

theorem univariate_coeff_eq_multivariate_coeff {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℕ) :
    (to_polynomial_eval_third_var Φ).coeff k = Φ.coeff (Finsupp.single 2 k) := by
  have key : ∀ m : Fin 3 →₀ ℕ, (MvPolynomial.aeval ![0, 0, Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m)) : Polynomial (PadicAlgCl p)).coeff k =
      if m = Finsupp.single 2 k then Φ.coeff m else 0 := by
    intro m
    have hiff : m = Finsupp.single 2 k ↔ m 0 = 0 ∧ m 1 = 0 ∧ m 2 = k := by
      constructor
      · rintro rfl
        simp [Finsupp.single_apply]
      · rintro ⟨a, b, c⟩
        ext i
        fin_cases i <;> simp [a, b, c, Finsupp.single_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [hiff]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · simp [h0, h1, Polynomial.coeff_C_mul_X_pow, eq_comm]
      · simp [h1, zero_pow h1]
    · simp [h0, zero_pow h0]
  unfold to_polynomial_eval_third_var
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_congr rfl fun m _ => key m,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem norm_sum_lt_one_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem derivative_eval_norm_lt_one {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) : ‖(to_polynomial_eval_third_var Φ).derivative.eval t‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply norm_sum_lt_one_graded_subring_valuation_bounds
  intro i _
  rw [Polynomial.coeff_derivative, univariate_coeff_eq_multivariate_coeff, norm_mul, norm_mul, norm_pow]
  have hn : ‖((i : PadicAlgCl p) + 1)‖ ≤ 1 :=
    subring_closure_norm_bound_graded_subring_valuation_bounds_2 (S := ∅) (by simp)
      (Subring.add_mem _ (natCast_mem _ i) (Subring.one_mem _))
  rcases i with _ | i
  · simpa using h1
  · calc ‖Φ.coeff (Finsupp.single 2 (i + 1 + 1))‖ * ‖((((i + 1 : ℕ)) : PadicAlgCl p) + 1)‖ *
          ‖t‖ ^ (i + 1) ≤ 1 * 1 * ‖t‖ ^ (i + 1) := by
          gcongr
          exact hint _
      _ < 1 := by simpa using pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero i)

def hensel_iterate_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (t v : PadicAlgCl p) : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)
  | 0 => MvPolynomial.C t
  | N + 1 => hensel_iterate_graded_subring_valuation_bounds Φ t v N + MvPolynomial.C v *
      ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N)

theorem hensel_iterate_properties_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (pair_relation_def : Subring (PadicAlgCl p)) (hΦ : ∀ m, Φ.coeff m ∈ pair_relation_def) (t v : PadicAlgCl p)
    (ht : t ∈ pair_relation_def) (boolean_component_weight : v ∈ pair_relation_def) (bounded_integral_power_and_root : MvPolynomial.eval ![0, 0, t] Φ = t)
    (huv : v * (1 - (to_polynomial_eval_third_var Φ).derivative.eval t) = 1) (N : ℕ) :
    hensel_iterate_graded_subring_valuation_bounds Φ t v N ∈ subring_no_degree_in_third_var pair_relation_def ∧
      hensel_iterate_graded_subring_valuation_bounds Φ t v N - MvPolynomial.C t ∈ ideal_first_two_variables p ∧
      ∀ m ∈ ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N).support, N + 1 ≤ m 0 + m 1 := by
  induction N with
  | zero =>
    refine ⟨constant_in_subring_no_degree_in_third_var pair_relation_def ht, by simp [hensel_iterate_graded_subring_valuation_bounds], ?_⟩
    rw [zero_add, ← ideal_first_two_variables_mem_iff]
    have := eval_C_minus_eval_in_ideal _ _ (map_quotient_compat Φ) t
    rwa [eval_at_zero_zero_eq_eval, bounded_integral_power_and_root] at this
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have fourier_parity : (to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N ∈ ideal_first_two_variables p :=
      (ideal_first_two_variables_mem_iff _).mpr fun m hm => le_trans (by omega) (h3 m hm)
    have h_e_le_t : (to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N ∈ subring_no_degree_in_third_var pair_relation_def := by
      refine Subring.sub_mem _ ?_ h1
      rw [eval_eq_bind1_subst]
      exact bind_preserves_subring_no_degree_in_third_var pair_relation_def Φ hΦ _ h1
    have reduce_polynomial_identity_to_S : hensel_iterate_graded_subring_valuation_bounds Φ t v (N + 1) = hensel_iterate_graded_subring_valuation_bounds Φ t v N +
        MvPolynomial.C v * ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
          hensel_iterate_graded_subring_valuation_bounds Φ t v N) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [reduce_polynomial_identity_to_S]
      exact Subring.add_mem _ h1 (Subring.mul_mem _ (constant_in_subring_no_degree_in_third_var pair_relation_def boolean_component_weight) h_e_le_t)
    · rw [reduce_polynomial_identity_to_S, add_sub_right_comm]
      exact Ideal.add_mem _ h2 (Ideal.mul_mem_left _ _ fourier_parity)
    · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (to_polynomial_in_third_var Φ)
        (hensel_iterate_graded_subring_valuation_bounds Φ t v N) (MvPolynomial.C v *
          ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
            hensel_iterate_graded_subring_valuation_bounds Φ t v N))
      have hQ : (to_polynomial_in_third_var Φ).derivative.eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
          MvPolynomial.C ((to_polynomial_eval_third_var Φ).derivative.eval t) ∈
            ideal_first_two_variables p := by
        have hsplit := Ideal.add_mem _ (show (to_polynomial_in_third_var Φ).derivative.eval
            (hensel_iterate_graded_subring_valuation_bounds Φ t v N) - (to_polynomial_in_third_var Φ).derivative.eval
              (MvPolynomial.C t) ∈ ideal_first_two_variables p from by
            obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (hensel_iterate_graded_subring_valuation_bounds Φ t v N)
              (MvPolynomial.C t) (to_polynomial_in_third_var Φ).derivative
            rw [hc]
            exact Ideal.mul_mem_right _ _ h2)
          (eval_C_minus_eval_in_ideal (to_polynomial_in_third_var Φ).derivative
            (to_polynomial_eval_third_var Φ).derivative (by
            rw [← Polynomial.derivative_map, map_quotient_compat,
              Polynomial.derivative_map]) t)
        rwa [sub_add_sub_cancel] at hsplit
      have huv' : MvPolynomial.C v *
          (1 - MvPolynomial.C ((to_polynomial_eval_third_var Φ).derivative.eval t)) =
            (1 : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
        have := congrArg (MvPolynomial.C (σ := Fin 3)) huv
        simpa [map_mul, map_sub] using this
      rw [reduce_polynomial_identity_to_S]
      have fiber_product_construction : (to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N +
          MvPolynomial.C v * ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
            hensel_iterate_graded_subring_valuation_bounds Φ t v N)) - (hensel_iterate_graded_subring_valuation_bounds Φ t v N +
          MvPolynomial.C v * ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
            hensel_iterate_graded_subring_valuation_bounds Φ t v N)) =
          ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
            hensel_iterate_graded_subring_valuation_bounds Φ t v N) *
            (((to_polynomial_in_third_var Φ).derivative.eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
              MvPolynomial.C ((to_polynomial_eval_third_var Φ).derivative.eval t)) *
                MvPolynomial.C v) +
          ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
            hensel_iterate_graded_subring_valuation_bounds Φ t v N) *
            (((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
              hensel_iterate_graded_subring_valuation_bounds Φ t v N) * (k * MvPolynomial.C v ^ 2)) := by
        linear_combination hk - ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
          hensel_iterate_graded_subring_valuation_bounds Φ t v N) * huv'
      rw [fiber_product_construction]
      apply support_sum_bound_add
      · have := support_degree_sum_mul_lower_bound _ _ h3
          (support_sum_bound_mul 1 _ (MvPolynomial.C v) ((ideal_first_two_variables_mem_iff _).mp hQ))
        intro m hm
        have := this m hm
        omega
      · have := support_degree_sum_mul_lower_bound _ _ h3 (support_sum_bound_mul (N + 1) _ (k * MvPolynomial.C v ^ 2) h3)
        intro m hm
        have := this m hm
        omega

theorem hensel_convergence_existence {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (t : PadicAlgCl p)
    (ht : ‖t‖ < 1) (bounded_integral_power_and_root : MvPolynomial.eval ![0, 0, t] Φ = t) :
    ∃ S : Set (PadicAlgCl p), S.Finite ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      ∃ e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p),
        (∀ N m, (e N).coeff m ∈ Subring.closure S) ∧ (∀ N m, ‖(e N).coeff m‖ ≤ 1) ∧
        (∀ N, ∀ m ∈ (e N).support, m 2 = 0) ∧ (∀ N, ‖(e N).coeff 0‖ < 1) ∧
        (∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) ∧
        ∀ N m, m 0 + m 1 ≤ N → (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m = 0 := by
  have hd := derivative_eval_norm_lt_one Φ hint h1 t ht
  have hu : ‖1 - (to_polynomial_eval_third_var Φ).derivative.eval t‖ = 1 := norm_one_minus_unit hd
  have hu0 : 1 - (to_polynomial_eval_third_var Φ).derivative.eval t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huv : (1 - (to_polynomial_eval_third_var Φ).derivative.eval t)⁻¹ *
      (1 - (to_polynomial_eval_third_var Φ).derivative.eval t) = 1 := inv_mul_cancel₀ hu0
  have v_none_eq_x : ‖(1 - (to_polynomial_eval_third_var Φ).derivative.eval t)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hu, inv_one]
  set v := (1 - (to_polynomial_eval_third_var Φ).derivative.eval t)⁻¹ with v_def_x
  set S : Set (PadicAlgCl p) :=
    ((Φ.support.image Φ.coeff : Finset (PadicAlgCl p)) : Set (PadicAlgCl p)) ∪ {t, v} with hS
  have hSn : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    simp only [hS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe] at hs
    rcases hs with ⟨m, -, rfl⟩ | rfl | rfl
    · exact hint m
    · exact ht.le
    · exact v_none_eq_x
  have h_approx_7 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    coeff_in_subring_closure Φ S Set.subset_union_left
  have hinv := fun N => hensel_iterate_properties_graded_subring_valuation_bounds Φ (Subring.closure S) h_approx_7 t v
    (Subring.subset_closure (by simp [hS])) (Subring.subset_closure (by simp [hS])) bounded_integral_power_and_root huv N
  refine ⟨S, (Finset.finite_toSet _).union (Set.toFinite _), hSn,
    hensel_iterate_graded_subring_valuation_bounds Φ t v, fun N m => ((hinv N).1.1 m),
    fun N m => subring_closure_norm_bound_graded_subring_valuation_bounds_2 hSn ((hinv N).1.1 m), fun N => (hinv N).1.2, ?_, ?_, ?_⟩
  · intro N
    have h := (ideal_first_two_variables_mem_iff _).mp (hinv N).2.1
    have h0 : (hensel_iterate_graded_subring_valuation_bounds Φ t v N - MvPolynomial.C t).coeff 0 = 0 := by
      by_contra kernel_nonzero_3
      have := h 0 (MvPolynomial.mem_support_iff.mpr kernel_nonzero_3)
      simp at this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, sub_eq_zero] at h0
    rw [h0]
    exact ht
  · intro N m hm
    have ideal_restriction_norm_bound := support_sum_bound_mul (N + 1) _ (MvPolynomial.C v) (hinv N).2.2
    have hz : (((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N) * MvPolynomial.C v).coeff m = 0 := by
      by_contra kernel_nonzero_3
      have := ideal_restriction_norm_bound m (MvPolynomial.mem_support_iff.mpr kernel_nonzero_3)
      omega
    show (hensel_iterate_graded_subring_valuation_bounds Φ t v N + MvPolynomial.C v *
      ((to_polynomial_in_third_var Φ).eval (hensel_iterate_graded_subring_valuation_bounds Φ t v N) -
        hensel_iterate_graded_subring_valuation_bounds Φ t v N)).coeff m = _
    rw [MvPolynomial.coeff_add, mul_comm, hz, add_zero]
  · intro N m hm
    rw [← eval_eq_bind1_subst]
    by_contra kernel_nonzero_3
    have := (hinv N).2.2 m (MvPolynomial.mem_support_iff.mpr kernel_nonzero_3)
    omega

theorem mem_map_range_iff_coeff_in_subring {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (padic_alg_cl_abbrev p))
    (P : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) :
    P ∈ (MvPolynomial.map pair_relation_def.subtype).range ↔ ∀ m, P.coeff m ∈ pair_relation_def := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]
      exact pair_relation_def.zero_mem
    · obtain ⟨y, hy⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← hy]
      exact y.2
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩

theorem supported_iff_no_degree_in_var2 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) :
    P ∈ MvPolynomial.supported (padic_alg_cl_abbrev p) {i : Fin 3 | i ≠ 2} ↔ ∀ m ∈ P.support, m 2 = 0 := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h m hm
    by_contra h2
    have h2' : (2 : Fin 3) ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩
    exact (h h2') rfl
  · intro h i hi
    obtain ⟨m, hm, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    rintro rfl
    exact Finsupp.mem_support_iff.mp hi (h m hm)

theorem bind1_expansion {p : ℕ} [Fact p.Prime] (e A : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) :
    MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)), MvPolynomial.X 1, e] A =
      ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * e ^ m 2) := by
  rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_three, MvPolynomial.algebraMap_eq, mul_assoc]

theorem monomial_expansion_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) :
    A = ∑ m ∈ A.support, MvPolynomial.C (A.coeff m) *
      (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [← bind1_expansion]
  have hX : (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
      Fin 3 → MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]

theorem norm_sum_lt_one_generic {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → padic_alg_cl_abbrev p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeff_single_2_1_expansion {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (padic_alg_cl_abbrev p)) :
    A.coeff (Finsupp.single 2 1) =
      ∑ m ∈ A.support, A.coeff m * if m = Finsupp.single 2 1 then 1 else 0 := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp h

theorem substitution_remainder_decomposition {p : ℕ} [Fact p.Prime] (pair_relation_def : Subring (PadicAlgCl p)) (A e : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, A.coeff m ∈ pair_relation_def) (he : ∀ m, e.coeff m ∈ pair_relation_def) :
    ∃ S : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, S.coeff m ∈ pair_relation_def) ∧ (∀ m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).coeff m ∈ pair_relation_def) ∧
      A = MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A + (MvPolynomial.X 2 - e) * S ∧
      ((∀ m ∈ e.support, m 2 = 0) → ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e] A).support, m 2 = 0) ∧
      ((∀ m, ‖A.coeff m‖ ≤ 1) → (∀ m, ‖e.coeff m‖ ≤ 1) → ‖e.coeff 0‖ < 1 →
        ‖S.coeff 0 - A.coeff (Finsupp.single 2 1)‖ < 1) := by
  classical
  have hT : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, P.coeff m ∈ pair_relation_def) →
      P ∈ (MvPolynomial.map pair_relation_def.subtype).range := fun P h => (mem_map_range_iff_coeff_in_subring pair_relation_def P).mpr h
  have hC : ∀ m, (MvPolynomial.C (A.coeff m) : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map pair_relation_def.subtype).range := by
    intro m
    refine hT _ fun n => ?_
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hA m
    · exact pair_relation_def.zero_mem
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
      (MvPolynomial.map pair_relation_def.subtype).range := fun i => ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hE : e ∈ (MvPolynomial.map pair_relation_def.subtype).range := hT e he
  refine ⟨∑ m ∈ A.support, MvPolynomial.C (A.coeff m) * (MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * ∑ i ∈ Finset.range (m 2), MvPolynomial.X 2 ^ i * e ^ (m 2 - 1 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_map_range_iff_coeff_in_subring pair_relation_def _).mp ?_
    refine Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (Subring.sum_mem _ fun i _ => mul_mem (pow_mem (hX 2) _)
      (pow_mem hE _)))
  · refine (mem_map_range_iff_coeff_in_subring pair_relation_def _).mp ?_
    rw [bind1_expansion]
    exact Subring.sum_mem _ fun m _ => mul_mem (hC m) (mul_mem (mul_mem (pow_mem (hX 0) _)
      (pow_mem (hX 1) _)) (pow_mem hE _))
  · conv_lhs => rw [monomial_expansion_graded_subring_valuation_bounds A]
    rw [bind1_expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(MvPolynomial.C (A.coeff m) * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1)) * geom_sum₂_mul (MvPolynomial.X 2) e (m 2)
  · intro e2_intertwining
    refine (supported_iff_no_degree_in_var2 _).mp ?_
    have h_k_exists := (supported_iff_no_degree_in_var2 e).mpr e2_intertwining
    have hX' : ∀ i : Fin 3, i ≠ 2 → (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ∈
        MvPolynomial.supported (PadicAlgCl p) {i : Fin 3 | i ≠ 2} :=
      fun i hi => MvPolynomial.X_mem_supported.mpr hi
    rw [bind1_expansion]
    refine Subalgebra.sum_mem _ fun m _ => mul_mem ?_ (mul_mem (mul_mem
      (pow_mem (hX' 0 (by decide)) _) (pow_mem (hX' 1 (by decide)) _)) (pow_mem h_k_exists _))
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro hA1 _ he0
    rw [← MvPolynomial.constantCoeff_eq] at he0 ⊢
    simp only [map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    rw [coeff_single_2_1_expansion A, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_one_generic _ _ fun m _ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA1 m)).trans_lt ?_
    by_cases hm : m = Finsupp.single 2 1
    · subst hm
      simp
    simp only [hm, ↓reduceIte, sub_zero]
    by_cases h0 : m 0 = 0
    swap
    · simp [zero_pow h0]
    by_cases h1 : m 1 = 0
    swap
    · simp [zero_pow h1]
    have h2 : m 2 ≠ 1 := fun h2 => hm (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
    rw [h0, h1, pow_zero, one_mul, one_mul]
    refine norm_sum_lt_one_generic _ _ fun i hi => ?_
    rcases i with _ | i
    · rw [Finset.mem_range] at hi
      rw [pow_zero, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) he0 (by omega)
    · simp

def high_degree_ideal {p : ℕ} [Fact p.Prime] (N : ℕ) :
    Ideal (MvPolynomial (Fin 3) (PadicAlgCl p)) where
  carrier := {P | ∀ m ∈ P.support, N < m 0 + m 1}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    exacts [hP m h, hQ m h]
  smul_mem' := by
    intro c P hP m hm
    rw [smul_eq_mul] at hm
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul c P hm)
    have := hP b hb
    simp only [Finsupp.add_apply]
    omega

theorem high_degree_ideal_iff {p : ℕ} [Fact p.Prime] (N : ℕ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    P ∈ high_degree_ideal N ↔ ∀ m ∈ P.support, N < m 0 + m 1 :=
  Iff.rfl

theorem stabilization_difference_in_ideal {p : ℕ} [Fact p.Prime]
    (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) (N : ℕ) :
    ∀ N', N ≤ N' → e N' - e N ∈ high_degree_ideal N := by
  intro N' hN
  induction N', hN using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ k hk ih =>
    have reduce_polynomial_identity_to_S : e (k + 1) - e k ∈ high_degree_ideal (p := p) N := by
      rw [high_degree_ideal_iff]
      intro m hm
      by_contra h
      rw [not_lt] at h
      apply MvPolynomial.mem_support_iff.1 hm
      rw [MvPolynomial.coeff_sub, he k m (by omega), sub_self]
    have := Ideal.add_mem _ reduce_polynomial_identity_to_S ih
    rwa [sub_add_sub_cancel] at this

theorem substitution_stability {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p))
    (he : ∀ N m, m 0 + m 1 ≤ N → (e (N + 1)).coeff m = (e N).coeff m) :
    ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N →
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N'] A).coeff m = (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A).coeff m := by
  intro N N' m hN hm
  set J := high_degree_ideal (p := p) N
  have key : (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N']) =
      (Ideal.Quotient.mkₐ (PadicAlgCl p) J).comp
      (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)),
        MvPolynomial.X 1, e N]) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk]
    apply Ideal.Quotient.eq.2
    fin_cases i
    · simp
    · simp
    · simpa using stabilization_difference_in_ideal e he N N' hN
  have h2 := congrArg (fun φ => φ A) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  have hmem := Ideal.Quotient.eq.1 h2
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  by_contra h
  have := (high_degree_ideal_iff N _).1 hmem m (MvPolynomial.mem_support_iff.2 h)
  omega

def val_to_real_exp (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (log_cubed_bound γ)

theorem log_val_mk_eq (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  simp [log_cubed_bound, mk]

theorem val_to_real_mk_eq_exp (x : ℝ) (k : ℤ) :
    val_to_real_exp (mk x k) = Real.exp x := by
  rw [val_to_real_exp, if_neg (gamma_mk_ne_zero x k), log_val_mk_eq]

theorem val_to_real_monotone : Monotone val_to_real_exp := by
  intro a b h
  by_cases ha : a = 0
  · rw [val_to_real_exp, if_pos ha]
    unfold val_to_real_exp
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le')
  have h' : mk (log_cubed_bound a) (-valuation_int_part a) ≤ mk (log_cubed_bound b) (-valuation_int_part b) := by rwa [← eq_mk_of_ne_zero ha, ← eq_mk_of_ne_zero hb]
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, val_to_real_mk_eq_exp, val_to_real_mk_eq_exp]
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h'
  rcases h' with h' | ⟨h', -⟩
  · exact Real.exp_le_exp.mpr h'.le
  · exact Real.exp_le_exp.mpr h'.le

theorem val_to_real_mul (a b : Γ) :
    val_to_real_exp (a * b) = val_to_real_exp a * val_to_real_exp b := by
  by_cases ha : a = 0
  · simp [val_to_real_exp, ha]
  by_cases hb : b = 0
  · simp [val_to_real_exp, hb]
  rw [eq_mk_of_ne_zero ha, eq_mk_of_ne_zero hb, gamma_mk_mul_gamma_ordered_group_construction, val_to_real_mk_eq_exp, val_to_real_mk_eq_exp,
    val_to_real_mk_eq_exp, Real.exp_add]

theorem val_to_real_pow (a : Γ) (n : ℕ) :
    val_to_real_exp (a ^ n) = val_to_real_exp a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Γ) = mk 0 0 from rfl, val_to_real_mk_eq_exp,
      Real.exp_zero]
  | succ n ih => rw [pow_succ, pow_succ, val_to_real_mul, ih]

theorem val_to_real_div (a b : Γ) (hb : b ≠ 0) :
    val_to_real_exp (a / b) = val_to_real_exp a / val_to_real_exp b := by
  have hpos : 0 < val_to_real_exp b := by
    rw [val_to_real_exp, if_neg hb]; exact Real.exp_pos _
  rw [eq_div_iff hpos.ne', ← val_to_real_mul, div_mul_cancel₀ a hb]

theorem val_to_real_eq_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    val_to_real_exp (v (algebraMap (PadicAlgCl p) F t)) = ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, val_to_real_exp]
  have h0 : v (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [val_to_real_exp, if_neg h0, hn, Real.exp_log (norm_pos_iff.mpr ht)]

theorem derivation_coefficient_bound_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) {ρ : PadicAlgCl p}
    (hρ : good_sequence_properties c 0 ρ) (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (η : F) (C : PadicAlgCl p) (N : ℕ)
    (h : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1))) :
    ∀ k : ℤ, ‖graded_component_sum c G k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
  intro k
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have h_rho_lower_bound : ‖c‖ < ‖ρ‖ := by
    have := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at this
  have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_delta_bound_4
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_delta_bound_4
  have h_weight_cond : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_comp_eq_rho
  have h_val_bound_11 : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.iterated_derivation_evaluation 0 ρ hρ X
    simp only [Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one, map_one,
      aeval_X, map_zero, sub_zero, map_div₀] at h1
    exact (div_eq_one_iff_eq h_weight_cond).mp h1
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_val_bound_11
    exact h_weight_cond h_val_bound_11.symm
  have aeval_pos : H.v 0 ρ z ≠ 0 := by rw [h_val_bound_11]; exact h_weight_cond
  have h_val_norm : val_to_real_exp (H.v 0 ρ z) = ‖ρ‖ := by
    rw [h_val_bound_11, val_to_real_eq_norm _ (H.norm 0 ρ)]
  have val_to_real_exp_eq : val_to_real_exp (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) =
      ‖c‖ / ‖ρ‖ := by
    rw [map_div₀, val_to_real_div _ _ aeval_pos, val_to_real_eq_norm _ (H.norm 0 ρ), h_val_norm]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := val_to_real_monotone h
  rw [val_to_real_monotone.map_max, val_to_real_pow, val_to_real_monotone.map_max,
    val_to_real_eq_norm _ (H.norm 0 ρ), h_val_norm, val_to_real_exp_eq] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨M, hM1, hMk⟩ : ∃ M : ℕ, (∀ m ∈ G.support, m 1 ≤ M) ∧ k.natAbs ≤ M :=
    ⟨G.support.sup (fun m => m 1) + k.natAbs,
      fun m hm => le_add_right (Finset.le_sup (f := fun m => m 1) hm), le_add_left le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨(M + k).toNat, Int.toNat_of_nonneg (by omega)⟩
  let P : (PadicAlgCl p)[X] :=
    ∑ m ∈ G.support, Polynomial.C (G.coeff m * c ^ m 1) * X ^ (M + m 0 - m 1)
  have h_find_spec : P.coeff n = graded_component_sum c G k * c ^ (-k).toNat := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [graded_component_sum, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, h'⟩
        have := hM1 m hm
        exact ⟨hm, by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [mul_assoc, ← pow_add]
      congr 2
      have := hM1 m hm.1
      have := hm.2
      omega
  have hP : aeval z P =
      z ^ M * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := hG m hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hM1 m hm)
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [hr, show m 1 + r + m 0 - m 1 = r + m 0 by omega]
    have obtain_decomp : z ^ m 1 ≠ 0 := pow_ne_zero _ norm_nonneg_z
    rw [div_pow, pow_add]
    field_simp
    ring
  have hex : ex 0 P = P := by simp [ex]
  have key : ‖P.coeff n‖ * ‖ρ‖ ^ n ≤
      ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    by_cases h0 : P.coeff n = 0
    · rw [h0, norm_zero, zero_mul]
      exact mul_nonneg (pow_nonneg rho_pos.le _) ((norm_nonneg _).trans (le_max_left _ _))
    have hle := taylor_weight_lower_bound_coeff 0 (Real.log ‖ρ‖) 0 P n (by rwa [hex])
    rw [← valuation_of_aeval_bound H hρ P, hP, map_mul, map_pow, hex] at hle
    have h3 := val_to_real_monotone hle
    rw [val_to_real_mk_eq_exp, val_to_real_mul, val_to_real_pow, h_val_norm,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr h0), ← Real.log_pow,
      Real.exp_log (pow_pos rho_pos n)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left homogeneous_poly_eval_bound_galois_valuation_analytic_structure (pow_nonneg rho_pos.le _))
  have hM : ‖graded_component_sum c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := by
    rw [h_find_spec, norm_mul, norm_pow, wt]
    split_ifs with hk
    · have ht : (-k).toNat = 0 := by omega
      have hn' : n = M + k.toNat := by omega
      rw [ht, hn', pow_zero, mul_one, pow_add]
      ring
    · have hn' : M = n + (-k).toNat := by omega
      rw [hn', pow_add, div_pow]
      field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos rho_pos M)
  calc ‖graded_component_sum c G k‖ * wt c ρ k * ‖ρ‖ ^ M = ‖P.coeff n‖ * ‖ρ‖ ^ n := hM
    _ ≤ ‖ρ‖ ^ M * max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := key
    _ = _ := mul_comm _ _

theorem coefficient_extraction_formula_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (k : ℤ) (S : Finset (Fin 3 →₀ ℕ))
    (hS : G.support ⊆ S) :
    graded_component_sum c G k = ∑ m ∈ S.filter (fun m => (m 0 : ℤ) - m 1 = k),
      G.coeff m * c ^ min (m 0) (m 1) := by
  unfold graded_component_sum
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro m h_mem_filter_3 hm
  have hk := (Finset.mem_filter.mp h_mem_filter_3).2
  have hG : m ∉ G.support := fun h => hm (Finset.mem_filter.mpr ⟨h, hk⟩)
  rw [show G.coeff m = 0 from by simpa [MvPolynomial.mem_support_iff] using hG, zero_mul]

theorem coefficient_extraction_convergence {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1)
    (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (N N' t : ℕ) (k : ℤ) (hN : N ≤ N') (hk : (k.natAbs : ℤ) + 2 * t ≤ N) :
    ‖graded_component_sum c (G N') k - graded_component_sum c (G N) k‖ ≤ ‖c‖ ^ t := by
  rw [coefficient_extraction_formula_graded_subring_valuation_bounds c (G N') k ((G N).support ∪ (G N').support)
      Finset.subset_union_right,
    coefficient_extraction_formula_graded_subring_valuation_bounds c (G N) k ((G N).support ∪ (G N').support)
      Finset.subset_union_left, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le_approximate_derivation_valuation_extension _ _ _ (pow_nonneg (norm_nonneg _) _)
  intro m hm
  have main_conjunction_third_group_holds := (Finset.mem_filter.mp hm).2
  rw [← sub_mul]
  by_cases ideal_restriction_norm_bound : m 0 + m 1 ≤ N
  · rw [hstab N N' m hN ideal_restriction_norm_bound, sub_self, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    have h1 : ‖(G N').coeff m - (G N).coeff m‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans (max_le (hint _ _) (by rw [norm_neg]; exact hint _ _))
    have h2 : t ≤ min (m 0) (m 1) := by omega
    have h3 : ‖c‖ ^ min (m 0) (m 1) ≤ ‖c‖ ^ t :=
      pow_le_pow_of_le_one (norm_nonneg _) hc1.le h2
    calc ‖(G N').coeff m - (G N).coeff m‖ * ‖c‖ ^ min (m 0) (m 1) ≤ 1 * ‖c‖ ^ t :=
          mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖c‖ ^ t := one_mul _

theorem exists_element_with_large_weight {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (k : ℤ) {q : ℝ} (hq : q < 1) :
    ∃ ρ : PadicAlgCl p, ‖c‖ < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ q < wt c ρ k := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h_pair_elim : 0 < ‖c‖ ^ k.natAbs := pow_pos hc0 _
  have hq' : max q 0 < 1 := max_lt hq one_pos
  obtain ⟨ring_int_embedding, hj0⟩ := exists_pow_lt_of_lt_one h_pair_elim hq'
  have hj : max q 0 ^ (ring_int_embedding + 2) < ‖c‖ ^ k.natAbs :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (le_max_right _ _) hq'.le (by omega)) hj0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < ring_int_embedding + 2 by omega)
  have hxn : ‖x‖ ^ (ring_int_embedding + 2) = ‖c‖ := by rw [← norm_pow, hx]
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    exact hc (by rw [← hx]; simp)
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := ring_int_embedding + 2)
    linarith
  have hcx : ‖c‖ < ‖x‖ := by
    rw [← hxn, pow_succ]
    have := pow_lt_one₀ hx0.le hx1 (show ring_int_embedding + 1 ≠ 0 by omega)
    nlinarith
  have hw : q < ‖x‖ ^ k.natAbs := by
    by_contra h
    push Not at h
    have h' := pow_le_pow_left₀ (pow_nonneg hx0.le _) (h.trans (le_max_left q 0)) (ring_int_embedding + 2)
    rw [← pow_mul, mul_comm, pow_mul, hxn] at h'
    linarith
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨x, hcx, hx1, ?_⟩
    unfold wt
    rw [if_pos hk, show k.toNat = k.natAbs by omega]
    exact hw
  · refine ⟨c / x, ?_, ?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hx0]
      nlinarith
    · rw [norm_div, div_lt_one hx0]
      exact hcx
    · unfold wt
      rw [if_neg (not_le.mpr hk), norm_div, div_div_cancel₀ hc0.ne',
        show (-k).toNat = k.natAbs by omega]
      exact hw

theorem bounded_coefficient_approximation {p : ℕ} [Fact p.Prime] (c C : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    (hC : C ≠ 0) (G : ℕ → MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ N m, ‖(G N).coeff m‖ ≤ 1)
    (hstab : ∀ N N' m, N ≤ N' → m 0 + m 1 ≤ N → (G N').coeff m = (G N).coeff m)
    (hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 →
      ∀ k : ℤ, ‖graded_component_sum c (G N) k‖ * wt c ρ k ≤ max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1))) :
    ∀ M : ℕ, ∃ N, M ≤ N ∧ ∀ k : ℤ, |k| ≤ M → ‖graded_component_sum c (G N) k‖ ≤ ‖C‖ := by
  intro M
  have valuation_compat_2 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one valuation_compat_2 hc1
  refine ⟨M + 2 * t, by omega, fun k hk => ?_⟩
  have hk' : (k.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact hk
  by_contra hcon
  push Not at hcon
  have l_pos : 0 < ‖graded_component_sum c (G (M + 2 * t)) k‖ := valuation_compat_2.trans hcon
  obtain ⟨ρ, rho_cont_diff, h_pow_bound_3, hw⟩ :=
    exists_element_with_large_weight c hc hc1 k (q := ‖C‖ / ‖graded_component_sum c (G (M + 2 * t)) k‖)
      ((div_lt_one l_pos).mpr hcon)
  have h_delta_bound_4 : 0 < ‖ρ‖ := hc0.trans rho_cont_diff
  have hr1 : max ‖ρ‖ (‖c‖ / ‖ρ‖) < 1 := max_lt h_pow_bound_3 ((div_lt_one h_delta_bound_4).mpr rho_cont_diff)
  have hr0 : 0 ≤ max ‖ρ‖ (‖c‖ / ‖ρ‖) := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one valuation_compat_2 hr1
  have hrN : max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (M + 2 * t + n + 1) ≤ ‖C‖ :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega)).trans hn.le
  have hb' : ‖graded_component_sum c (G (M + 2 * t + n)) k‖ * wt c ρ k ≤ ‖C‖ :=
    (hb (M + 2 * t + n) ρ rho_cont_diff h_pow_bound_3 k).trans (max_le le_rfl hrN)
  have hd := coefficient_extraction_convergence c hc1 G hint hstab (M + 2 * t) (M + 2 * t + n) t k
    (by omega) (by push_cast; omega)
  have hle : ‖graded_component_sum c (G (M + 2 * t)) k‖ ≤ ‖graded_component_sum c (G (M + 2 * t + n)) k‖ := by
    have e : graded_component_sum c (G (M + 2 * t)) k = graded_component_sum c (G (M + 2 * t + n)) k +
        -(graded_component_sum c (G (M + 2 * t + n)) k - graded_component_sum c (G (M + 2 * t)) k) := by ring
    have h := norm_add_le_max_approximate_derivation_valuation_extension (graded_component_sum c (G (M + 2 * t + n)) k)
      (-(graded_component_sum c (G (M + 2 * t + n)) k - graded_component_sum c (G (M + 2 * t)) k))
    rw [← e, norm_neg] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · exact absurd (h.trans (hd.trans ht.le)) (not_le.mpr hcon)
  have hw0 : 0 ≤ wt c ρ k := by
    unfold wt
    split_ifs <;> positivity
  have h2 := (div_lt_iff₀ l_pos).mp hw
  nlinarith [mul_le_mul_of_nonneg_right hle hw0]

theorem field_power_ratio_identity_graded_subring_valuation_bounds {F : Type} [Field F] (z c : F) (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (c / z) ^ b = c ^ min a b *
      (if 0 ≤ (a : ℤ) - b then z ^ ((a : ℤ) - b).toNat else (c / z) ^ (-((a : ℤ) - b)).toNat) := by
  have e : z * (c / z) = c := by field_simp
  rcases le_or_gt b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (0 : ℤ) ≤ ((b + d : ℕ) : ℤ) - b := by push_cast; omega
    have h2 : (((b + d : ℕ) : ℤ) - b).toNat = d := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_right (by omega), pow_add, mul_comm (z ^ b) (z ^ d), mul_assoc,
      ← mul_pow, e, mul_comm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ¬ (0 : ℤ) ≤ (a : ℤ) - ((a + d + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (-((a : ℤ) - ((a + d + 1 : ℕ) : ℤ))).toNat = d + 1 := by push_cast; omega
    simp only [h1, ↓reduceIte]
    rw [h2, min_eq_left (by omega), add_assoc, pow_add, ← mul_assoc, ← mul_pow, e]

theorem monomial_sum_coefficient_extraction_graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (s : Finset (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    (∑ n ∈ s, MvPolynomial.monomial n (G.coeff n)).coeff m = if m ∈ s then G.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem aeval_truncated_polynomial_expansion {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z η : F) (hz : z ≠ 0) (c : PadicAlgCl p)
    (G : MvPolynomial (Fin 3) (PadicAlgCl p)) (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (∑ n ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
        MvPolynomial.monomial n (G.coeff n)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, algebraMap (PadicAlgCl p) F (graded_component_sum c G k) *
        (if 0 ≤ k then z ^ k.toNat else (algebraMap (PadicAlgCl p) F c / z) ^ (-k).toNat) := by
  rw [map_sum]
  have log_height_bound : ∀ m ∈ G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M),
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.monomial m (G.coeff m)) =
      algebraMap (PadicAlgCl p) F (G.coeff m * c ^ min (m 0) (m 1)) *
        (if 0 ≤ (m 0 : ℤ) - m 1 then z ^ ((m 0 : ℤ) - m 1).toNat
          else (algebraMap (PadicAlgCl p) F c / z) ^ (-((m 0 : ℤ) - m 1)).toNat) := by
    intro m hm
    have h2 : m 2 = 0 := hG m (Finset.mem_filter.mp hm).1
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2, pow_zero, mul_one]
    rw [field_power_ratio_identity_graded_subring_valuation_bounds _ _ hz, map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl log_height_bound]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M))
    (t := Finset.Icc (-(M : ℤ)) M) (g := fun m => (m 0 : ℤ) - m 1)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : |k| ≤ M := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [Finset.filter_filter]
    have hs : G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M ∧ (m 0 : ℤ) - m 1 = k) =
        G.support.filter (fun m => (m 0 : ℤ) - m 1 = k) := by
      refine Finset.filter_congr fun m _ => ?_
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hk', h⟩
    rw [hs, graded_component_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)

theorem truncation_remainder_membership {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (hz : z ≠ 0) (c C : PadicAlgCl p) (hC : C ≠ 0) (G : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hG : ∀ m ∈ G.support, m 2 = 0) (M : ℕ) (hb : ∀ k : ℤ, |k| ≤ M → ‖graded_component_sum c G k‖ ≤ ‖C‖) :
    ∃ existence_bounded_near_invariant_shifted : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, existence_bounded_near_invariant_shifted.coeff m = 0 ∨ existence_bounded_near_invariant_shifted.coeff m = G.coeff m) ∧
      (∀ m ∈ existence_bounded_near_invariant_shifted.support, M < m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (G - existence_bounded_near_invariant_shifted) / algebraMap (PadicAlgCl p) F C ∈ implies_loc z c η := by
  classical
  set s := G.support.filter (fun m => |(m 0 : ℤ) - m 1| ≤ M) with hs
  set t := G.support.filter (fun m => ¬ |(m 0 : ℤ) - m 1| ≤ M) with ht
  refine ⟨∑ n ∈ t, MvPolynomial.monomial n (G.coeff n), ?_, ?_, ?_⟩
  · intro m
    rw [monomial_sum_coefficient_extraction_graded_subring_valuation_bounds]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m hm
    rw [MvPolynomial.mem_support_iff, monomial_sum_coefficient_extraction_graded_subring_valuation_bounds] at hm
    split_ifs at hm with h
    · have h' := (Finset.mem_filter.mp h).2
      rw [abs_le] at h'
      omega
    · exact absurd rfl hm
  · have hsplit : G - ∑ n ∈ t, MvPolynomial.monomial n (G.coeff n) =
        ∑ n ∈ s, MvPolynomial.monomial n (G.coeff n) := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [G.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, aeval_truncated_polynomial_expansion z η hz c G hG M]
    set L : MvPolynomial (Fin 3) (PadicAlgCl p) := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      MvPolynomial.monomial
        (if 0 ≤ k then Finsupp.single 0 k.toNat else Finsupp.single 1 (-k).toNat)
        (graded_component_sum c G k / C) with hL
    refine ⟨L, 1, ?_, ?_, ?_, ?_⟩
    · intro m
      rw [hL, MvPolynomial.coeff_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk => ?_
      rw [MvPolynomial.coeff_monomial]
      have hk' := hb k (abs_le.mpr (Finset.mem_Icc.mp hk))
      split_ifs <;> first
        | (rw [norm_div, div_le_one (norm_pos_iff.mpr hC)]; exact hk')
        | simp
    · intro m
      rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
    · rw [map_one, div_one, hL, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h0
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero]
        ring
      · rw [MvPolynomial.aeval_monomial, map_div₀]
        simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring

theorem subring_closure_norm_bound_graded_subring_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {S : Set (PadicAlgCl p)}
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1) : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS1 x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (norm_add_le_max_approximate_derivation_valuation_extension x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def constant_coeff_lt_one_ideal {p : ℕ} [Fact p.Prime] (pair_relation_def : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ pair_relation_def, ‖x‖ ≤ 1) : Ideal (MvPolynomial (Fin 3) pair_relation_def) where
  carrier := {Q | ‖((MvPolynomial.constantCoeff Q : pair_relation_def) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, Subalgebra.coe_add] at *
    exact (norm_add_le_max_approximate_derivation_valuation_extension _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Subalgebra.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (h _ (MvPolynomial.constantCoeff a).2)).trans_lt hb

theorem constant_coeff_lt_one_ideal_mem_iff {p : ℕ} [Fact p.Prime] {pair_relation_def : Subalgebra ℤ (PadicAlgCl p)}
    {h : ∀ x ∈ pair_relation_def, ‖x‖ ≤ 1} {Q : MvPolynomial (Fin 3) pair_relation_def} :
    Q ∈ constant_coeff_lt_one_ideal pair_relation_def h ↔
      ‖((MvPolynomial.constantCoeff Q : pair_relation_def) : PadicAlgCl p)‖ < 1 :=
  Iff.rfl

theorem constant_coeff_lt_one_ideal_is_prime {p : ℕ} [Fact p.Prime] (pair_relation_def : Subalgebra ℤ (PadicAlgCl p))
    (h : ∀ x ∈ pair_relation_def, ‖x‖ ≤ 1) : (constant_coeff_lt_one_ideal pair_relation_def h).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, constant_coeff_lt_one_ideal_mem_iff]
    simp
  · rw [constant_coeff_lt_one_ideal_mem_iff, constant_coeff_lt_one_ideal_mem_iff]
    rw [constant_coeff_lt_one_ideal_mem_iff, map_mul, Subalgebra.coe_mul, norm_mul] at hab
    by_contra hc
    push_neg at hc
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le hc.1 hc.2))

def quotient_set_ideal {L F : Type} [CommRing L] [Field F] (f : L →+* F) (T : Set F)
    (h0 : (0 : F) ∈ T) (mv_poly_bounded : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T)
    (hf : ∀ y, f y ∈ T) (C : F) : Ideal L where
  carrier := {x | f x / C ∈ T}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add, add_div] at *
    exact (mv_poly_bounded _ ha _ hb).2
  zero_mem' := by simp [h0]
  smul_mem' a b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_div_assoc] at *
    exact (mv_poly_bounded _ (hf a) _ hb).1

theorem quotient_set_ideal_mem_iff {L F : Type} [CommRing L] [Field F] {f : L →+* F} {T : Set F}
    {h0 : (0 : F) ∈ T} {mv_poly_bounded : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T ∧ x + y ∈ T}
    {hf : ∀ y, f y ∈ T} {C : F} {x : L} :
    x ∈ quotient_set_ideal f T h0 mv_poly_bounded hf C ↔ f x / C ∈ T :=
  Iff.rfl

theorem localization_ideal_containment_graded_subring_valuation_bounds {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    [P.IsPrime] (I : Ideal R) (hI : I ≤ P) (J : Ideal (Localization.AtPrime P)) (a : R)
    (h : ∀ M : ℕ, ∃ b t : R, b ∉ P ∧ t ∈ I ^ M ∧
      algebraMap R (Localization.AtPrime P) (a * b - t) ∈ J) :
    algebraMap R (Localization.AtPrime P) a ∈ J := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime P) (Localization.AtPrime P ⧸ J) :=
    Module.Finite.quotient _ J
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    (M := Localization.AtPrime P ⧸ J) (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) a) :
      Localization.AtPrime P ⧸ J) ∈
        ⨅ i, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ i •
          (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨b, t, hb, ht, left_kernel_of_one_minus_eps⟩ := h M
    rw [map_sub, map_mul] at left_kernel_of_one_minus_eps
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime P)
      (⟨b, hb⟩ : P.primeCompl)
    have e : algebraMap R (Localization.AtPrime P) a =
        (algebraMap R (Localization.AtPrime P) a * algebraMap R (Localization.AtPrime P) b -
          algebraMap R (Localization.AtPrime P) t) * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
            Localization.AtPrime P) + algebraMap R (Localization.AtPrime P) t *
              ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) := by
      rw [sub_mul, sub_add_cancel, ← hu, mul_assoc, Units.mul_inv, mul_one]
    have ht' : algebraMap R (Localization.AtPrime P) t ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
      have hle : Ideal.map (algebraMap R (Localization.AtPrime P)) (I ^ M) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ M := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx =>
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hI hx)) M
      exact hle (Ideal.mem_map_of_mem _ ht)
    rw [e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr
      (J.mul_mem_right _ left_kernel_of_one_minus_eps), zero_add]
    have e2 : (Submodule.Quotient.mk (algebraMap R (Localization.AtPrime P) t *
        ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) :
          Localization.AtPrime P ⧸ J) = (algebraMap R (Localization.AtPrime P) t *
            ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P)) •
              Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ht') Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  exact hmem

theorem high_degree_poly_in_span_power {R : Type} [CommRing R] (M : ℕ) (t : MvPolynomial (Fin 3) R)
    (ht : ∀ m ∈ t.support, M ≤ m 0 + m 1) :
    t ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) R)) ^ M := by
  rw [t.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 3) R)) :=
    Ideal.subset_span (by simp)
  have height_zero_one_bound := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx0 (m 0)) (Ideal.pow_mem_pow hx1 (m 1))
  rw [← pow_add] at height_zero_one_bound
  have hle : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) ≤ m := by
    rw [Finsupp.le_def]
    intro i
    fin_cases i <;> simp
  have e : MvPolynomial.monomial m (t.coeff m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.monomial (m - (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)))
          (t.coeff m) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      add_tsub_cancel_of_le hle]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (ht m hm) height_zero_one_bound)


theorem aeval_div_membership_via_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (S : Set (PadicAlgCl p)) (hS : S.Finite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (mv_poly_bounded : ∀ x ∈ implies_loc z c η, ∀ y ∈ implies_loc z c η, x * y ∈ implies_loc z c η ∧ x + y ∈ implies_loc z c η)
    (hB : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, B.coeff m ∈ Subring.closure S) → ‖B.coeff 0‖ = 1 →
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ Subring.closure S) (C : PadicAlgCl p)
    (h : ∀ M : ℕ, ∃ B t : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ q ∈ implies_loc z c η,
      (∀ m, B.coeff m ∈ Subring.closure S) ∧ (∀ m, t.coeff m ∈ Subring.closure S) ∧
      ‖B.coeff 0‖ = 1 ∧ (∀ m ∈ t.support, M ≤ m 0 + m 1) ∧
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = algebraMap (PadicAlgCl p) F C * q + MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] t) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ implies_loc z c η := by
  classical
  have h_zero_in_reflect : (0 : F) ∈ implies_loc z c η := by
    refine ⟨0, 1, fun m => by simp, fun m => ?_, by simp, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  by_cases hC : C = 0
  · subst hC
    rw [map_zero, div_zero]
    exact h_zero_in_reflect
  have hC' : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  obtain ⟨pair_relation_def, r_nonneg, hft⟩ : ∃ pair_relation_def : Subalgebra ℤ (PadicAlgCl p),
      (∀ x, x ∈ Subring.closure S ↔ x ∈ pair_relation_def) ∧ Algebra.FiniteType ℤ pair_relation_def := by
    refine ⟨Algebra.adjoin ℤ S, fun x => ?_, (Subalgebra.fg_iff_finiteType _).mp ?_⟩
    · constructor
      · intro hx
        exact (Subring.closure_le (t := (Algebra.adjoin ℤ S).toSubring)).mpr
          Algebra.subset_adjoin hx
      · intro hx
        exact (Algebra.adjoin_le (S := subalgebraOfSubring (Subring.closure S))
          Subring.subset_closure) hx
    · rw [← hS.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
  haveI : IsNoetherianRing pair_relation_def := Algebra.FiniteType.isNoetherianRing ℤ pair_relation_def
  have hint : ∀ x ∈ pair_relation_def, ‖x‖ ≤ 1 := fun x hx =>
    subring_closure_norm_bound_graded_subring_valuation_bounds_3 hS1 x ((r_nonneg x).mpr hx)
  haveI hP := constant_coeff_lt_one_ideal_is_prime pair_relation_def hint
  have hlift : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      (∀ m, Q.coeff m ∈ Subring.closure S) →
        ∃ Q' : MvPolynomial (Fin 3) pair_relation_def, MvPolynomial.map pair_relation_def.val.toRingHom Q' = Q := by
    intro Q hQ
    refine (MvPolynomial.mem_range_map_iff_coeffs_subset (f := pair_relation_def.val.toRingHom)).mpr ?_
    intro x hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, (r_nonneg _).mp (hQ m)⟩, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MvPolynomial (Fin 3) pair_relation_def →+* F, ∀ Q, e0 Q =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.map pair_relation_def.val.toRingHom Q) :=
    ⟨(MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]).toRingHom.comp
      (MvPolynomial.map pair_relation_def.val.toRingHom), fun Q => rfl⟩
  have h_deg : ∀ (Q : MvPolynomial (Fin 3) pair_relation_def) m,
      (MvPolynomial.map pair_relation_def.val.toRingHom Q).coeff m = (Q.coeff m : PadicAlgCl p) :=
    fun Q m => MvPolynomial.coeff_map _ _ _
  have h_s_prop : ∀ (Q : MvPolynomial (Fin 3) pair_relation_def) m,
      (MvPolynomial.map pair_relation_def.val.toRingHom Q).coeff m ∈ Subring.closure S := fun Q m => by
    rw [h_deg]
    exact (r_nonneg _).mpr (Q.coeff m).2
  have h_coeff_bound_3 : ∀ (Q : MvPolynomial (Fin 3) pair_relation_def) m,
      ‖(MvPolynomial.map pair_relation_def.val.toRingHom Q).coeff m‖ ≤ 1 := fun Q m => by
    rw [h_deg]
    exact hint _ (Q.coeff m).2
  have kernel_nonzero_3 : ∀ Q ∉ constant_coeff_lt_one_ideal pair_relation_def hint,
      ‖(MvPolynomial.map pair_relation_def.val.toRingHom Q).coeff 0‖ = 1 := by
    intro Q hQ
    rw [constant_coeff_lt_one_ideal_mem_iff, not_lt] at hQ
    rw [h_deg]
    exact le_antisymm (hint _ (Q.coeff 0).2) hQ
  have hunit : ∀ y : (constant_coeff_lt_one_ideal pair_relation_def hint).primeCompl, IsUnit (e0 y) := fun y => by
    rw [isUnit_iff_ne_zero, he0]
    exact hB _ (h_s_prop _) (kernel_nonzero_3 _ y.2)
  obtain ⟨f, hf, h_ring_hom⟩ : ∃ f : Localization.AtPrime (constant_coeff_lt_one_ideal pair_relation_def hint) →+* F,
      (∀ r, f (algebraMap _ _ r) = e0 r) ∧ ∀ y, f y ∈ implies_loc z c η := by
    refine ⟨IsLocalization.lift hunit, fun r => IsLocalization.lift_eq hunit r, fun y => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (constant_coeff_lt_one_ideal pair_relation_def hint).primeCompl y
    have hs : e0 s ≠ 0 := (hunit s).ne_zero
    have e : IsLocalization.lift hunit
        (IsLocalization.mk' (Localization.AtPrime (constant_coeff_lt_one_ideal pair_relation_def hint)) a s) =
          e0 a / e0 s :=
      (IsLocalization.lift_mk'_spec hunit a _ s).mpr (mul_div_cancel₀ _ hs).symm
    rw [e, he0, he0]
    exact ⟨_, _, h_coeff_bound_3 a, h_coeff_bound_3 s, kernel_nonzero_3 _ s.2, rfl⟩
  obtain ⟨A', rfl⟩ := hlift A hA
  have hI : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 3) pair_relation_def)) ≤ constant_coeff_lt_one_ideal pair_relation_def hint := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> simp [constant_coeff_lt_one_ideal_mem_iff]
  have key := localization_ideal_containment_graded_subring_valuation_bounds (constant_coeff_lt_one_ideal pair_relation_def hint) _ hI
    (quotient_set_ideal f (implies_loc z c η) h_zero_in_reflect mv_poly_bounded h_ring_hom (algebraMap (PadicAlgCl p) F C))
    A' ?_
  · rwa [quotient_set_ideal_mem_iff, hf, he0] at key
  · intro M
    obtain ⟨B, t, q, hq, hBS, htS, hB1, h_tm_bound, heq⟩ := h M
    obtain ⟨B', rfl⟩ := hlift B hBS
    obtain ⟨t', rfl⟩ := hlift t htS
    have h_is_integral_3 : t' ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
        Ideal (MvPolynomial (Fin 3) pair_relation_def)) ^ M := by
      apply high_degree_poly_in_span_power
      intro m hm
      apply h_tm_bound
      rw [MvPolynomial.mem_support_iff, h_deg]
      intro h0
      exact (MvPolynomial.mem_support_iff.mp hm) (ZeroMemClass.coe_eq_zero.mp h0)
    refine ⟨B', t', ?_, h_is_integral_3, ?_⟩
    · rw [constant_coeff_lt_one_ideal_mem_iff, not_lt]
      rw [h_deg] at hB1
      exact hB1.ge
    · have e : ∀ x, f x = algebraMap (PadicAlgCl p) F C * q → x ∈
          quotient_set_ideal f (implies_loc z c η) h_zero_in_reflect mv_poly_bounded h_ring_hom (algebraMap (PadicAlgCl p) F C) :=
        fun x hx => by
          rw [quotient_set_ideal_mem_iff, hx, mul_div_cancel_left₀ _ hC']
          exact hq
      apply e
      rw [hf, he0, map_sub, map_mul, map_sub, map_mul, heq, add_sub_cancel_right]

end graded_subring_valuation_bounds

theorem graded_subring_valuation_bounds {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hc : c ≠ 0) (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η) {n : F} (hn : n ∈ implies_loc z c η) {C : PadicAlgCl p}
    (hC : C ≠ 0) (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (n / algebraMap (PadicAlgCl p) F C) ≤ 1) :
    n / algebraMap (PadicAlgCl p) F C ∈ implies_loc z c η := by
  obtain ⟨A, B, coeff_is_algebraic, hBi, hB0, rfl⟩ := hn
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ := graded_subring_valuation_bounds.exists_admissible_small_element hc hE.thin
  have hz : z ≠ 0 := by
    intro h; apply hE.free; rw [h]; exact isAlgebraic_zero
  have q_one_identity_bound : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) = 1 := fun ρ hρ =>
    (graded_subring_valuation_bounds.aeval_valuation_triple_bound H hF hρ B hBi).2.1 hB0
  have h_b_stable : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    have := q_one_identity_bound product_triple_homomorphism h_delta_bound_4
    rw [h, map_zero] at this
    exact zero_ne_one this
  have c_ne_top : algebraMap (PadicAlgCl p) F C ≠ 0 := (_root_.map_ne_zero _).mpr hC
  have h_exists_poly : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C) ≤ 1 := by
    intro ρ hρ
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
      field_simp
    rw [e1, map_mul, q_one_identity_bound ρ hρ, mul_one]
    exact boolean_component_weight 0 ρ hρ
  have mv_poly_bounded : ∀ x ∈ implies_loc z c η, ∀ y ∈ implies_loc z c η, x * y ∈ implies_loc z c η ∧ x + y ∈ implies_loc z c η :=
    fun x hx y hy => graded_subring_valuation_bounds.good_family_loc_closed_mul_add hx hy
  have one_le : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have nonzero_tuple_evaluation : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  suffices log_bound : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C ∈ implies_loc z c η by
    have h1B : 1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ implies_loc z c η := ⟨1, B, one_le, hBi, hB0, by rw [map_one]⟩
    have hm := (mv_poly_bounded _ log_bound _ h1B).1
    have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F C = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * (1 / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) := by ring
    rw [e1]
    exact hm
  obtain ⟨t0, height_of_finite_family_nonneg, nonneg_product_4⟩ := graded_subring_valuation_bounds.fixed_point_small_norm Φ hE.int hE.zero hE.one
  obtain ⟨S0, h_s0_exists, s0_le_s1, e, bilinear_form_action_on_e_j, heI, heX, he0, h_eight, bilinear_action⟩ :=
    graded_subring_valuation_bounds.hensel_convergence_existence Φ hE.int hE.one t0 height_of_finite_family_nonneg nonneg_product_4
  obtain ⟨S, h_s_def_3⟩ : ∃ S : Set (PadicAlgCl p),
      S = S0 ∪ ↑(A.support.image A.coeff) ∪ ↑(Φ.support.image Φ.coeff) := ⟨_, rfl⟩
  have h_finite : S.Finite := by
    rw [h_s_def_3]
    exact (h_s0_exists.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    rw [h_s_def_3] at hs
    rcases hs with (hs | hs) | hs
    · exact s0_le_s1 s hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact coeff_is_algebraic m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hE.int m
  have analytic_bound : ∀ m, A.coeff m ∈ Subring.closure S :=
    graded_subring_valuation_bounds.coeff_in_subring_closure A S (fun x hx => by rw [h_s_def_3]; exact Or.inl (Or.inr hx))
  have h_approx_7 : ∀ m, Φ.coeff m ∈ Subring.closure S :=
    graded_subring_valuation_bounds.coeff_in_subring_closure Φ S (fun x hx => by rw [h_s_def_3]; exact Or.inr hx)
  have h_coeff_in_closure : ∀ N m, (e N).coeff m ∈ Subring.closure S := fun N m =>
    Subring.closure_mono (fun x hx => by rw [h_s_def_3]; exact Or.inl (Or.inl hx)) (bilinear_form_action_on_e_j N m)
  have ub : ∀ x ∈ Subring.closure S, ‖x‖ ≤ 1 := fun x hx => graded_subring_valuation_bounds.subring_closure_norm_bound_graded_subring_valuation_bounds_2 hS1 hx
  choose h_choose_witness_4 h_choose_bound h_choose_w4 chosen_val h_witness_39 adjoin_map_def using fun N =>
    graded_subring_valuation_bounds.substitution_remainder_decomposition (Subring.closure S) Φ (e N) h_approx_7 (h_coeff_in_closure N)
  choose hat_predicate h_choose_4 h_log_height_6 term_rrklvk h_choose_3 hermitian_matrix_eq using fun N =>
    graded_subring_valuation_bounds.substitution_remainder_decomposition (Subring.closure S) A (e N) analytic_bound (h_coeff_in_closure N)
  have hX2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)) = η := by simp
  have coeff_zero_norm_one : ∀ N, ‖(1 - h_choose_witness_4 N).coeff 0‖ = 1 := by
    intro N
    have h := adjoin_map_def N hE.int (heI N) (he0 N)
    have hs : ‖(h_choose_witness_4 N).coeff 0‖ < 1 := by
      have := norm_add_le_max_approximate_derivation_valuation_extension (p := p) ((h_choose_witness_4 N).coeff 0 - Φ.coeff (Finsupp.single 2 1))
        (Φ.coeff (Finsupp.single 2 1))
      rw [sub_add_cancel] at this
      exact this.trans_lt (max_lt h hE.one)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_one]
    exact graded_subring_valuation_bounds.norm_one_minus_unit hs
  have coeff_in_subring_closure_2 : ∀ N m, (1 - h_choose_witness_4 N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    refine sub_mem ?_ (h_choose_bound N m)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have aeval_product_eq : ∀ N, (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) := by
    intro N
    have h := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (chosen_val N)
    simp only [map_add, map_mul, map_sub, hX2] at h
    rw [map_sub, map_sub, map_one]
    have hr : η = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] Φ := hE.root
    linear_combination hr + h
  have h_degree_bound_21 : ∀ N, ∀ m ∈ (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).support, N < m 0 + m 1 := by
    intro N m hm
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (bilinear_action N m (by omega))
  have h_coeff_in_closure_2 : ∀ N m, (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N).coeff m ∈ Subring.closure S := by
    intro N m
    rw [MvPolynomial.coeff_sub]
    exact sub_mem (h_choose_w4 N m) (h_coeff_in_closure N m)
  have eval_all_zero : ∀ N ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)) ≤
      max (H.v 0 ρ (algebraMap (PadicAlgCl p) F C)) (max (H.v 0 ρ z) (H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z)) ^ (N + 1)) := by
    intro N ρ hρ
    have hB := graded_subring_valuation_bounds.aeval_valuation_triple_bound H hF hρ
    have v1 : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N)) = 1 := (hB _ (fun m => ub _ (coeff_in_subring_closure_2 N m))).2.1 (coeff_zero_norm_one N)
    have mk_ring_element_from_cd := (hB _ (fun m => ub _ (h_coeff_in_closure_2 N m))).2.2 N (h_degree_bound_21 N)
    have vS := (hB _ (fun m => ub _ (h_choose_4 N m))).1
    have prime_divisor_valuation_one : H.v 0 ρ (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) = H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N)) := by
      rw [← aeval_product_eq N, map_mul, v1, mul_one]
    have vA : H.v 0 ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F C) := by
      have e1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / algebraMap (PadicAlgCl p) F C * algebraMap (PadicAlgCl p) F C := by field_simp
      rw [e1, map_mul]
      exact mul_le_of_le_one_left' (h_exists_poly ρ hρ)
    have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (term_rrklvk N)
    simp only [map_add, map_mul, map_sub, hX2] at hA'
    have gb_result : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) = MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A - (η - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (e N)) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (hat_predicate N) := by
      linear_combination -hA'
    rw [gb_result]
    refine (Valuation.map_sub _ _ _).trans (max_le_max vA ?_)
    rw [map_mul, prime_divisor_valuation_one]
    exact (mul_le_of_le_one_right' vS).trans mk_ring_element_from_cd
  have hb : ∀ N (ρ : PadicAlgCl p), ‖c‖ < ‖ρ‖ → ‖ρ‖ < 1 → ∀ k : ℤ,
      ‖graded_subring_valuation_bounds.graded_component_sum c (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) k‖ * graded_subring_valuation_bounds.wt c ρ k ≤
        max ‖C‖ (max ‖ρ‖ (‖c‖ / ‖ρ‖) ^ (N + 1)) := by
    intro N ρ h1 h2
    have hρ : good_sequence_properties c 0 ρ := by
      refine ⟨Or.inr rfl, ?_, h2, ?_⟩
      · rintro rfl
        rw [norm_zero] at h1
        exact absurd h1 (not_lt.mpr (norm_nonneg _))
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
    exact graded_subring_valuation_bounds.derivation_coefficient_bound_graded_subring_valuation_bounds H hρ _ (h_choose_3 N (heX N)) η C N (eval_all_zero N ρ hρ)
  have h_deg := graded_subring_valuation_bounds.bounded_coefficient_approximation c C hc hE.thin hC (fun N => MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A)
    (fun N m => ub _ (h_log_height_6 N m)) (graded_subring_valuation_bounds.substitution_stability A e h_eight) hb
  refine graded_subring_valuation_bounds.aeval_div_membership_via_approximation z η c S h_finite hS1 mv_poly_bounded ?_ A analytic_bound C ?_
  · intro B' hB' b_nonneg h0
    have := (graded_subring_valuation_bounds.aeval_valuation_triple_bound H hF h_delta_bound_4 B' (fun m => ub _ (hB' m))).2.1 b_nonneg
    rw [h0, map_zero] at this
    exact zero_ne_one this
  · intro M
    obtain ⟨N, hMN, hk⟩ := h_deg M
    obtain ⟨existence_bounded_near_invariant_shifted, h_inv_hermitian, h_choose_7, hlo⟩ :=
      graded_subring_valuation_bounds.truncation_remainder_membership z η hz c C hC (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) (h_choose_3 N (heX N)) M hk
    have h_aeval_in_reflect : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N) ∈ implies_loc z c η :=
      ⟨1 - h_choose_witness_4 N, 1, fun m => ub _ (coeff_in_subring_closure_2 N m), one_le, nonzero_tuple_evaluation, by rw [map_one, div_one]⟩
    refine ⟨1 - h_choose_witness_4 N, existence_bounded_near_invariant_shifted * (1 - h_choose_witness_4 N) + (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] Φ - e N) * hat_predicate N,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - existence_bounded_near_invariant_shifted) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N),
      (mv_poly_bounded _ hlo _ h_aeval_in_reflect).1, coeff_in_subring_closure_2 N, ?_, coeff_zero_norm_one N, ?_, ?_⟩
    · intro m
      rw [MvPolynomial.coeff_add]
      refine add_mem (graded_subring_valuation_bounds.coeff_mul_mem_subring _ _ _ ?_ (coeff_in_subring_closure_2 N) m)
        (graded_subring_valuation_bounds.coeff_mul_mem_subring _ _ _ (h_coeff_in_closure_2 N) (h_choose_4 N) m)
      intro m'
      rcases h_inv_hermitian m' with h | h <;> rw [h]
      · exact zero_mem _
      · exact h_log_height_6 N m'
    · refine graded_subring_valuation_bounds.support_sum_bound_add M _ _ (graded_subring_valuation_bounds.support_sum_bound_mul M _ _ fun m hm => (h_choose_7 m hm).le)
        (graded_subring_valuation_bounds.support_sum_bound_mul M _ _ fun m hm => ?_)
      exact hMN.trans (h_degree_bound_21 N m hm).le
    · have hA' := congrArg (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]) (term_rrklvk N)
      simp only [map_add, map_mul, map_sub, hX2] at hA'
      have hq : algebraMap (PadicAlgCl p) F C * (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A - existence_bounded_near_invariant_shifted) / algebraMap (PadicAlgCl p) F C * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N)) =
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (MvPolynomial.bind₁ ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)), MvPolynomial.X 1, e N] A) - MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] existence_bounded_near_invariant_shifted) * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N) := by
        rw [map_sub]
        field_simp
      rw [map_add, map_mul, map_mul, hq]
      linear_combination (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (1 - h_choose_witness_4 N)) * hA' + (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] (hat_predicate N)) * aeval_product_eq N

theorem combined_construction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c)
    (hF : H.tendsto_cubic_bound η) (x : F) (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ x ≤ 1)
    (hu : ∀ a, stabilized_up_to_n c a → H.u a x ≤ 1) : x ∈ implies_loc z c η := by
  have hz : ∀ β : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F β ≠ 0 := fun β h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap β)
  have H_product_rule : ∀ l : List (PadicAlgCl p),
      (l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero (hz b) ih
  obtain ⟨n, C, s, hn, hC, hs, rfl⟩ := partial_fraction_decomposition_integral_set_coefficient_valuation hE x
  induction s generalizing n C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at boolean_component_weight hu ⊢
    by_cases hc : c = 0
    · subst hc
      exact division_closure_membership hE H hF hn hC boolean_component_weight
    · exact graded_subring_valuation_bounds hc hE H hF hn hC boolean_component_weight
  | cons α s ih =>
    have hα : stabilized_up_to_n c α := hs α List.mem_cons_self
    have hs' : ∀ β ∈ s, stabilized_up_to_n c β := fun β hβ => hs β (List.mem_cons_of_mem _ hβ)
    obtain ⟨h1, h2⟩ := derivation_approximation_property H hα
    have hle : ∀ t : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · exact (h1 t ht).le
    have hzb : ∀ β : PadicAlgCl p, H.u α (z - algebraMap (PadicAlgCl p) F β) ≤ 1 := by
      intro β
      have e : z - algebraMap (PadicAlgCl p) F β =
          (z - algebraMap (PadicAlgCl p) F α) + algebraMap (PadicAlgCl p) F (α - β) := by
        rw [map_sub]; ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le (hle _))
    have h_subset_span : ∀ l : List (PadicAlgCl p),
        H.u α ((l.map fun β => z - algebraMap (PadicAlgCl p) F β).prod) ≤ 1 := by
      intro l
      induction l with
      | nil => simp
      | cons b l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_one' (hzb b) ihl
    set well_typed_assignment := (s.map fun β => z - algebraMap (PadicAlgCl p) F β).prod with h_t_3
    have c_ne_top : algebraMap (PadicAlgCl p) F C ≠ 0 := by simpa using hC
    have hnlt : H.u α n < 1 := by
      have hx := hu α hα
      simp only [List.map_cons, List.prod_cons] at hx
      rw [← h_t_3] at hx
      have e : n = n / (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * well_typed_assignment)) *
          (algebraMap (PadicAlgCl p) F C * ((z - algebraMap (PadicAlgCl p) F α) * well_typed_assignment)) := by
        rw [div_mul_cancel₀]
        exact mul_ne_zero c_ne_top (mul_ne_zero (hz α) (H_product_rule s))
      rw [e, map_mul, map_mul, map_mul, h1 C hC, one_mul]
      calc _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * H.u α well_typed_assignment) :=
            by gcongr
        _ ≤ 1 * (H.u α (z - algebraMap (PadicAlgCl p) F α) * 1) :=
            by gcongr; exact h_subset_span s
        _ < 1 := by rw [one_mul, mul_one]; exact h2
    obtain ⟨e, he, hmem⟩ := derivation_divisibility_existence hE H hF hn hα hnlt
    have heq : n / (algebraMap (PadicAlgCl p) F C *
        ((α :: s).map fun β => z - algebraMap (PadicAlgCl p) F β).prod) =
        algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) /
          (algebraMap (PadicAlgCl p) F (e * C) * well_typed_assignment) := by
      have h_ne_symm : algebraMap (PadicAlgCl p) F e ≠ 0 := by simpa using he
      simp only [List.map_cons, List.prod_cons]
      rw [← h_t_3, map_mul]
      field_simp [hz α, H_product_rule s, c_ne_top, h_ne_symm]
    rw [heq] at boolean_component_weight hu ⊢
    exact ih _ _ hmem (mul_ne_zero he hC) hs' boolean_component_weight hu

end integral_set_coefficient_valuation

theorem integral_set_coefficient_valuation : derivation_element_implies_conclusion := by
  intro p _ F _ _ D z c η Φ hE H hF g hg
  obtain ⟨P, Q, hcop, hP, hQ, boolean_component_weight, hu⟩ := integral_set_coefficient_valuation.coprime_ratio_val_one hE.free H g hg
  refine ⟨P, Q, hcop, hP, hQ, integral_set_coefficient_valuation.combined_construction hE H hF _ (fun a ρ h => (boolean_component_weight a ρ h).le)
    (fun a h => (hu a h).le), ?_⟩
  rw [← inv_div]
  exact integral_set_coefficient_valuation.combined_construction hE H hF _ (fun a ρ h => by rw [map_inv₀, boolean_component_weight a ρ h, inv_one])
    (fun a h => by rw [map_inv₀, hu a h, inv_one])

theorem frobenius_map_zero_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] (φ : Valuation (ratfunc_over_padic_algcl p) Γ) (δ0 : ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p)
    (hδ : approximation_sequence p φ δ0) : δ0 0 = 0 := by
  have h := hδ.add 0 0
  rw [φ.map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, add_zero, sub_self,
    zero_sub, neg_eq_zero] at h
  exact h

theorem coeff_valuation_bound_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : ratfunc_over_padic_algcl p →+* F) (E : (ratfunc_over_padic_algcl p)[X]) (n : ℕ) :
    w (j (E.coeff n)) ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E := by
  have h := gauss_norm_coeff_le_approximate_derivation_valuation_extension (w.comap j) 1 E n
  rwa [one_pow, mul_one, Valuation.comap_apply] at h

theorem gauss_norm_and_additive_approximation_properties {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : ratfunc_over_padic_algcl p →+* F) (δ0 : ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) (hδ : approximation_sequence p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) :
    (∀ E : (ratfunc_over_padic_algcl p)[X], w (E.eval₂ j η) ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E) ∧
    (∀ E G : (ratfunc_over_padic_algcl p)[X], gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 (E - G) ≤
      max (gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E) (gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 G)) ∧
    ∀ E G : (ratfunc_over_padic_algcl p)[X], w (twist_eval j δ0 η s (E + G) - twist_eval j δ0 η s E - twist_eval j δ0 η s G) ≤
      w (p : F) * max (gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E) (gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 G) := by
  have h0 : δ0 0 = 0 := frobenius_map_zero_approximate_derivation_valuation_extension _ δ0 hδ
  refine ⟨fun E => ?_, fun E G => ?_, fun E G => ?_⟩
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (E.coeff n)) := mul_one _
      _ ≤ _ := coeff_valuation_bound_approximate_derivation_valuation_extension w j E n
  · refine Finset.sup_le fun n _ => ?_
    rw [coeff_sub]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total ((w.comap j) (E.coeff n)) ((w.comap j) (G.coeff n)) with h | h
    · rw [max_eq_right h]
      exact (gauss_norm_coeff_le_approximate_derivation_valuation_extension _ 1 G n).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (gauss_norm_coeff_le_approximate_derivation_valuation_extension _ 1 E n).trans (le_max_left _ _)
  · unfold twist_eval
    rw [derivative_add, eval₂_add]
    have hs : ∀ P : (ratfunc_over_padic_algcl p)[X], P.support ⊆ E.support ∪ G.support →
        P.sum (fun n e => j (δ0 e) * η ^ n) =
          ∑ n ∈ E.support ∪ G.support, j (δ0 (P.coeff n)) * η ^ n := fun P hP =>
      sum_eq_of_subset _ (fun n => by rw [h0, map_zero, zero_mul]) hP
    rw [hs _ support_add, hs E Finset.subset_union_left, hs G Finset.subset_union_right]
    have e : (∑ n ∈ E.support ∪ G.support, j (δ0 ((E + G).coeff n)) * η ^ n) +
          ((derivative E).eval₂ j η + (derivative G).eval₂ j η) * s -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (E.coeff n)) * η ^ n) +
          (derivative E).eval₂ j η * s) -
        ((∑ n ∈ E.support ∪ G.support, j (δ0 (G.coeff n)) * η ^ n) +
          (derivative G).eval₂ j η * s) =
        ∑ n ∈ E.support ∪ G.support,
          j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n)) * η ^ n := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_le _ fun n _ => ?_
    rw [map_mul, map_pow]
    have hA := hδ.add (E.coeff n) (G.coeff n)
    simp only [Valuation.comap_apply, map_natCast, ← coeff_add] at hA
    calc w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * w η ^ n
        ≤ w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hη n)
      _ = w (j (δ0 ((E + G).coeff n) - δ0 (E.coeff n) - δ0 (G.coeff n))) := mul_one _
      _ ≤ w (p : F) * max (w (j (E.coeff n))) (w (j (G.coeff n))) := hA
      _ ≤ _ := mul_le_mul' le_rfl
          (max_le_max (coeff_valuation_bound_approximate_derivation_valuation_extension w j E n) (coeff_valuation_bound_approximate_derivation_valuation_extension w j G n))

theorem semilinear_map_zero {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : approximation_sequence p φ δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  rw [add_zero, φ.map_zero, max_self, mul_zero, le_zero_iff, sub_self, zero_sub,
    Valuation.map_neg, Valuation.zero_iff] at h
  exact h

theorem semilinear_map_sum_approximation {p : ℕ} {K : Type} [Field K] {φ : Valuation K Γ} {δ : K → K}
    (hδ : approximation_sequence p φ δ) {ι : Type} (s : Finset ι) (f : ι → K) (M : Γ)
    (hf : ∀ x ∈ s, φ (f x) ≤ M) : φ (δ (∑ x ∈ s, f x) - ∑ x ∈ s, δ (f x)) ≤ φ p * M := by
  induction s using Finset.induction_on with
  | empty => simp [semilinear_map_zero hδ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : φ (∑ x ∈ t, f x) ≤ M :=
      φ.map_sum_le fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have e : δ (f a + ∑ x ∈ t, f x) - (δ (f a) + ∑ x ∈ t, δ (f x)) =
        (δ (f a + ∑ x ∈ t, f x) - δ (f a) - δ (∑ x ∈ t, f x)) +
        (δ (∑ x ∈ t, f x) - ∑ x ∈ t, δ (f x)) := by ring
    rw [e]
    refine (φ.map_add _ _).trans (max_le ((hδ.add _ _).trans ?_)
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    exact mul_le_mul_right (max_le (hf a (Finset.mem_insert_self a t)) hS) _

theorem coeff_of_mapped_polynomial_approximate_derivation_valuation_extension {K : Type} [Field K] (δ : K → K) (h0 : δ 0 = 0) (E : K[X])
    (m : ℕ) : (E.sum fun n e => monomial n (δ e)).coeff m = δ (E.coeff m) := by
  rw [Polynomial.sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, h0]

theorem eval_of_mapped_polynomial {K F : Type} [Field K] [Field F] (j : K →+* F) (δ : K → K) (η : F)
    (E : K[X]) :
    (E.sum fun n e => monomial n (δ e)).eval₂ j η = E.sum fun n e => j (δ e) * η ^ n := by
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

theorem eval_valuation_bound {K F : Type} [Field K] [Field F] (w : Valuation F Γ) (j : K →+* F)
    (η : F) (hη : w η ≤ 1) (P : K[X]) (C : Γ) (h : ∀ n, w (j (P.coeff n)) ≤ C) :
    w (P.eval₂ j η) ≤ C := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  exact mul_le_of_le_of_le_one (h n) (pow_le_one' hη n)

theorem multiplicative_approximation_error {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : ratfunc_over_padic_algcl p →+* F) (δ0 : ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) (hδ : approximation_sequence p (w.comap j) δ0) (η s : F)
    (hη : w η ≤ 1) (E G : (ratfunc_over_padic_algcl p)[X]) :
    w (twist_eval j δ0 η s (E * G) - E.eval₂ j η * twist_eval j δ0 η s G - G.eval₂ j η * twist_eval j δ0 η s E) ≤
      w (p : F) * (gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E * gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 G) := by
  have h0 := semilinear_map_zero hδ
  have hp : (w.comap j) (p : ratfunc_over_padic_algcl p) = w (p : F) := by
    rw [Valuation.comap_apply, map_natCast]
  have hE : ∀ i, (w.comap j) (E.coeff i) ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E := fun i => by
    simpa using gauss_norm_coeff_le_approximate_derivation_valuation_extension (w.comap j) 1 E i
  have hG : ∀ i, (w.comap j) (G.coeff i) ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 G := fun i => by
    simpa using gauss_norm_coeff_le_approximate_derivation_valuation_extension (w.comap j) 1 G i
  have hb : ∀ x : ℕ × ℕ, (w.comap j) (E.coeff x.1 * G.coeff x.2) ≤
      gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E * gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 G := fun x => by
    rw [Valuation.map_mul]
    exact mul_le_mul' (hE x.1) (hG x.2)
  have key : twist_eval j δ0 η s (E * G) - E.eval₂ j η * twist_eval j δ0 η s G -
      G.eval₂ j η * twist_eval j δ0 η s E =
      ((E * G).sum (fun n e => monomial n (δ0 e)) - E * G.sum (fun n e => monomial n (δ0 e))
        - E.sum (fun n e => monomial n (δ0 e)) * G).eval₂ j η := by
    unfold twist_eval
    rw [← eval_of_mapped_polynomial j δ0 η (E * G), ← eval_of_mapped_polynomial j δ0 η E,
      ← eval_of_mapped_polynomial j δ0 η G]
    simp only [Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul]
    ring
  rw [key]
  refine eval_valuation_bound w j η hη _ _ fun n => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    coeff_of_mapped_polynomial_approximate_derivation_valuation_extension δ0 h0, ← hp]
  simp only [coeff_of_mapped_polynomial_approximate_derivation_valuation_extension δ0 h0]
  rw [Polynomial.coeff_mul]
  show (w.comap j) _ ≤ _
  have e : δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * δ0 (G.coeff x.2) -
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1) * G.coeff x.2 =
      (δ0 (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, E.coeff x.1 * G.coeff x.2) -
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ0 (E.coeff x.1 * G.coeff x.2)) +
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (δ0 (E.coeff x.1 * G.coeff x.2) -
        E.coeff x.1 * δ0 (G.coeff x.2) - δ0 (E.coeff x.1) * G.coeff x.2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((w.comap j).map_add _ _).trans (max_le ?_ ?_)
  · exact semilinear_map_sum_approximation hδ _ _ _ fun x _ => hb x
  · refine (w.comap j).map_sum_le fun x _ => ?_
    have hm := hδ.mul (E.coeff x.1) (G.coeff x.2)
    rw [mul_comm (G.coeff x.2)] at hm
    exact hm.trans (mul_le_mul_right (by rw [← Valuation.map_mul]; exact hb x) _)

theorem finite_sum_norm_lt {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl p) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (norm_add_le_max_approximate_derivation_valuation_extension _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem polynomial_map_reindexing {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (N : ℕ) (hN : ∀ m ∈ A.support, m 1 ≤ N) :
    (∑ m ∈ A.support, C (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) * X ^ m 2 :
        (PadicAlgCl p)[X][X]).map (algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p)) =
      C (RatFunc.X ^ N) * candidate_list c A := by
  conv_rhs => rw [candidate_list, A.as_sum, map_sum, Finset.mul_sum]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN m hm)
  have hX : (RatFunc.X : ratfunc_over_padic_algcl p) ≠ 0 := RatFunc.X_ne_zero
  have key : algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) (C (A.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)))
      = RatFunc.X ^ N * (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) (A.coeff m) * (RatFunc.X ^ m 0 *
        (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) c / RatFunc.X) ^ m 1)) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C,
      hd, Nat.add_sub_cancel_left, map_mul, map_pow, div_pow]
    field_simp
    ring
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, key,
    Polynomial.algebraMap_apply]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow]
  ring

theorem minimal_polynomial_nonzero {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (thin : ‖c‖ < 1) (int : ∀ m, ‖Φ.coeff m‖ ≤ 1)
    (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) : (X - candidate_list c Φ : (ratfunc_over_padic_algcl p)[X]) ≠ 0 := by
  intro h0
  obtain ⟨t, height_of_finite_family_nonneg, height_eq_one_when_in_ring, htc⟩ : ∃ t : PadicAlgCl p, 0 < ‖t‖ ∧ ‖t‖ < 1 ∧ ‖c‖ ≤ ‖t‖ ^ 2 := by
    by_cases hc : c = 0
    · obtain ⟨t, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
      exact ⟨t, h1, h2, by rw [hc, norm_zero]; positivity⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
      have h2 : ‖t‖ ^ 2 = ‖c‖ := by rw [← norm_pow, ht]
      refine ⟨t, ?_, ?_, h2.ge⟩
      · rw [norm_pos_iff]
        rintro rfl
        exact hc (by rw [← ht]; ring)
      · by_contra hh
        push Not at hh
        nlinarith [norm_nonneg t]
  set N := Φ.support.sup (fun m => m 1) with card_def_x
  have main_result_with_hypotheses_padic_matrix_lie_algebra : candidate_list c Φ = X := (sub_eq_zero.mp h0).symm
  have hP := polynomial_map_reindexing c Φ N (fun m hm => Finset.le_sup (f := fun m => m 1) hm)
  rw [main_result_with_hypotheses_padic_matrix_lie_algebra] at hP
  have hP2 : (∑ m ∈ Φ.support, C (C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1))) * X ^ m 2 : (PadicAlgCl p)[X][X]) = C (X ^ N) * X := by
    apply Polynomial.map_injective _ (IsFractionRing.injective (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p))
    rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [map_pow, RatFunc.algebraMap_X]
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (fun Q : (PadicAlgCl p)[X][X] => (Q.coeff 1).eval t) hP2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.eval_finsetSum, apply_ite (Polynomial.eval t),
    Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ite_true] at homogeneous_form_eval_diophantine_approximation_main_2
  have hlt : ‖t ^ N‖ < ‖t‖ ^ N := by
    rw [← homogeneous_form_eval_diophantine_approximation_main_2]
    refine finite_sum_norm_lt _ _ (pow_pos height_of_finite_family_nonneg N) (fun m hm => ?_)
    split_ifs with h1
    · have hN : m 1 ≤ N := Finset.le_sup (f := fun m => m 1) hm
      have hb : ‖Φ.coeff m * c ^ m 1 * t ^ (m 0 + (N - m 1))‖ ≤
          ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖c‖ ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1))
            ≤ (‖t‖ ^ 2) ^ m 1 * ‖t‖ ^ (m 0 + (N - m 1)) := by gcongr
          _ = ‖t‖ ^ (N + (m 0 + m 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      refine lt_of_le_of_lt hb ?_
      by_cases height_zero_one_bound : m 0 + m 1 = 0
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [height_zero_one_bound, add_zero, hm1]
        exact mul_lt_of_lt_one_left (pow_pos height_of_finite_family_nonneg N) one
      · calc ‖Φ.coeff m‖ * ‖t‖ ^ (N + (m 0 + m 1)) ≤ 1 * ‖t‖ ^ (N + 1) :=
              mul_le_mul (int m) (pow_le_pow_of_le_one (norm_nonneg t) height_eq_one_when_in_ring.le (by omega))
                (by positivity) zero_le_one
          _ < ‖t‖ ^ N := by
              rw [one_mul, pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos height_of_finite_family_nonneg N) height_eq_one_when_in_ring
    · simpa using pow_pos height_of_finite_family_nonneg N
  rw [norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem aeval_evaluation_identity_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (c : PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (candidate_list c A).map (transcendental_lift_alg_hom hz).toRingHom = MvPolynomial.aeval
      ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] A := by
  have hX : transcendental_lift_alg_hom hz (RatFunc.X : ratfunc_over_padic_algcl p) = z := by
    rw [← RatFunc.algebraMap_X, transcendental_lift_maps_poly]
    simp
  have h1 : (candidate_list c A).map (transcendental_lift_alg_hom hz).toRingHom = Polynomial.mapAlgHom (transcendental_lift_alg_hom hz) (candidate_list c A) := rfl
  rw [h1, candidate_list, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  have hc : transcendental_lift_alg_hom hz (RatFunc.C c) = algebraMap (PadicAlgCl p) F c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (transcendental_lift_alg_hom hz).commutes c
  fin_cases i <;> simp [hX, hc, map_div₀]

theorem nested_aeval_equals_flat_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, X] A).eval η = MvPolynomial.aeval ![z, w, η] A := by
  have h1 : (MvPolynomial.aeval ![C z, C w, X] A).eval η =
      ((Polynomial.aeval η).restrictScalars (PadicAlgCl p))
        (MvPolynomial.aeval ![C z, C w, X] A) := by
    simp [Polynomial.coe_aeval_eq_eval]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f A) ?_
  funext i
  fin_cases i <;> simp

theorem mem_adjoin_of_transcendental {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : Transcendental (PadicAlgCl p) z) (r : ratfunc_over_padic_algcl p) :
    transcendental_lift_alg_hom hz r ∈ (PadicAlgCl p)⟮z⟯ := by
  have h : ∀ P : (PadicAlgCl p)[X], aeval z P ∈ (PadicAlgCl p)⟮z⟯ := fun P => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (fun i _ => IntermediateField.smul_mem _
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ z) _))
  rw [transcendental_lift_alg_hom, RatFunc.liftAlgHom_apply]
  exact div_mem (h _) (h _)


theorem minimal_polynomial_divisibility {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) :
    0 < (X - candidate_list c Φ).natDegree ∧ ∀ E : (ratfunc_over_padic_algcl p)[X],
      E.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η = 0 → (X - candidate_list c Φ) ∣ E := by
  have hm0 : (X - candidate_list c Φ : (ratfunc_over_padic_algcl p)[X]) ≠ 0 := minimal_polynomial_nonzero hE.thin hE.int hE.one
  have is_unit_preserved_under_ring_map : (X - candidate_list c Φ).map (transcendental_lift_alg_hom hE.free).toRingHom =
      (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]) := by
    rw [Polynomial.map_sub, Polynomial.map_X, aeval_evaluation_identity_approximate_derivation_valuation_extension]
  have bounded_integral_power_and_root : (X - candidate_list c Φ).eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η = 0 := by
    rw [← Polynomial.eval_map, is_unit_preserved_under_ring_map, eval_sub, eval_X, nested_aeval_equals_flat_aeval]
    exact sub_eq_zero.mpr hE.root
  refine ⟨Polynomial.natDegree_pos_of_eval₂_root hm0 _ bounded_integral_power_and_root
    (fun x hx => (map_eq_zero _).mp hx), fun E h_e_eq_zero => ?_⟩
  let L := (PadicAlgCl p)⟮z⟯
  let j_invariant_from_period_pair : ratfunc_over_padic_algcl p →+* L := (transcendental_lift_alg_hom hE.free).toRingHom.codRestrict L (mem_adjoin_of_transcendental hE.free)
  have hcomp : (algebraMap L F).comp j_invariant_from_period_pair = (transcendental_lift_alg_hom hE.free).toRingHom := by
    ext r
    rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q : (ratfunc_over_padic_algcl p)[X], aeval η (Q.map j_invariant_from_period_pair) = Q.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η := by
    intro Q
    rw [aeval_def, eval₂_map, hcomp]
  have m_ne_zero : (X - candidate_list c Φ).map j_invariant_from_period_pair ≠ 0 := Polynomial.map_ne_zero hm0
  have total_coeff_degree : ((X - candidate_list c Φ).map j_invariant_from_period_pair).natDegree = Module.finrank L F := by
    rw [natDegree_map, ← natDegree_map (f := (transcendental_lift_alg_hom hE.free).toRingHom), is_unit_preserved_under_ring_map]
    exact hE.least
  have hu : ((X - candidate_list c Φ).map j_invariant_from_period_pair).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr m_ne_zero)
  have h_nat_degree_bound : ((X - candidate_list c Φ).map j_invariant_from_period_pair * C ((X - candidate_list c Φ).map j_invariant_from_period_pair).leadingCoeff⁻¹).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv m_ne_zero
  have aeval_theta_zero : aeval η ((X - candidate_list c Φ).map j_invariant_from_period_pair * C ((X - candidate_list c Φ).map j_invariant_from_period_pair).leadingCoeff⁻¹) = 0 := by
    rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2, bounded_integral_power_and_root, zero_mul]
  have hint : IsIntegral L η := ⟨_, h_nat_degree_bound, by rwa [← aeval_def]⟩
  have htop : L⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hE.gen
  have hfr : (minpoly L η).natDegree = Module.finrank L F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_nat_degree_bound
    (minpoly.dvd L η aeval_theta_zero) (by rw [natDegree_mul_C hu, total_coeff_degree, hfr])
  have hdvd : (X - candidate_list c Φ).map j_invariant_from_period_pair ∣ E.map j_invariant_from_period_pair := by
    have h2 : minpoly L η ∣ E.map j_invariant_from_period_pair := minpoly.dvd L η (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact h_e_eq_zero)
    rw [← heq] at h2
    exact (dvd_mul_right _ _).trans h2
  exact (Polynomial.map_dvd_map' j_invariant_from_period_pair).mp hdvd

theorem mk_zero_zero_eq_one_approximate_derivation_valuation_extension : mk 0 0 = 1 := rfl

theorem valuation_norm_trichotomy {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) (t : PadicAlgCl p) :
    (‖t‖ ≤ 1 → v (algebraMap _ F t) ≤ 1) ∧ (‖t‖ < 1 → v (algebraMap _ F t) < 1) ∧
      (‖t‖ = 1 → v (algebraMap _ F t) = 1) := by
  by_cases ht : t = 0
  · subst ht
    simp
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [valuation_on_algebraic_closure v hr hn ht, ← mk_zero_zero_eq_one_approximate_derivation_valuation_extension]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [gamma_mk_le_iff_gamma_ordered_group_construction]
    rcases (Real.log_nonpos hpos.le h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩
  · refine lt_of_not_ge fun h' => ?_
    rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h'
    have := Real.log_neg hpos h
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · rw [h, Real.log_one]

theorem valuation_strict_monotone_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, valuation_int_part (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (height_one_spectrum_of_maximal : ‖t‖ < ‖s‖) : v (algebraMap _ F t) < v (algebraMap _ F s) := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at height_one_spectrum_of_maximal
    exact absurd height_one_spectrum_of_maximal (not_lt.mpr (norm_nonneg t))
  by_cases ht : t = 0
  · subst ht
    rw [map_zero, v.map_zero]
    exact zero_lt_iff.mpr (valuation_on_algebraic_closure v hr hn hs ▸ gamma_mk_ne_zero _ _)
  rw [valuation_on_algebraic_closure v hr hn ht, valuation_on_algebraic_closure v hr hn hs]
  refine lt_of_not_ge fun h' => ?_
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h'
  have := Real.log_lt_log (norm_pos_iff.mpr ht) height_one_spectrum_of_maximal
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem valuation_monomial_le_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (m : Fin 3 →₀ ℕ) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) ≤ 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  refine mul_le_one' hk (Finset.prod_le_one' fun i _ => ?_)
  rw [ψ.map_pow]
  exact pow_le_one' (hf i) _

theorem valuation_monomial_lt_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) (k : PadicAlgCl p) (hk : ψ (algebraMap _ R k) ≤ 1) :
    ψ (MvPolynomial.aeval f (MvPolynomial.monomial m k)) < 1 := by
  rw [MvPolynomial.aeval_monomial, ψ.map_mul, Finsupp.prod, map_prod]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [← Finset.mul_prod_erase _ _ hi]
  have h1 : ψ (f i ^ m i) < 1 := by
    rw [ψ.map_pow]
    exact pow_lt_one' (hf i) (Finsupp.mem_support_iff.mp hi)
  have h2 : ∏ j ∈ m.support.erase i, ψ (f j ^ m j) ≤ 1 := Finset.prod_le_one' fun j _ => by
    rw [ψ.map_pow]
    exact pow_le_one' (hf j).le _
  calc ψ (algebraMap _ R k) * (ψ (f i ^ m i) * ∏ j ∈ m.support.erase i, ψ (f j ^ m j))
      ≤ 1 * (ψ (f i ^ m i) * 1) := mul_le_mul' hk (mul_le_mul' le_rfl h2)
    _ < 1 := by rwa [one_mul, mul_one]

theorem valuation_polynomial_le_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) ≤ 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ψ (MvPolynomial.aeval f A) ≤ 1 := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [map_sum]
  exact ψ.map_sum_le fun m _ => valuation_monomial_le_one ψ f hf m _ (hc _ (hA m))

theorem valuation_polynomial_eq_one {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (ψ : Valuation R Γ) (f : Fin 3 → R) (hf : ∀ i, ψ (f i) < 1)
    (hc : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → ψ (algebraMap _ R k) ≤ 1)
    (hc1 : ∀ k : PadicAlgCl p, ‖k‖ = 1 → ψ (algebraMap _ R k) = 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (h0 : ‖A.coeff 0‖ = 1) : ψ (MvPolynomial.aeval f A) = 1 := by
  classical
  have hmem : (0 : Fin 3 →₀ ℕ) ∈ A.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    rw [h, norm_zero] at h0
    exact zero_ne_one h0
  have h_prod_bound : ψ (MvPolynomial.aeval f (∑ m ∈ A.support.erase 0,
      MvPolynomial.monomial m (A.coeff m))) < 1 := by
    rw [map_sum]
    exact ψ.map_sum_lt one_ne_zero fun m hm =>
      valuation_monomial_lt_one ψ f hf m (Finset.ne_of_mem_erase hm) _ (hc _ (hA m))
  have e0 : MvPolynomial.aeval f (MvPolynomial.monomial 0 (A.coeff 0)) =
      algebraMap _ R (A.coeff 0) := by
    simp [MvPolynomial.aeval_monomial]
  have h1 := hc1 _ h0
  conv_lhs => rw [MvPolynomial.as_sum A, ← Finset.add_sum_erase _ _ hmem]
  rw [map_add, e0, ψ.map_add_eq_of_lt_left (h1.symm ▸ h_prod_bound), h1]

theorem transcendental_X_maps_to_z {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) : transcendental_lift_alg_hom hz RatFunc.X = z := by
  rw [← RatFunc.algebraMap_X, transcendental_lift_maps_poly, aeval_X]

theorem derivation_valuation_bounds_approximate_derivation_valuation_extension {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) :
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap _ F c / z) < 1 := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  have hcst := valuation_norm_trichotomy (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  set P : (PadicAlgCl p)[X] := C a + C ρ * X with hP
  have hx : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P = z := by
    rw [hP]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [mul_div_cancel₀ _ h_comp_eq_rho]
    ring
  have hg := H.iterated_derivation_evaluation a ρ hA P
  rw [hx] at hg
  have imaginary_part_inequality : ‖a‖ < 1 := hA.1.elim (fun h => h.1) (fun h => by simp [h])
  have h_deg : ∀ n, ‖P.coeff n‖ < 1 := by
    intro n
    rcases n with _ | _ | n
    · simpa [hP] using imaginary_part_inequality
    · simpa [hP] using hA.2.2.1
    · simp [hP]
  have hle : ∀ n, P.coeff n ≠ 0 → H.v a ρ (algebraMap _ F (P.coeff n)) ≤ H.v a ρ z := by
    intro n hn
    rw [hg]
    exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr hn)
  have coordinate_satisfies_H : H.v a ρ z < 1 := by
    rw [hg, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))]
    exact fun n _ => (hcst _).2.1 (h_deg n)
  refine ⟨coordinate_satisfies_H, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  have hlt : H.v a ρ (algebraMap _ F c) < H.v a ρ z := by
    rcases lt_max_iff.mp hA.2.2.2 with h | h
    · have ha : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have e : P.coeff 0 = a := by simp [hP]
      refine lt_of_lt_of_le (valuation_strict_monotone_norm _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 0 (by rw [e]; exact ha)
      rwa [e] at h'
    · have e : P.coeff 1 = ρ := by simp [hP]
      refine lt_of_lt_of_le (valuation_strict_monotone_norm _ (H.real a ρ) (H.norm a ρ) h) ?_
      have h' := hle 1 (by rw [e]; exact hρ)
      rwa [e] at h'
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
  exact hlt

theorem polynomial_eval_and_valuation_triple {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c)
    (hF : H.tendsto_cubic_bound η) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (candidate_list c A).eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η =
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) →
      gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap (transcendental_lift_alg_hom hE.free).toRingHom) 1 (candidate_list c A) ≤ 1) ∧
    ((∀ m, ‖A.coeff m‖ ≤ 1) → ‖A.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1) := by
  set j := (transcendental_lift_alg_hom hE.free).toRingHom with hj
  have h_j_single : j RatFunc.X = z := transcendental_X_maps_to_z hE.free
  have hjc : ∀ k : PadicAlgCl p, j (algebraMap _ (ratfunc_over_padic_algcl p) k) = algebraMap _ F k :=
    fun k => (transcendental_lift_alg_hom hE.free).commutes k
  have j_maps_c_over_x : j (algebraMap _ (ratfunc_over_padic_algcl p) c / RatFunc.X) = algebraMap _ F c / z := by
    rw [map_div₀, h_j_single, hjc]
  have hcst := valuation_norm_trichotomy (H.v a ρ) (H.real a ρ) (H.norm a ρ)
  obtain ⟨coordinate_satisfies_H, v_aeval_eq_one⟩ := derivation_valuation_bounds_approximate_derivation_valuation_extension H hA
  have eta_le_one_2 : H.v a ρ η < 1 := hF.small a ρ hA
  refine ⟨?_, fun hA1 => ?_, fun hA1 h0 => ?_⟩
  · unfold candidate_list
    induction A using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eval₂_C]
      exact hjc k
    | add A B hA' hB' => rw [map_add, eval₂_add, hA', hB', map_add]
    | mul_X A i hA' =>
      rw [map_mul, eval₂_mul, hA', map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      fin_cases i
      · exact (eval₂_C j η).trans h_j_single
      · exact (eval₂_C j η).trans j_maps_c_over_x
      · exact eval₂_X j η
  · let φ := (H.v a ρ).comap j
    show gauss_valuation_approximate_derivation_valuation_extension φ one_ne_zero (candidate_list c A) ≤ 1
    have hφ : ∀ e : ratfunc_over_padic_algcl p, gauss_valuation_approximate_derivation_valuation_extension φ one_ne_zero (Polynomial.C e) = H.v a ρ (j e) := fun e =>
      (gauss_norm_const φ e).trans (Valuation.comap_apply _ _ _)
    refine valuation_polynomial_le_one _ _ (fun i => ?_) (fun k hk => ?_) A hA1
    · fin_cases i
      · exact (hφ RatFunc.X).trans_le (by rw [h_j_single]; exact coordinate_satisfies_H.le)
      · exact (hφ (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) c / RatFunc.X)).trans_le
          (by rw [j_maps_c_over_x]; exact v_aeval_eq_one.le)
      · show gauss_norm_approximate_derivation_valuation_extension φ 1 X ≤ 1
        rw [gauss_norm_approximate_derivation_valuation_extension, Polynomial.support_X]
        simp
    · rw [Polynomial.algebraMap_apply, hφ, hjc]
      exact (hcst k).1 hk
  · refine valuation_polynomial_eq_one _ _ (fun i => ?_) (fun k hk => (hcst k).1 hk)
      (fun k hk => (hcst k).2.2 hk) A hA1 h0
    fin_cases i
    · exact coordinate_satisfies_H
    · exact v_aeval_eq_one
    · exact eta_le_one_2

theorem valuation_eval_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (j : ratfunc_over_padic_algcl p →+* F) (η : F) (hη : w η ≤ 1) (E : (ratfunc_over_padic_algcl p)[X]) :
    w (E.eval₂ j η) ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine w.map_sum_le fun n _ => ?_
  rw [w.map_mul, w.map_pow]
  calc w (j (E.coeff n)) * w η ^ n ≤ w (j (E.coeff n)) :=
        mul_le_of_le_one_right' (pow_le_one' hη n)
    _ = (w.comap j) (E.coeff n) * 1 ^ n := by rw [Valuation.comap_apply, one_pow, mul_one]
    _ ≤ gauss_norm_approximate_derivation_valuation_extension (w.comap j) 1 E := gauss_norm_coeff_le_approximate_derivation_valuation_extension _ _ _ n

theorem rational_function_decomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c)
    (hF : H.tendsto_cubic_bound η) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (hP : valuation_algebraic_dependence_2 z c η) (g : F) :
    ∃ E E' : (ratfunc_over_padic_algcl p)[X], E'.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η ≠ 0 ∧
      g = E.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η / E'.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η ∧
      gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap (transcendental_lift_alg_hom hE.free).toRingHom) 1 E ≤
        H.v a ρ (E.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η) ∧
      gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap (transcendental_lift_alg_hom hE.free).toRingHom) 1 E' ≤
        H.v a ρ (E'.eval₂ (transcendental_lift_alg_hom hE.free).toRingHom η) := by
  by_cases hg : g = 0
  · refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · rw [gauss_norm_zero_approximate_derivation_valuation_extension]
      exact zero_le
    · rw [Polynomial.eval₂_one, Valuation.map_one, ← Polynomial.C_1, gauss_norm_const, Valuation.map_one]
  have hη : H.v a ρ η ≤ 1 := le_of_lt (hF.small a ρ hA)
  obtain ⟨P0, vandermonde_and_nonvanishing, -, hP0, h_log_height_nonneg_2, hu, hu'⟩ := hP g hg
  obtain ⟨A, B, coeff_is_algebraic, hBi, hB0, hAB⟩ := hu
  obtain ⟨A', B', term_bkgjsj, h_second_bound_2, poly_eval_nonzero, hAB'⟩ := hu'
  have moller_remainder : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤ 1 := by
    intro A hA'
    rw [← (polynomial_eval_and_valuation_triple hE H hF hA A).1]
    exact (valuation_eval_bound _ _ η hη _).trans ((polynomial_eval_and_valuation_triple hE H hF hA A).2.1 hA')
  have q_one_identity_bound := (polynomial_eval_and_valuation_triple hE H hF hA B).2.2 hBi hB0
  have h_eval_valuation := (polynomial_eval_and_valuation_triple hE H hF hA B').2.2 h_second_bound_2 poly_eval_nonzero
  have h_b_stable : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at q_one_identity_bound
    exact zero_ne_one q_one_identity_bound
  have hPz : aeval z P0 ≠ 0 := fun h => hP0 (transcendental_iff.mp hE.free P0 h)
  have hQz : aeval z vandermonde_and_nonvanishing ≠ 0 := fun h => h_log_height_nonneg_2 (transcendental_iff.mp hE.free vandermonde_and_nonvanishing h)
  have hu0 : g * aeval z vandermonde_and_nonvanishing / aeval z P0 ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have h1 : H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) ≤ 1 := by
    rw [hAB, map_div₀, q_one_identity_bound, div_one]
    exact moller_remainder A coeff_is_algebraic
  have h2 : H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0)⁻¹ ≤ 1 := by
    rw [inv_div, hAB', map_div₀, h_eval_valuation, div_one]
    exact moller_remainder A' term_bkgjsj
  have valuation_one_iff_unit : H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : Γ)
        = H.v a ρ ((g * aeval z vandermonde_and_nonvanishing / aeval z P0) * (g * aeval z vandermonde_and_nonvanishing / aeval z P0)⁻¹) := by
          rw [mul_inv_cancel₀ hu0, Valuation.map_one]
      _ = H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) * H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0)⁻¹ :=
          Valuation.map_mul _ _ _
      _ ≤ H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) * 1 := mul_le_mul' le_rfl h2
      _ = H.v a ρ (g * aeval z vandermonde_and_nonvanishing / aeval z P0) := mul_one _
  have h_a_2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A =
      (g * aeval z vandermonde_and_nonvanishing / aeval z P0) *
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B := by
    rw [hAB, div_mul_cancel₀ _ h_b_stable]
  have vA : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) = 1 := by
    rw [h_a_2, Valuation.map_mul, valuation_one_iff_unit, q_one_identity_bound, mul_one]
  set r : ratfunc_over_padic_algcl p := algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) P0 / algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) vandermonde_and_nonvanishing
    with hr
  have iterated_ratio_eq_g : (transcendental_lift_alg_hom hE.free).toRingHom r = aeval z P0 / aeval z vandermonde_and_nonvanishing := by
    rw [hr, map_div₀]
    exact congrArg₂ (· / ·) (transcendental_lift_maps_poly hE.free P0) (transcendental_lift_maps_poly hE.free vandermonde_and_nonvanishing)
  refine ⟨Polynomial.C r * candidate_list c A, candidate_list c B, ?_, ?_, ?_, ?_⟩
  · rw [(polynomial_eval_and_valuation_triple hE H hF hA B).1]
    exact h_b_stable
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, (polynomial_eval_and_valuation_triple hE H hF hA A).1,
      (polynomial_eval_and_valuation_triple hE H hF hA B).1, iterated_ratio_eq_g, h_a_2]
    field_simp
  · rw [gauss_norm_mul_eq_approximate_derivation_valuation_extension _ one_ne_zero, gauss_norm_const, Valuation.comap_apply, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, (polynomial_eval_and_valuation_triple hE H hF hA A).1, Valuation.map_mul, vA, mul_one]
    exact mul_le_of_le_one_right' ((polynomial_eval_and_valuation_triple hE H hF hA A).2.1 coeff_is_algebraic)
  · rw [(polynomial_eval_and_valuation_triple hE H hF hA B).1, q_one_identity_bound]
    exact (polynomial_eval_and_valuation_triple hE H hF hA B).2.1 hBi

theorem delta_difference_bound_approximate_derivation_valuation_extension {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ) (E E' H : S) (γ : Γ)
    (h_k_exists : ev E' ≠ 0) (hH : ev H ≠ 0) (cone_hypothesis : N E ≤ γ * w (ev E'))
    (h_bound_ne : N E' ≤ w (ev E')) (nat_le_mul_height : N H ≤ w (ev H)) :
    w (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * H) (E' * H) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E') ≤ w (p : F) * γ := by
  have he : w (ev E) ≤ γ * w (ev E') := (hQ.ev_ratio_norm_bound E).trans cone_hypothesis
  have hm1 := hQ.mul E H
  have exponential_inverse_for_level_two := hQ.mul E' H
  rw [mul_comm (ev H) (Δ E)] at hm1
  rw [mul_comm (ev H) (Δ E')] at exponential_inverse_for_level_two
  unfold wronskian_ratio_approximate_derivation_valuation_extension
  rw [map_mul, map_mul, quotient_difference_identity_approximate_derivation_valuation_extension _ _ _ _ _ _ _ _ h_k_exists hH]
  refine Valuation.map_sub_le _ ?_ ?_
  · have h := valuation_division_inequality_approximate_derivation_valuation_extension w (w (p : F) * γ) (Δ (E * H) - ev E * Δ H - Δ E * ev H)
      (ev E' * ev H) (ev E' * ev H) 1 ?_ (div_self (mul_ne_zero h_k_exists hH))
    · simpa using h
    · calc _ ≤ w (p : F) * (N E * N H) := hm1
        _ ≤ w (p : F) * ((γ * w (ev E')) * w (ev H)) :=
          mul_le_mul_right (mul_le_mul' cone_hypothesis nat_le_mul_height) _
        _ = w (p : F) * γ * w (ev E' * ev H) := by rw [map_mul]; ac_rfl
  · have h := valuation_division_inequality_approximate_derivation_valuation_extension w (w (p : F) * γ)
      (ev E * (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H))
      (ev E' * (ev E' * ev H)) (ev E' * (ev E' * ev H)) 1 ?_
      (div_self (mul_ne_zero h_k_exists (mul_ne_zero h_k_exists hH)))
    · simpa using h
    · calc _ = w (ev E) * w (Δ (E' * H) - ev E' * Δ H - Δ E' * ev H) := map_mul _ _ _
        _ ≤ (γ * w (ev E')) * (w (p : F) * (N E' * N H)) := mul_le_mul' he exponential_inverse_for_level_two
        _ ≤ (γ * w (ev E')) * (w (p : F) * (w (ev E') * w (ev H))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul' h_bound_ne nat_le_mul_height) _) _
        _ = w (p : F) * γ * w (ev E' * (ev E' * ev H)) := by
          rw [map_mul, map_mul]; ac_rfl

theorem delta_difference_cross_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_k_exists : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (cone_hypothesis : N E ≤ γ * w (ev E')) (h_bound_ne : N E' ≤ w (ev E'))
    (three_n_le_gn : N G ≤ γ * w (ev G')) (h_bound_ng : N G' ≤ w (ev G')) :
    w (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G') (E' * G') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (G * E') (G' * E')) ≤ w (p : F) * γ := by
  have hd : ev E' * ev G' ≠ 0 := mul_ne_zero h_k_exists hG'
  have key : wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G') (E' * G') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (G * E') (G' * E') =
      (Δ (E * G') - Δ (G * E')) / (ev E' * ev G') := by
    unfold wronskian_ratio_approximate_derivation_valuation_extension
    rw [mul_comm G' E']
    simp only [map_mul]
    rw [heq]
    field_simp
    ring
  rw [key]
  set T := E * G' - G * E' with hT
  have valuation_subring_integral_2 : ev T = 0 := by rw [hT, map_sub, map_mul, map_mul, heq, sub_self]
  have h_16 : T + G * E' = E * G' := sub_add_cancel _ _
  have hmax : max (N T) (N (G * E')) ≤ γ * w (ev E' * ev G') := by
    have h1 : N (E * G') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.norm_mul_3, map_mul, ← mul_assoc]; exact mul_le_mul' cone_hypothesis h_bound_ng
    have h2 : N (G * E') ≤ γ * w (ev E' * ev G') := by
      rw [hQ.norm_mul_3, map_mul, mul_comm (w (ev E')), ← mul_assoc]; exact mul_le_mul' three_n_le_gn h_bound_ne
    exact max_le ((hQ.subadditivity _ _).trans (max_le h1 h2)) h2
  have hnum : w (Δ (E * G') - Δ (G * E')) ≤ w (p : F) * γ * w (ev E' * ev G') := by
    have e : Δ (E * G') - Δ (G * E') = (Δ (T + G * E') - Δ T - Δ (G * E')) + Δ T := by
      rw [h_16]; ring
    rw [e, mul_assoc]
    refine (Valuation.map_add_le _ (hQ.add T (G * E')) ?_).trans (mul_le_mul_right hmax _)
    exact (hQ.ker T valuation_subring_integral_2).trans (mul_le_mul_right (le_max_left _ _) _)
  have h := valuation_division_inequality_approximate_derivation_valuation_extension w (w (p : F) * γ) (Δ (E * G') - Δ (G * E')) (ev E' * ev G')
    (ev E' * ev G') 1 hnum (div_self hd)
  simpa using h

theorem determinant_quotient_valuation_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ) (E E' G G' : S) (γ : Γ)
    (h_k_exists : ev E' ≠ 0) (hG' : ev G' ≠ 0) (heq : ev E * ev G' = ev G * ev E')
    (cone_hypothesis : N E ≤ γ * w (ev E')) (h_bound_ne : N E' ≤ w (ev E'))
    (three_n_le_gn : N G ≤ γ * w (ev G')) (h_bound_ng : N G' ≤ w (ev G')) :
    w (wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E' - wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G') ≤ w (p : F) * γ := by
  have h1 := delta_difference_bound_approximate_derivation_valuation_extension hQ E E' G' γ h_k_exists hG' cone_hypothesis h_bound_ne h_bound_ng
  have h2 := delta_difference_bound_approximate_derivation_valuation_extension hQ G G' E' γ hG' h_k_exists three_n_le_gn h_bound_ng h_bound_ne
  have h3 := delta_difference_cross_bound hQ E E' G G' γ h_k_exists hG' heq cone_hypothesis h_bound_ne three_n_le_gn h_bound_ng
  have e : wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E' - wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G' =
      (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G') (E' * G') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (G * E') (G' * E')) -
        (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G') (E' * G') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E') +
        (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (G * E') (G' * E') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G') := by ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h3 h1) h2

theorem valuation_div_bound_approximate_derivation_valuation_extension {F : Type} [Field F] {w : Valuation F Γ} {x y : F} {K : Γ} (hy : y ≠ 0)
    (h : w x ≤ K * w y) : w (x / y) ≤ K := by
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))]
  exact h

theorem valuation_mul_quotient_identity {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    w x = w (x / y) * w y := by
  rw [← map_mul, div_mul_cancel₀ x hy]

theorem determinant_sum_product_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ) (E E' G G' : S)
    (h_k_exists : ev E' ≠ 0) (hG' : ev G' ≠ 0) (cone_hypothesis : N E ≤ w (ev E)) (h_bound_ne : N E' ≤ w (ev E'))
    (three_n_le_gn : N G ≤ w (ev G)) (h_bound_ng : N G' ≤ w (ev G')) :
    w (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G' + G * E') (E' * G') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E' - wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G') ≤
      w (p : F) * max (w (ev E / ev E')) (w (ev G / ev G')) := by
  set M := max (w (ev E / ev E')) (w (ev G / ev G')) with hM
  have hwa : w (ev E) ≤ M * w (ev E') := by
    rw [valuation_mul_quotient_identity w h_k_exists]
    exact mul_le_mul_left (le_max_left _ _) _
  have hwc : w (ev G) ≤ M * w (ev G') := by
    rw [valuation_mul_quotient_identity w hG']
    exact mul_le_mul_left (le_max_right _ _) _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ev E' * ev G' ≠ 0 := mul_ne_zero h_k_exists hG'
  have h1 : N E * N G' ≤ M * (w (ev E') * w (ev G')) :=
    calc N E * N G' ≤ w (ev E) * w (ev G') := mul_le_mul' cone_hypothesis h_bound_ng
      _ ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
      _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
  have h2 : N G * N E' ≤ M * (w (ev E') * w (ev G')) :=
    calc N G * N E' ≤ w (ev G) * w (ev E') := mul_le_mul' three_n_le_gn h_bound_ne
      _ ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
      _ = M * (w (ev E') * w (ev G')) := by ac_rfl
  have hfin : ∀ X : Γ, X ≤ M * (w (ev E') * w (ev G')) →
      w (p : F) * X ≤ (w (p : F) * M) * w (ev E' * ev G') := by
    intro X hX
    calc w (p : F) * X ≤ w (p : F) * (M * (w (ev E') * w (ev G'))) := mul_le_mul_right hX _
      _ = (w (p : F) * M) * w (ev E' * ev G') := by rw [map_mul]; ac_rfl
  have fiber_product_construction := algebraic_fraction_decomposition_approximate_derivation_valuation_extension (ev E) (ev E') (ev G) (ev G') (Δ E) (Δ E') (Δ G) (Δ G')
    (Δ (E * G' + G * E')) (Δ (E * G')) (Δ (G * E')) (Δ (E' * G')) h_k_exists hG'
  simp only [wronskian_ratio_approximate_derivation_valuation_extension, map_add, map_mul]
  rw [fiber_product_construction]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · refine valuation_div_bound_approximate_derivation_valuation_extension homogeneous_poly_eval_bound_galois_valuation_analytic_structure ?_
    refine le_trans (hQ.add _ _) (hfin _ (max_le ?_ ?_))
    · rw [hQ.norm_mul_3]; exact h1
    · rw [hQ.norm_mul_3]; exact h2
  · refine valuation_div_bound_approximate_derivation_valuation_extension homogeneous_poly_eval_bound_galois_valuation_analytic_structure ?_
    have e : Δ (E * G') - ev E * Δ G' - Δ E * ev G' =
        Δ (E * G') - ev E * Δ G' - ev G' * Δ E := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h1)
  · refine valuation_div_bound_approximate_derivation_valuation_extension homogeneous_poly_eval_bound_galois_valuation_analytic_structure ?_
    have e : Δ (G * E') - ev G * Δ E' - Δ G * ev E' =
        Δ (G * E') - ev G * Δ E' - ev E' * Δ G := by ring
    rw [e]
    exact le_trans (hQ.mul _ _) (hfin _ h2)
  · refine valuation_div_bound_approximate_derivation_valuation_extension (mul_ne_zero homogeneous_poly_eval_bound_galois_valuation_analytic_structure homogeneous_poly_eval_bound_galois_valuation_analytic_structure) ?_
    have e : Δ (E' * G') - ev E' * Δ G' - Δ E' * ev G' =
        Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E' := by ring
    rw [map_mul, e]
    have hs : w (ev E * ev G' + ev G * ev E') ≤ M * (w (ev E') * w (ev G')) := by
      refine Valuation.map_add_le w ?_ ?_
      · rw [map_mul]
        calc w (ev E) * w (ev G') ≤ (M * w (ev E')) * w (ev G') := mul_le_mul_left hwa _
          _ = M * (w (ev E') * w (ev G')) := mul_assoc _ _ _
      · rw [map_mul]
        calc w (ev G) * w (ev E') ≤ (M * w (ev G')) * w (ev E') := mul_le_mul_left hwc _
          _ = M * (w (ev E') * w (ev G')) := by ac_rfl
    have he : w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') ≤
        w (p : F) * (w (ev E') * w (ev G')) :=
      le_trans (hQ.mul _ _) (mul_le_mul_right (mul_le_mul' h_bound_ne h_bound_ng) _)
    calc w (ev E * ev G' + ev G * ev E') * w (Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E')
        ≤ (M * (w (ev E') * w (ev G'))) * (w (p : F) * (w (ev E') * w (ev G'))) :=
          mul_le_mul' hs he
      _ = (w (p : F) * M) * w (ev E' * ev G' * (ev E' * ev G')) := by
          rw [map_mul, map_mul]; ac_rfl

theorem valuation_div_bound_general {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (g : Γ)
    (hy : y ≠ 0) (h : w x ≤ g * w y) : w (x / y) ≤ g := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  rw [Valuation.map_div, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ g * w y * (w y)⁻¹ := mul_le_mul_left h _
    _ = g := by rw [mul_assoc, mul_inv_cancel₀ hy', mul_one]

theorem determinant_product_algebraic_identity {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F)
    (E E' G G' : S) (h_k_exists : ev E' ≠ 0) (hG' : ev G' ≠ 0) :
    wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G) (E' * G') - ev E / ev E' * wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G' - ev G / ev G' * wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E' =
      (Δ (E * G) - ev E * Δ G - ev G * Δ E) / (ev E' * ev G') -
        ev E / ev E' * (ev G / ev G') *
          ((Δ (E' * G') - ev E' * Δ G' - ev G' * Δ E') / (ev E' * ev G')) := by
  unfold wronskian_ratio_approximate_derivation_valuation_extension
  rw [map_mul, map_mul]
  field_simp
  ring

theorem determinant_product_valuation_bound {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ) (E E' G G' : S)
    (h_k_exists : ev E' ≠ 0) (hG' : ev G' ≠ 0) (cone_hypothesis : N E ≤ w (ev E)) (h_bound_ne : N E' ≤ w (ev E'))
    (three_n_le_gn : N G ≤ w (ev G)) (h_bound_ng : N G' ≤ w (ev G')) :
    w (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E * G) (E' * G') - ev E / ev E' * wronskian_ratio_approximate_derivation_valuation_extension ev Δ G G' -
        ev G / ev G' * wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E') ≤
      w (p : F) * (w (ev E / ev E') * w (ev G / ev G')) := by
  have fiber_product_construction := determinant_product_algebraic_identity ev Δ E E' G G' h_k_exists hG'
  rw [fiber_product_construction]
  have ev_norm_eq : N E = w (ev E) := le_antisymm cone_hypothesis (hQ.ev_ratio_norm_bound E)
  have h_ev_norm_eq : N E' = w (ev E') := le_antisymm h_bound_ne (hQ.ev_ratio_norm_bound E')
  have norm_g_eq_w_ev : N G = w (ev G) := le_antisymm three_n_le_gn (hQ.ev_ratio_norm_bound G)
  have norm_eq_ev : N G' = w (ev G') := le_antisymm h_bound_ng (hQ.ev_ratio_norm_bound G')
  have hb : w (ev E') ≠ 0 := (Valuation.ne_zero_iff w).2 h_k_exists
  have hd : w (ev G') ≠ 0 := (Valuation.ne_zero_iff w).2 hG'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ev E' * ev G' ≠ 0 := mul_ne_zero h_k_exists hG'
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · apply valuation_div_bound_general w _ _ _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have h1 := hQ.mul E G
    rw [ev_norm_eq, norm_g_eq_w_ev] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Valuation.map_div, Valuation.map_div, Valuation.map_mul, div_eq_mul_inv,
      div_eq_mul_inv]
    have key : w (ev E) * (w (ev E'))⁻¹ * (w (ev G) * (w (ev G'))⁻¹) *
        (w (ev E') * w (ev G')) = w (ev E) * w (ev G) := by
      calc _ = w (ev E) * w (ev G) * (w (ev E') * (w (ev E'))⁻¹) *
            (w (ev G') * (w (ev G'))⁻¹) := by ac_rfl
        _ = w (ev E) * w (ev G) := by
          rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hd, mul_one, mul_one]
    rw [mul_assoc, key]
  · have h2 := hQ.mul E' G'
    rw [h_ev_norm_eq, norm_eq_ev, ← Valuation.map_mul] at h2
    have h3 := valuation_div_bound_general w _ _ _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure h2
    rw [Valuation.map_mul, Valuation.map_mul, mul_comm (w (p : F))]
    exact mul_le_mul_right h3 _

theorem existence_approximate_derivations {p : ℕ} {F S : Type} [Field F] [CommRing S] {w : Valuation F Γ}
    {ev : S →+* F} {N : S → Γ} {Δ : S → F} (hQ : derivation_bound_structure_approximate_derivation_valuation_extension p w ev N Δ)
    (hrep : ∀ g : F, ∃ E E' : S, ev E' ≠ 0 ∧ g = ev E / ev E' ∧ N E ≤ w (ev E) ∧
      N E' ≤ w (ev E')) :
    ∃ δ : F → F, (∀ g h, w (δ (g + h) - δ g - δ h) ≤ w (p : F) * max (w g) (w h)) ∧
      (∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w (p : F) * (w g * w h)) ∧
      ∀ E E' : S, ev E' ≠ 0 → N E ≤ w (ev E) → N E' ≤ w (ev E') →
        w (δ (ev E / ev E') - wronskian_ratio_approximate_derivation_valuation_extension ev Δ E E') ≤ w (p : F) * w (ev E / ev E') := by
  choose E E' h_k_exists hg hN hN' using hrep
  have sorted_enumeration_tail : ∀ g, ev (E g) = g * ev (E' g) := fun g =>
    ((eq_div_iff (h_k_exists g)).mp (hg g)).symm
  have pow_in_set : ∀ g, w (ev (E g)) = w g * w (ev (E' g)) := fun g => by rw [sorted_enumeration_tail g, map_mul]
  refine ⟨fun g => wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g) (E' g), ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_k_exists g) (h_k_exists h)
    have heq : ev (E (g + h)) * ev (E' g * E' h) =
        ev (E g * E' h + E h * E' g) * ev (E' (g + h)) := by
      simp only [map_mul, map_add]
      rw [sorted_enumeration_tail (g + h), sorted_enumeration_tail g, sorted_enumeration_tail h]
      ring
    have hN1 : N (E (g + h)) ≤ max (w g) (w h) * w (ev (E' (g + h))) :=
      (hN _).trans (by rw [pow_in_set]; gcongr; exact w.map_add g h)
    have hN2 : N (E g * E' h + E h * E' g) ≤ max (w g) (w h) * w (ev (E' g * E' h)) := by
      refine (hQ.N_add _ _).trans ?_
      rw [hQ.norm_mul_3, hQ.norm_mul_3, map_mul, map_mul]
      refine max_le ?_ ?_
      · calc N (E g) * N (E' h) ≤ w (ev (E g)) * w (ev (E' h)) := mul_le_mul' (hN g) (hN' h)
          _ = w g * (w (ev (E' g)) * w (ev (E' h))) := by rw [pow_in_set, mul_assoc]
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · calc N (E h) * N (E' g) ≤ w (ev (E h)) * w (ev (E' g)) := mul_le_mul' (hN h) (hN' g)
          _ = w h * (w (ev (E' g)) * w (ev (E' h))) := by rw [pow_in_set, mul_assoc, mul_comm (w (ev (E' h)))]
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have h_scaled_bound_5 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.norm_mul_3, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := determinant_quotient_valuation_bound hQ (E (g + h)) (E' (g + h)) (E g * E' h + E h * E' g)
      (E' g * E' h) (max (w g) (w h)) (h_k_exists _) hB heq hN1 (hN' _) hN2 h_scaled_bound_5
    have hH := determinant_sum_product_bound hQ (E g) (E' g) (E h) (E' h) (h_k_exists g) (h_k_exists h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hH
    have e : wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E (g + h)) (E' (g + h)) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g) (E' g) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E h) (E' h) =
        (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E (g + h)) (E' (g + h)) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g * E' h + E h * E' g) (E' g * E' h))
        + (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g * E' h + E h * E' g) (E' g * E' h) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g) (E' g)
          - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E h) (E' h)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hH)
  · intro g h
    dsimp only
    have hB : ev (E' g * E' h) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (h_k_exists g) (h_k_exists h)
    have heq : ev (E (g * h)) * ev (E' g * E' h) = ev (E g * E h) * ev (E' (g * h)) := by
      simp only [map_mul]
      rw [sorted_enumeration_tail (g * h), sorted_enumeration_tail g, sorted_enumeration_tail h]
      ring
    have hN1 : N (E (g * h)) ≤ w g * w h * w (ev (E' (g * h))) :=
      (hN _).trans (le_of_eq (by rw [pow_in_set, map_mul]))
    have hN2 : N (E g * E h) ≤ w g * w h * w (ev (E' g * E' h)) := by
      rw [hQ.norm_mul_3, map_mul]
      calc N (E g) * N (E h) ≤ w (ev (E g)) * w (ev (E h)) := mul_le_mul' (hN g) (hN h)
        _ = _ := by rw [pow_in_set, pow_in_set, map_mul]; simp only [mul_comm, mul_assoc, mul_left_comm]
    have h_scaled_bound_5 : N (E' g * E' h) ≤ w (ev (E' g * E' h)) := by
      rw [hQ.norm_mul_3, map_mul, map_mul]; exact mul_le_mul' (hN' g) (hN' h)
    have key := determinant_quotient_valuation_bound hQ (E (g * h)) (E' (g * h)) (E g * E h) (E' g * E' h)
      (w g * w h) (h_k_exists _) hB heq hN1 (hN' _) hN2 h_scaled_bound_5
    have hI := determinant_product_valuation_bound hQ (E g) (E' g) (E h) (E' h) (h_k_exists g) (h_k_exists h) (hN g) (hN' g)
      (hN h) (hN' h)
    rw [← hg g, ← hg h] at hI
    have e : wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E (g * h)) (E' (g * h)) - g * wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E h) (E' h)
        - h * wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g) (E' g) =
        (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E (g * h)) (E' (g * h)) - wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g * E h) (E' g * E' h))
        + (wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g * E h) (E' g * E' h) - g * wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E h) (E' h)
          - h * wronskian_ratio_approximate_derivation_valuation_extension ev Δ (E g) (E' g)) := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le key hI)
  · intro A A' hA' h_norm_convergence h_prime_avoidance
    dsimp only
    generalize hgd : ev A / ev A' = g
    have submatrix_from_rows : ev A = g * ev A' := by rw [← hgd, div_mul_cancel₀ _ hA']
    have heq : ev A * ev (E' g) = ev (E g) * ev A' := by rw [submatrix_from_rows, sorted_enumeration_tail g]; ring
    have cone_hypothesis : N A ≤ w g * w (ev A') := h_norm_convergence.trans (le_of_eq (by rw [submatrix_from_rows, map_mul]))
    have three_n_le_gn : N (E g) ≤ w g * w (ev (E' g)) := (hN g).trans (le_of_eq (pow_in_set g))
    have key := determinant_quotient_valuation_bound hQ A A' (E g) (E' g) (w g) hA' (h_k_exists g) heq cone_hypothesis h_prime_avoidance three_n_le_gn (hN' g)
    rw [w.map_sub_swap]
    exact key

theorem poly_deriv_at_zero {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : taylor_twist_by_linear_map l a 0 = 0 := by
  simp [taylor_twist_by_linear_map, ex]

theorem poly_deriv_at_one {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : taylor_twist_by_linear_map l a 1 = C (l 1) := by
  rw [← C_1, taylor_twist_constant, one_mul]

theorem poly_ring_hom_deriv_formula {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    frobenius_lift_quotient_rule l a (algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) P) =
      algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l a P - C (l 1) * P) := by
  unfold frobenius_lift_quotient_rule
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, poly_deriv_at_one]
  simp only [map_one, one_mul, one_pow, div_one, map_sub, map_mul]
  ring

theorem ring_hom_deriv_at_zero {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : frobenius_lift_quotient_rule l a 0 = 0 := by
  have h := poly_ring_hom_deriv_formula l a 0
  rw [map_zero, poly_deriv_at_zero, mul_zero, sub_zero, map_zero] at h
  exact h

theorem ring_hom_deriv_on_algebra_map {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a t : PadicAlgCl p) :
    frobenius_lift_quotient_rule l a (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) t) =
      algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) (t * l t - t * l 1) := by
  have e : ∀ x : PadicAlgCl p, algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) x =
      algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) (C x) := fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e, e, poly_ring_hom_deriv_formula, taylor_twist_constant, ← C_mul, ← C_sub, mul_comm (l 1) t]

theorem ring_hom_deriv_at_one {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) : frobenius_lift_quotient_rule l a 1 = 0 := by
  have h := ring_hom_deriv_on_algebra_map l a 1
  rw [map_one, one_mul, sub_self, map_zero] at h
  exact h

theorem ring_hom_deriv_linear_vanishes {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) :
    frobenius_lift_quotient_rule l a (RatFunc.X - algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) a) = 0 := by
  have e : RatFunc.X - algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) a =
      algebraMap (PadicAlgCl p)[X] (ratfunc_over_padic_algcl p) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hx : ex a (X - C a) = X := by simp [ex]
  have hd : taylor_twist_by_linear_map l a (X - C a) = C (l 1) * (X - C a) := by
    unfold taylor_twist_by_linear_map
    rw [hx, Polynomial.sum_X_index (by simp)]
    simp
  rw [e, poly_ring_hom_deriv_formula, hd, sub_self, map_zero]

theorem transcendental_deriv_extension_properties {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : log_approximation_properties p l) {z : F}
    (hz : Transcendental (PadicAlgCl p) z) (w : Valuation F Γ) (hr : ∀ g, valuation_int_part (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) (a : PadicAlgCl p)
    (η s : F) :
    twist_eval (transcendental_lift_alg_hom hz).toRingHom (frobenius_lift_quotient_rule l a) η s 1 = 0 ∧
    (∀ e, twist_eval (transcendental_lift_alg_hom hz).toRingHom (frobenius_lift_quotient_rule l a) η s (Polynomial.C e) = transcendental_lift_alg_hom hz (frobenius_lift_quotient_rule l a e)) ∧
    (∀ t, w (transcendental_lift_alg_hom hz (frobenius_lift_quotient_rule l a (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) t)) - algebraMap _ F (t * l t)) ≤
      w (p : F) * w (algebraMap _ F t)) ∧
    transcendental_lift_alg_hom hz (frobenius_lift_quotient_rule l a (RatFunc.X - algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p) a)) = 0 := by
  have hj0 : (transcendental_lift_alg_hom hz).toRingHom (frobenius_lift_quotient_rule l a 0) = 0 := by rw [ring_hom_deriv_at_zero, map_zero]
  have hC : ∀ e, twist_eval (transcendental_lift_alg_hom hz).toRingHom (frobenius_lift_quotient_rule l a) η s (Polynomial.C e) = transcendental_lift_alg_hom hz (frobenius_lift_quotient_rule l a e) := by
    intro e
    unfold twist_eval
    rw [Polynomial.sum_C_index (by rw [hj0, zero_mul]), derivative_C, eval₂_zero, zero_mul,
      add_zero, pow_zero, mul_one]
    rfl
  refine ⟨?_, hC, ?_, ?_⟩
  · rw [← C_1, hC, ← map_one (algebraMap (PadicAlgCl p) (ratfunc_over_padic_algcl p)), ring_hom_deriv_on_algebra_map, one_mul,
      sub_self, map_zero, map_zero]
  · intro t
    rw [ring_hom_deriv_on_algebra_map, AlgHom.commutes, ← map_sub,
      show t * l t - t * l 1 - t * l t = -(t * l 1) by ring, map_neg, Valuation.map_neg]
    refine valuation_p_bound w hr hn _ _ ?_
    have h1 : ‖l 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ := by
      have := hl.1 1 1 one_ne_zero one_ne_zero
      rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rw [ring_hom_deriv_linear_vanishes, map_zero]

end approximate_derivation_valuation_extension

theorem approximate_derivation_valuation_extension : main_implication_framework := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : valuation_algebraic_dependence_2 z c η := approximate_derivation_valuation_extension.integral_set_coefficient_valuation p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p →+* F, j = (approximate_derivation_valuation_extension.transcendental_lift_alg_hom hE.free).toRingHom := ⟨_, rfl⟩
  have hap : approximation_sequence p ((H.v a ρ).comap j) (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a) := hj ▸ approximate_derivation_valuation_extension.derivation_comap_frobenius_approximation hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨total_coeff_degree, hdvd⟩ := approximate_derivation_valuation_extension.minimal_polynomial_divisibility hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p)[X], m = X - approximate_derivation_valuation_extension.candidate_list c Φ := ⟨_, rfl⟩
  rw [← hm] at total_coeff_degree hdvd
  have homogeneous_form_eval_diophantine_approximation_main_2 : m.eval₂ j η = 0 := by
    have h1 := (approximate_derivation_valuation_extension.polynomial_eval_and_valuation_triple hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have kernel_nonzero_3 : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd kernel_nonzero_3
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have h_delta_m_ne_zero : approximate_derivation_valuation_extension.twist_eval j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a) η s m = 0 := by
    rw [approximate_derivation_valuation_extension.twist_eval, hs]
    field_simp
    ring
  obtain ⟨eval_bound_one, hsub, h_gauss_norm_approx⟩ := approximate_derivation_valuation_extension.gauss_norm_and_additive_approximation_properties (H.v a ρ) j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a) hap η s hη
  have h_mult_approx_error := approximate_derivation_valuation_extension.multiplicative_approximation_error (H.v a ρ) j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a) hap η s hη
  have hQ : approximate_derivation_valuation_extension.derivation_bound_structure_approximate_derivation_valuation_extension p (H.v a ρ) (Polynomial.eval₂RingHom j η) (approximate_derivation_valuation_extension.gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap j) 1)
      (approximate_derivation_valuation_extension.twist_eval j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a) η s) :=
    { ev_ratio_norm_bound := eval_bound_one
      S_N_zero_eq_omega := approximate_derivation_valuation_extension.gauss_norm_zero_approximate_derivation_valuation_extension _ _
      subadditivity := hsub
      N_add := approximate_derivation_valuation_extension.gauss_norm_add_le_approximate_derivation_valuation_extension _ _
      norm_mul_3 := approximate_derivation_valuation_extension.gauss_norm_mul_eq_approximate_derivation_valuation_extension _ one_ne_zero
      add := h_gauss_norm_approx
      mul := h_mult_approx_error
      ker := by
        intro E h_e_eq_zero
        obtain ⟨S, rfl⟩ := hdvd E h_e_eq_zero
        have h1 := h_mult_approx_error m S
        rw [homogeneous_form_eval_diophantine_approximation_main_2, h_delta_m_ne_zero, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [approximate_derivation_valuation_extension.gauss_norm_mul_eq_approximate_derivation_valuation_extension _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      approximate_derivation_valuation_extension.gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      approximate_derivation_valuation_extension.gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := approximate_derivation_valuation_extension.rational_function_decomposition hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', bound_add_diophantine_approximation_bounds_7, hmul, hcomp⟩ := approximate_derivation_valuation_extension.existence_approximate_derivations hQ hrep
  obtain ⟨hK1, hK2, h_one_le_pow, residue_ring_hom⟩ := approximate_derivation_valuation_extension.transcendental_deriv_extension_properties l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have j_eq_j_prime : ∀ e, approximate_derivation_valuation_extension.transcendental_lift_alg_hom hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [j_eq_j_prime] at hK2 h_one_le_pow residue_ring_hom
  have house_one_le_one_house_function_and_theta_polynomials : approximate_derivation_valuation_extension.gauss_norm_approximate_derivation_valuation_extension ((H.v a ρ).comap j) 1 (1 : (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, approximate_derivation_valuation_extension.gauss_norm_const]
    simp
  have key : ∀ e : approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p, H.v a ρ (δ' (j e) - j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [approximate_derivation_valuation_extension.gauss_norm_const]; simp) house_one_le_one_house_function_and_theta_polynomials
    simpa [approximate_derivation_valuation_extension.wronskian_ratio_approximate_derivation_valuation_extension, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a p)) + (j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) t)
    have h2 := h_one_le_pow t
    have ht : j (algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) t) = algebraMap _ F t := by
      rw [hj]; exact (approximate_derivation_valuation_extension.transcendental_lift_alg_hom hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a (algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) t))) +
          (j (approximate_derivation_valuation_extension.frobenius_lift_quotient_rule l a (algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have norm_nonneg_z : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) a)
    have h_weight_eq_7 : j (RatFunc.X - algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) a) = z - algebraMap _ F a := by
      have hX : approximate_derivation_valuation_extension.transcendental_lift_alg_hom hE.free RatFunc.X = z := by
        have := approximate_derivation_valuation_extension.transcendental_lift_maps_poly hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show approximate_derivation_valuation_extension.transcendental_lift_alg_hom hE.free (RatFunc.X - algebraMap _ (approximate_derivation_valuation_extension.ratfunc_over_padic_algcl p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [h_weight_eq_7, residue_ring_hom, sub_zero] at h1
    exact h1
  exact approximate_derivation_valuation_extension.integral_convergence_criterion l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨bound_add_diophantine_approximation_bounds_7, hmul, hprime⟩
    hc norm_nonneg_z

end bounded_height_framework.valuation_derivation_framework

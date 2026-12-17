import Proofs.subalgebra_extension_existence
import Proofs.valuation_coefficient_bounds

noncomputable section

open NumberField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
open integral_covering_and_lifting valuation_coefficients.valuation_coefficient_bounds

variable {E : Type} [Field E] [NumberField E] (w : FinitePlace E)

private def bounded_coeff_subalgebra : Subalgebra E E⸨X⸩ where
  carrier := {f | ∃ c, bounded_support_step {a | w a ≤ c} f}
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a 0 * max b 0, product_coeff_valuation_bound_valuation_coefficient_bounds_4 w (le_max_right _ _) (le_max_right _ _)
      (fun n => (ha n).trans (le_max_left _ _)) (fun n => (hb n).trans (le_max_left _ _))⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, fun n => ?_⟩
    show w ((f + g).coeff n) ≤ max a b
    rw [HahnSeries.coeff_add]
    exact (FinitePlace.add_le w _ _).trans (max_le_max (ha n) (hb n))
  algebraMap_mem' r := by
    refine ⟨w r, fun n => ?_⟩
    show w ((algebraMap E E⸨X⸩ r).coeff n) ≤ w r
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    split_ifs
    · exact le_rfl
    · rw [map_zero]; exact apply_nonneg w _

private def unit_ball_subring_subalgebra_extension_existence : Subring E⸨X⸩ where
  carrier := {f | bounded_support_step {a | w a ≤ 1} f}
  mul_mem' {f g} hf hg n := by
    have := product_coeff_valuation_bound_valuation_coefficient_bounds_4 w zero_le_one zero_le_one hf hg n
    rw [mul_one] at this
    exact this
  one_mem' n := by
    show w ((1 : E⸨X⸩).coeff n) ≤ 1
    rw [HahnSeries.coeff_one]
    split_ifs
    · rw [map_one]
    · rw [map_zero]; exact zero_le_one
  add_mem' {f g} hf hg n := by
    show w ((f + g).coeff n) ≤ 1
    rw [HahnSeries.coeff_add]
    exact (FinitePlace.add_le w _ _).trans (max_le (hf n) (hg n))
  zero_mem' n := by
    show w ((0 : E⸨X⸩).coeff n) ≤ 1
    rw [HahnSeries.coeff_zero, map_zero]; exact zero_le_one
  neg_mem' {f} hf n := by
    show w ((-f).coeff n) ≤ 1
    rw [HahnSeries.coeff_neg, map_neg_eq_map]; exact hf n

private def open_unit_ball_ideal : Ideal (unit_ball_subring_subalgebra_extension_existence w) where
  carrier := {f | ∀ n, w (f.1.coeff n) < 1}
  add_mem' {f g} hf hg n := by
    show w ((f.1 + g.1).coeff n) < 1
    rw [HahnSeries.coeff_add]
    exact (FinitePlace.add_le w _ _).trans_lt (max_lt (hf n) (hg n))
  zero_mem' n := by
    show w ((0 : E⸨X⸩).coeff n) < 1
    rw [HahnSeries.coeff_zero, map_zero]; exact one_pos
  smul_mem' c {f} hf n := by
    show w ((c.1 * f.1).coeff n) < 1
    rw [mul_comm]
    exact product_coeff_lt_one w hf c.2 n

private lemma open_unit_ball_ideal_is_prime : (open_unit_ball_ideal w).IsPrime where
  ne_top' h := by
    have h1 : (1 : unit_ball_subring_subalgebra_extension_existence w) ∈ open_unit_ball_ideal w := h ▸ Submodule.mem_top
    have := h1 0
    simp at this
  mem_or_mem' {f g} hfg := by
    by_contra hno
    push Not at hno
    obtain ⟨hf, hg⟩ := hno
    have key : ∀ x : unit_ball_subring_subalgebra_extension_existence w, x ∉ open_unit_ball_ideal w → ∃ n, w (x.1.coeff n) = 1 := by
      intro x hx
      change ¬ ∀ n, w (x.1.coeff n) < 1 at hx
      push Not at hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, le_antisymm (x.2 n) hn⟩
    obtain ⟨n, hn⟩ := product_unit_coefficient_exists w f.2 g.2 (key f hf) (key g hg)
    exact (hfg n).ne hn

private lemma coeff_bound_from_powers {d g : E⸨X⸩} (moller_character_formula : d ≠ 0)
    (hd : ∀ k : ℕ, d * g ^ k ∈ unit_ball_subring_subalgebra_extension_existence w) (n : ℤ) : w (g.coeff n) ≤ 1 := by
  classical
  by_contra hn
  push Not at hn
  set S := {m | 1 < w (g.coeff m)} with h_s_def_3
  have hS : S.IsWF := (g.isWF_support).subset fun m hm => by
    rw [HahnSeries.mem_support]
    intro h0
    simp only [h_s_def_3, Set.mem_ofPred_eq, h0, map_zero] at hm
    linarith
  have nonempty_set : S.Nonempty := ⟨n, hn⟩
  set j := hS.min nonempty_set
  have hj : 1 < w (g.coeff j) := hS.min_mem nonempty_set
  have hlt : ∀ m < j, w (g.coeff m) ≤ 1 := fun m hm => by
    by_contra h
    push Not at h
    exact hS.not_lt_min nonempty_set h hm
  set p := HahnSeries.truncLT j g
  have hp : p ∈ unit_ball_subring_subalgebra_extension_existence w := fun m => by
    show w (p.coeff m) ≤ 1
    rw [HahnSeries.coeff_truncLT]
    split_ifs with h
    · exact hlt m h
    · simp
  set r := g - p
  have hrc : ∀ m, r.coeff m = if m < j then 0 else g.coeff m := by
    intro m
    simp only [r, p, HahnSeries.coeff_sub, HahnSeries.coeff_truncLT]
    split_ifs <;> simp
  have hj0 : g.coeff j ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hj
    linarith
  have hr0 : r ≠ 0 := by
    intro h0
    have := hrc j
    rw [h0] at this
    exact hj0 (by simpa using this.symm)
  have add_order_eq_n : r.order = j := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      rw [hrc]
      simpa using hj0
    · by_contra hc
      push Not at hc
      have := hrc r.order
      simp only [hc, ite_true] at this
      exact hr0 (HahnSeries.coeff_order_eq_zero.mp this)
  have hlead : r.leadingCoeff = g.coeff j := by
    rw [HahnSeries.leadingCoeff_eq, add_order_eq_n, hrc]
    simp
  have hdr : ∀ k : ℕ, d * r ^ k ∈ unit_ball_subring_subalgebra_extension_existence w := by
    intro k
    have : d * r ^ k = ∑ i ∈ Finset.range (k + 1),
        (d * g ^ i) * ((-p) ^ (k - i) * (k.choose i : E⸨X⸩)) := by
      rw [show r = g + -p by simp [r, sub_eq_add_neg], add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hd i)
      (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ hp) _) (natCast_mem _ _))
  have hlc : ∀ k : ℕ, (d * r ^ k).leadingCoeff = d.leadingCoeff * g.coeff j ^ k := by
    intro k
    rw [HahnSeries.leadingCoeff_mul, ← hlead]
    congr 1
    induction k with
    | zero => simp [HahnSeries.leadingCoeff_one]
    | succ k ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]
  have hbound : ∀ k : ℕ, w d.leadingCoeff * w (g.coeff j) ^ k ≤ 1 := by
    intro k
    rw [← map_pow, ← map_mul, ← hlc, HahnSeries.leadingCoeff_eq]
    exact hdr k _
  have moller_column_decomposition : 0 < w d.leadingCoeff :=
    FinitePlace.pos_iff.mpr (HahnSeries.leadingCoeff_ne_zero.mpr moller_character_formula)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / w d.leadingCoeff) hj
  have := hbound k
  rw [div_lt_iff₀ moller_column_decomposition] at hk
  nlinarith

omit [NumberField E] in
private lemma coeff_C_mul_2 (t : E) (f : E⸨X⸩) (n : ℤ) :
    (HahnSeries.C t * f).coeff n = t * f.coeff n := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma integral_element_coefficient_extraction {f : E⸨X⸩}
    (hi : IsIntegral (bounded_coeff_subalgebra w) f) {c : E⸨X⸩} (hc : c ∈ bounded_coeff_subalgebra w) (hc0 : c ≠ 0)
    (hcf : c * f ∈ bounded_coeff_subalgebra w) :
    ∃ t : E, t ≠ 0 ∧ ∃ d : E⸨X⸩, d ≠ 0 ∧ ∀ k : ℕ, d * (HahnSeries.C t * f) ^ k ∈ unit_ball_subring_subalgebra_extension_existence w := by
  classical
  obtain ⟨P, p_eq_maximal_ideal, hP⟩ := hi
  set n := P.natDegree
  set a : ℕ → E⸨X⸩ := fun i => (P.coeff i : E⸨X⸩)
  choose B hB using fun i => (P.coeff i).2
  obtain ⟨centralizer_extension, hBc⟩ := hc
  obtain ⟨h_cf_decomp, h_cf_snd⟩ := hcf
  set M := 1 + ∑ i ∈ Finset.range (n + 1), |B i| + |centralizer_extension| + |h_cf_decomp|
  have sum_abs_nonneg : 0 ≤ ∑ i ∈ Finset.range (n + 1), |B i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hM1 : 1 ≤ M := by
    have := abs_nonneg centralizer_extension
    have := abs_nonneg h_cf_decomp
    linarith
  have analytic_at_m : ∀ i m, w ((a i).coeff m) ≤ M := by
    intro i m
    rcases le_or_gt i n with hi | hi
    · have h1 : |B i| ≤ ∑ j ∈ Finset.range (n + 1), |B j| :=
        Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have h2 : w ((a i).coeff m) ≤ B i := hB i m
      have := le_abs_self (B i)
      have := abs_nonneg centralizer_extension
      have := abs_nonneg h_cf_decomp
      linarith
    · have : a i = 0 := by simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      rw [this, HahnSeries.coeff_zero, map_zero]
      linarith
  have combined_geometry_hyp : ∀ m, w (c.coeff m) ≤ M := by
    intro m
    have h2 : w (c.coeff m) ≤ centralizer_extension := hBc m
    have := le_abs_self centralizer_extension
    have := abs_nonneg h_cf_decomp
    linarith
  have h_coeff_bound_21 : ∀ m, w ((c * f).coeff m) ≤ M := by
    intro m
    have h2 : w ((c * f).coeff m) ≤ h_cf_decomp := h_cf_snd m
    have := le_abs_self h_cf_decomp
    have := abs_nonneg centralizer_extension
    linarith
  obtain ⟨x, hx0, hx1⟩ := valuation_exists_nonunit w
  have m_pos_x : 0 < M := by linarith
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / M) hx1
  set t := x ^ e
  have height_of_finite_family_nonneg : t ≠ 0 := pow_ne_zero _ hx0
  have weight_bound_5 : w t * M ≤ 1 := by
    have : w t < 1 / M := by simpa [t, map_pow] using he
    rw [lt_div_iff₀ m_pos_x] at this
    exact this.le
  have wt_nonneg : 0 ≤ w t := apply_nonneg w t
  have h_weight_bound_13 : w t ≤ 1 := by nlinarith
  set T : E⸨X⸩ := HahnSeries.C t
  set g := T * f
  set c₀ := T * c
  have hc₀ : c₀ ∈ unit_ball_subring_subalgebra_extension_existence w := fun m => by
    show w (c₀.coeff m) ≤ 1
    rw [coeff_C_mul_2, map_mul]
    nlinarith [combined_geometry_hyp m, apply_nonneg w (c.coeff m)]
  have c_g_in_ball : c₀ * g ∈ unit_ball_subring_subalgebra_extension_existence w := fun m => by
    show w ((c₀ * g).coeff m) ≤ 1
    have : c₀ * g = T * (T * (c * f)) := by ring
    rw [this, coeff_C_mul_2, coeff_C_mul_2, map_mul, map_mul]
    have h3 := h_coeff_bound_21 m
    have h4 := apply_nonneg w ((c * f).coeff m)
    have h5 : w t * w ((c * f).coeff m) ≤ 1 := by nlinarith
    have reduction_coordinate_height_dichotomy : 0 ≤ w t * w ((c * f).coeff m) := mul_nonneg wt_nonneg h4
    nlinarith
  have valuation_subring_integral_2 : T ≠ 0 := by simpa [T] using height_of_finite_family_nonneg
  have c_nonneg_2 : c₀ ≠ 0 := mul_ne_zero valuation_subring_integral_2 hc0
  have hb : ∀ i < n, T ^ (n - i) * a i ∈ unit_ball_subring_subalgebra_extension_existence w := by
    intro i hi m
    show w ((T ^ (n - i) * a i).coeff m) ≤ 1
    rw [show T ^ (n - i) = HahnSeries.C (t ^ (n - i)) by simp [T, map_pow], coeff_C_mul_2,
      map_mul, map_pow]
    have h1 : w t ^ (n - i) ≤ w t := pow_le_of_le_one wt_nonneg h_weight_bound_13 (by omega)
    have h2 := analytic_at_m i m
    have h3 := apply_nonneg w ((a i).coeff m)
    have h4 : 0 ≤ w t ^ (n - i) := pow_nonneg wt_nonneg _
    nlinarith
  have hrel : g ^ n = -∑ i ∈ Finset.range n, T ^ (n - i) * a i * g ^ i := by
    have h0 := hP
    rw [p_eq_maximal_ideal.as_sum] at h0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h0
    have hsum : f ^ n = -∑ i ∈ Finset.range n, a i * f ^ i := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [a] using h0
    rw [show g ^ n = T ^ n * f ^ n from mul_pow T f n, hsum, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← pow_sub_mul_pow T (Finset.mem_range.mp hi).le, mul_pow]
    ring
  refine ⟨t, height_of_finite_family_nonneg, c₀ ^ n, pow_ne_zero _ c_nonneg_2, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases le_or_gt k n with hk | hk
    · have : c₀ ^ n * g ^ k = c₀ ^ (n - k) * (c₀ * g) ^ k := by
        rw [mul_pow c₀ g k, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      rw [this]
      exact Subring.mul_mem _ (Subring.pow_mem _ hc₀ _) (Subring.pow_mem _ c_g_in_ball _)
    · have hk' : g ^ k = g ^ (k - n) * g ^ n := by rw [← pow_add, Nat.sub_add_cancel hk.le]
      have : c₀ ^ n * g ^ k =
          -∑ i ∈ Finset.range n, (T ^ (n - i) * a i) * (c₀ ^ n * g ^ (k - n + i)) := by
        rw [hk', hrel, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
      rw [this]
      exact Subring.neg_mem _ (Subring.sum_mem _ fun i hi => Subring.mul_mem _
        (hb i (Finset.mem_range.mp hi)) (ih _ (by have := Finset.mem_range.mp hi; omega)))

private lemma integral_implies_bounded {f : E⸨X⸩} (hi : IsIntegral (bounded_coeff_subalgebra w) f)
    {c : E⸨X⸩} (hc : c ∈ bounded_coeff_subalgebra w) (hc0 : c ≠ 0) (hcf : c * f ∈ bounded_coeff_subalgebra w) :
    f ∈ bounded_coeff_subalgebra w := by
  obtain ⟨t, height_of_finite_family_nonneg, d, moller_character_formula, hd⟩ := integral_element_coefficient_extraction w hi hc hc0 hcf
  have h_t_pos : 0 < w t := FinitePlace.pos_iff.mpr height_of_finite_family_nonneg
  refine ⟨1 / w t, fun n => ?_⟩
  have h1 := coeff_bound_from_powers w moller_character_formula hd n
  rw [coeff_C_mul_2, map_mul] at h1
  show w (f.coeff n) ≤ 1 / w t
  rw [le_div_iff₀ h_t_pos]
  linarith [mul_comm (w t) (w (f.coeff n))]

theorem number_field_subalgebra_existence_subalgebra_extension_existence_3 : valuation_coefficients := by
  intro E _ _ w
  have := open_unit_ball_ideal_is_prime w
  set A := LocalSubring.ofPrime (unit_ball_subring_subalgebra_extension_existence w) (open_unit_ball_ideal w)
  obtain ⟨V, hle, hloc⟩ := A.exists_le_valuationSubring
  have hball : ∀ f, bounded_support_step {a | w a ≤ 1} f → f ∈ A.toSubring := fun f hf ↦
    LocalSubring.le_ofPrime _ _ hf
  have hinv : ∀ f, bounded_support_step {a | w a ≤ 1} f → (∃ n, w (f.coeff n) = 1) → f⁻¹ ∈ A.toSubring := by
    intro f hf hn
    have hq : (⟨f, hf⟩ : unit_ball_subring_subalgebra_extension_existence w) ∈ (open_unit_ball_ideal w).primeCompl := by
      obtain ⟨n, hn⟩ := hn
      exact fun h ↦ (h n).ne hn
    obtain ⟨u, hu⟩ := IsLocalization.map_units A.toSubring (⟨_, hq⟩ : (open_unit_ball_ideal w).primeCompl)
    have h1 : ((u⁻¹ : A.toSubringˣ) : E⸨X⸩) * f = 1 := by
      have := congrArg (fun x : A.toSubring ↦ (x : E⸨X⸩)) u.inv_mul
      rw [hu] at this
      simp at this
      exact this
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact ((u⁻¹ : A.toSubringˣ) : A.toSubring).2
  have h_j_bound_5 : ∀ f (hf : bounded_support_step {a | w a ≤ 1} f), (∀ n, w (f.coeff n) < 1) →
      ¬ IsUnit (⟨f, hball f hf⟩ : A.toSubring) := by
    intro f hf hs hu
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff A.toSubring (open_unit_ball_ideal w)
      (⟨f, hf⟩ : unit_ball_subring_subalgebra_extension_existence w)).mpr hs
    exact this hu
  have hnorm : ∀ a ∈ bounded_coeff_subalgebra w, a ≠ 0 → ∃ c : E, c ≠ 0 ∧
      bounded_support_step {a | w a ≤ 1} (HahnSeries.C c * a) ∧ (∃ k, w ((HahnSeries.C c * a).coeff k) = 1) ∧
      ((∃ n, 1 < w (a.coeff n)) → w c < 1) := by
    intro a ha ha0
    obtain ⟨m, hm0, hm⟩ := laurent_series_coeff_max_exists w ha ha0
    have hpos : 0 < w (a.coeff m) := (FinitePlace.pos_iff).mpr hm0
    have hcoeff : ∀ k, (HahnSeries.C (a.coeff m)⁻¹ * a).coeff k = (a.coeff m)⁻¹ * a.coeff k := by
      intro k
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    refine ⟨(a.coeff m)⁻¹, inv_ne_zero hm0, fun k ↦ ?_, ⟨m, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    · show w ((HahnSeries.C (a.coeff m)⁻¹ * a).coeff k) ≤ 1
      rw [hcoeff, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
      exact hm k
    · rw [hcoeff, inv_mul_cancel₀ hm0, map_one]
    · rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (hn.trans_le (hm n))
  refine ⟨bounded_coeff_subalgebra w, V, fun f ↦ Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro f hfB
    constructor
    · intro h_f_property n
      by_contra hn'
      have hn : 1 < w (f.coeff n) := lt_of_not_ge hn'
      have rational_in_zmultiples_implies_zero : f ≠ 0 := by
        rintro rfl
        simp at hn
        linarith
      obtain ⟨c, hc0, hh, norm_le_one_2, hc⟩ := hnorm f hfB rational_in_zmultiples_implies_zero
      have hwc := hc ⟨n, hn⟩
      have hC : bounded_support_step {a | w a ≤ 1} (HahnSeries.C c : E⸨X⸩) := fun k ↦ by
        show w ((HahnSeries.C c : E⸨X⸩).coeff k) ≤ 1
        rw [HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs <;> simp [hwc.le]
      have hCs : ∀ k, w ((HahnSeries.C c : E⸨X⸩).coeff k) < 1 := fun k ↦ by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs <;> simp [hwc]
      have valuation_compat_4 : (HahnSeries.C c : E⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero hc0
      have hx : HahnSeries.C c * (HahnSeries.C c * f)⁻¹ = f⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ valuation_compat_4, one_mul]
      have hxA : f⁻¹ ∈ A.toSubring := hx ▸ A.toSubring.mul_mem (hball _ hC) (hinv _ hh norm_le_one_2)
      have norm_sq_eq_3 : ¬ IsUnit (⟨f⁻¹, hxA⟩ : A.toSubring) := by
        intro hu
        have : (⟨f⁻¹, hxA⟩ : A.toSubring) =
            ⟨_, hball _ hC⟩ * ⟨(HahnSeries.C c * f)⁻¹, hinv _ hh norm_le_one_2⟩ := Subtype.ext hx.symm
        rw [this] at hu
        exact h_j_bound_5 _ hC hCs (isUnit_of_mul_isUnit_left hu)
      apply norm_sq_eq_3
      apply hloc.map_nonunit
      refine ⟨⟨⟨f⁻¹, hle hxA⟩, ⟨f, h_f_property⟩, ?_, ?_⟩, rfl⟩
      · ext
        simp [inv_mul_cancel₀ rational_in_zmultiples_implies_zero]
      · ext
        simp [mul_inv_cancel₀ rational_in_zmultiples_implies_zero]
    · intro hf
      exact hle (hball f hf)
  · rintro f hi ⟨c, hc, hc0, hcf⟩
    exact integral_implies_bounded w hi hc hc0 hcf
  · rintro f ⟨c, hc⟩
    exact ⟨c, fun n ↦ (derivative_coeff_valuation_bound_valuation_coefficient_bounds_4 w f n).trans (hc (n + 1))⟩
  · intro u hu
    have nonvanishing_log_representation : ∀ a ∈ bounded_coeff_subalgebra w, a ≠ 0 →
        LaurentSeries.derivative E a / a ∈ A.toSubring := by
      intro a ha ha0
      obtain ⟨c, hc0, hh, norm_le_one_2, -⟩ := hnorm a ha ha0
      have hD : bounded_support_step {a | w a ≤ 1} (LaurentSeries.derivative E (HahnSeries.C c * a)) :=
        fun k ↦ (derivative_coeff_valuation_bound_valuation_coefficient_bounds_4 w _ k).trans (hh (k + 1))
      have valuation_compat_4 : (HahnSeries.C c : E⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero hc0
      have : LaurentSeries.derivative E a / a =
          LaurentSeries.derivative E (HahnSeries.C c * a) * (HahnSeries.C c * a)⁻¹ := by
        rw [HahnSeries.C_mul_eq_smul, map_smul, ← HahnSeries.C_mul_eq_smul,
          ← HahnSeries.C_mul_eq_smul, mul_inv, div_eq_mul_inv]
        field_simp
      rw [this]
      exact A.toSubring.mul_mem (hball _ hD) (hinv _ hh norm_le_one_2)
    rw [Subfield.mem_closure_iff] at hu
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subring.closure (bounded_coeff_subalgebra w : Set E⸨X⸩) = (bounded_coeff_subalgebra w).toSubring :=
      Subring.closure_eq (bounded_coeff_subalgebra w).toSubring
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at ha hb
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases corollary_Q : b = 0
    · simp [corollary_Q]
    have h1 : LaurentSeries.derivative E a =
        LaurentSeries.derivative E (a / b) * b + a / b * LaurentSeries.derivative E b := by
      rw [← laurent_derivative_mul, div_mul_cancel₀ _ corollary_Q]
    have key : LaurentSeries.derivative E (a / b) / (a / b) =
        LaurentSeries.derivative E a / a - LaurentSeries.derivative E b / b := by
      rw [h1]
      field_simp
      ring
    rw [key]
    exact hle (A.toSubring.sub_mem (nonvanishing_log_representation a ha ha0) (nonvanishing_log_representation b hb corollary_Q))

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure

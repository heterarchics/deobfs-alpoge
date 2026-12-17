import Proofs.witt_vector_filtration_12
import Proofs.finite_place_norm_bounds
import Proofs.witt_vector_filtration_norm

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace place_log_height_bounds

variable {F : Type} [Field F]

theorem absval_pow_neg_le_one_iff_log_bound (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have bound_monotone_exponent : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos bound_monotone_exponent _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

theorem absval_div_pow_le_one_iff_log_bound (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have bound_monotone_exponent : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos bound_monotone_exponent _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith

theorem floor_div_inequalities {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
    (⌊a / t⌋).natAbs ≤ W ∧ (⌊a / t⌋ : ℝ) * t ≤ a ∧ a ≤ ((⌊a / t⌋ + 1 : ℤ) : ℝ) * t := by
  have hq : |a / t| ≤ W := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact ha
  have h1 := Int.floor_le (a / t)
  have h2 := Int.lt_floor_add_one (a / t)
  have hlo : -(W : ℝ) ≤ a / t := (abs_le.1 hq).1
  have hhi : a / t ≤ W := (abs_le.1 hq).2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : -(W : ℤ) ≤ ⌊a / t⌋ := Int.le_floor.2 (by push_cast; linarith)
    have e2 : ⌊a / t⌋ ≤ (W : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  · have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  · have := mul_le_mul_of_nonneg_right h2.le ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    push_cast
    linarith

theorem product_formula_log_height_place_log_height_bounds_3 [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log (w x)| + ∑ᶠ w :
        FinitePlace F, |Real.log (w x)| =
      2 * Height.logHeight₁ x := by
  have hsupp : ∀ y : F, y ≠ 0 → (Function.support fun w : FinitePlace F =>
      Real.posLog (w y)).Finite := by
    intro y hy
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.posLog_one]
  have hinv : ∀ w : FinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  have hinv' : ∀ w : InfinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  simp_rw [Real.abs_log_eq_posLog_add_posLog_inv, hinv, hinv']
  rw [finsum_add_distrib (hsupp x hx) (hsupp _ (inv_ne_zero hx))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 := NumberField.logHeight₁_eq x
  have e2 := NumberField.logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at e2
  linarith

theorem finite_place_primorial_triviality [NumberField F] (w : FinitePlace F) {W : ℕ}
    (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra kernel_nonzero
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (finite_place_norm_bounds.finite_place_nat_le_one_finite_place_norm_bounds_3 w _) kernel_nonzero
  obtain ⟨q, hq, h_fourth_component, h_prime_zeta_trunc⟩ := finite_place_norm_bounds.exists_prime_factor_with_small_place w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) h_fourth_component).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by
    rw [hc]; push_cast; exact map_mul w _ _
  have h2 := finite_place_norm_bounds.finite_place_nat_le_one_finite_place_norm_bounds_3 w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith

theorem exists_integer_exponents_approximation {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F}
    (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧
        v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (floor_div_inequalities ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := floor_div_inequalities (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(absval_pow_neg_le_one_iff_log_bound v (hx l) hu _).2 h1, (absval_div_pow_le_one_iff_log_bound v (hx l) hu _).2 h2⟩

theorem kind_two_cost_bound {ι : Type} [Fintype ι] {κ : monomial_kind ι} {W : ℕ} (D : ℕ) (hL : κ.bounded_error_term W)
    (hk : κ.kind = 2) : (κ.monomial_kind_degree D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.monomial_kind_degree D W = W + ∑ l, (κ.e l).natAbs := by simp [monomial_kind.monomial_kind_degree, hk]
  have : κ.monomial_kind_degree D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this

theorem infinite_place_approximation_bound {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F]
    (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.monomial_kind_degree D W : ℝ) * -Real.log (w u) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have zero_character_bounded_denominator : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have h_log_sum_bound : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_integer_exponents_approximation w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans h_log_sum_bound
  let κ : monomial_kind ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.bounded_error_term W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, homogeneous_form_eval_diophantine_approximation_main_2, ?_⟩
  have hp := kind_two_cost_bound D hL rfl
  calc (κ.monomial_kind_degree D W : ℝ) * -Real.log (w u) ≤
        ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp

theorem finite_place_primorial_log_nonneg [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (finite_place_norm_bounds.finite_place_nat_le_one_finite_place_norm_bounds_3 w _))

theorem finite_place_log_norm_bound [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (finite_place_norm_bounds.finite_place_nat_le_one_finite_place_norm_bounds_3 w _) hw
  have h1 := finite_place_norm_bounds.order_ge_one_if_place_lt_one w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 :=
      Real.log_pos (finite_place_norm_bounds.finite_place_norm_gt_one_finite_place_norm_bounds_3 w)
  have h_coeff_eq_4 : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [finite_place_norm_bounds.neg_log_finite_place_eq_order_times_log_norm w h0]
  nlinarith

theorem finite_place_approximation_nontrivial {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (quadratic_form_real_part_nonnegativity : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.monomial_kind_degree D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have l_pos : 0 < L := Real.log_pos (finite_place_norm_bounds.finite_place_norm_gt_one_finite_place_norm_bounds_3 w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have height_bounded_of_strict : order w u = 1 := by
    have h := finite_place_norm_bounds.neg_log_finite_place_eq_order_times_log_norm w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ l_pos.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => finite_place_norm_bounds.neg_log_finite_place_eq_order_times_log_norm w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos l_pos, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have euler_eval_in_span : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 l_pos
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero quadratic_form_real_part_nonnegativity
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have h_nilpotent : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(absval_pow_neg_le_one_iff_log_bound w.1 (hx l) hu _).2 ?_,
        (absval_div_pow_le_one_iff_log_bound w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := finite_place_primorial_log_nonneg w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : monomial_kind ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨euler_eval_in_span, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ =>
        ⟨height_bounded_of_strict, ?_⟩, ?_⟩
    · simpa [κ] using h_nilpotent 0 le_rfl l
    · exact finite_place_primorial_triviality w hp hi₀ (euler_eval_in_span i₀)
    · have degree_bound_eq : (κ.monomial_kind_degree D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, monomial_kind.monomial_kind_degree]
      rw [degree_bound_eq, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : monomial_kind ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨euler_eval_in_span, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h =>
        absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using h_nilpotent 1 zero_le_one l
    · have degree_bound_eq : (κ.monomial_kind_degree D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, monomial_kind.monomial_kind_degree]
      have log_abs_ideal_bound := finite_place_log_norm_bound w hp
      rw [degree_bound_eq, ite_eq_right (by simp [κ]), hsum, ht]
      have h_w_nonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith

theorem finite_place_approximation_trivial {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (quadratic_form_real_part_nonnegativity : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.monomial_kind_degree D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 quadratic_form_real_part_nonnegativity l
        (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩,
      ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [monomial_kind.monomial_kind_degree]⟩
  simp [h1 l]

theorem finite_place_approximation_kind2 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.monomial_kind_degree D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_integer_exponents_approximation w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : monomial_kind ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.bounded_error_term W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact homogeneous_form_eval_diophantine_approximation_main_2 l, ?_⟩
  exact mul_le_mul_of_nonneg_right (kind_two_cost_bound D hL rfl) ht.le

theorem finite_place_approximation_case_split {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop)
        [Decidable P]
    (opaque_X_property_from_group_data : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.monomial_kind_degree D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (finite_place_primorial_log_nonneg w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := opaque_X_property_from_group_data hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := finite_place_approximation_kind2 w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases quadratic_form_real_part_nonnegativity : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := finite_place_approximation_trivial w hx u W D quadratic_form_real_part_nonnegativity
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h quadratic_form_real_part_nonnegativity
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := finite_place_approximation_nontrivial w hx hu D hwu quadratic_form_real_part_nonnegativity hn
      refine ⟨κ, hL, hr, fun _ h => absurd h quadratic_form_real_part_nonnegativity, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith

theorem finite_place_log_abs_eq_order_times_norm [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, finite_place_norm_bounds.neg_log_finite_place_eq_order_times_log_norm w hz, abs_mul,
    abs_of_pos (Real.log_pos (finite_place_norm_bounds.finite_place_norm_gt_one_finite_place_norm_bounds_3 w)), Nat.cast_natAbs, Int.cast_abs]

theorem finite_place_log_sum_dichotomy_place_log_height_bounds_3 [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (finite_place_norm_bounds.finite_place_norm_gt_one_finite_place_norm_bounds_3 w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => finite_place_log_abs_eq_order_times_norm w (hx l), ← Finset.sum_mul]
    push_cast
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos (∑ l, (order w (x l)).natAbs) with h | h
  · left
    rw [h]
    simp
  · right
    have : (1 : ℝ) ≤ (∑ l, (order w (x l)).natAbs : ℕ) := by exact_mod_cast h
    nlinarith

theorem finite_place_log_sum_finite_support [NumberField F] {ι : Type} [Fintype ι] {x : ι → F}
    (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])

theorem product_formula_log_height_place_log_height_bounds_2 [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have bilinear_form_sub_left : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ bilinear_form_sub_left]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => product_formula_log_height_place_log_height_bounds_3 (hx l)

theorem height_one_le_one_height_place_bounds_2 (F : Type) [Field F] [NumberField F] : 1 ≤ height_offset F := by
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg moller_column_decomposition
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold height_offset
  nlinarith

theorem energy_bound_decomposition_place_log_height_bounds {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E)
    (left_kernel_of_one_minus_eps : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this left_kernel_of_one_minus_eps ⊢
    linarith
  · nlinarith

theorem height_bound_linear_combination {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (h_ce_upper : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith

theorem combined_cost_bound {d K W J h_combined w_param_2 analytic_function_algebraic_dependence algebraic_dependence_decomposition X Y : ℝ} (moller_character_formula : 0 ≤ d) (hK0 : 0 ≤ K) (h_w_nonneg : 0 ≤ W)
    (left_kernel_of_one_minus_eps : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ h_combined) (h_sum_bound_8 : h_combined + w_param_2 ≤ 2 * (d * (K * J)))
    (hA : analytic_function_algebraic_dependence ≤ (K + 1) * h_combined + 3 * (K + 1) * W * d)
    (hB : algebraic_dependence_decomposition ≤ X + (K + 1) * W * Y + 2 * w_param_2 + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * w_param_2) : analytic_function_algebraic_dependence + algebraic_dependence_decomposition ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  have mul_inequality := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * h_combined + (2 * K + 4) * w_param_2 ≤ (2 * K + 4) * (h_combined + w_param_2) := by nlinarith
  have hb : (2 * K + 4) * (h_combined + w_param_2) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left h_sum_bound_8 (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J :=
      mul_le_mul_of_nonneg_left (by nlinarith) moller_character_formula
  have iterated_deriv_eq := mul_nonneg (mul_nonneg moller_character_formula j_squared_eq_neg_one) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith

end place_log_height_bounds

open place_log_height_bounds in
theorem main_result_module : place_log_height_bounds := by
  intro h_intro_17 h_left_kernel_2 F ι _ _ _ _ K D W x J hK h_bound_6 hW hx left_kernel_of_one_minus_eps h_approx_bound_12
  classical
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := height_one_le_one_height_place_bounds_2 F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, factor_bound⟩ := energy_bound_decomposition_place_log_height_bounds hfE left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) hJ1
  have nonvanishing_log_representation : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by
      rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at h_approx_bound_12
    linarith
  have h_sum_bound_8 := product_formula_log_height_place_log_height_bounds_2 hx (F := F)
  set h_combined := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with h_weighted_log_sum
  set w_param_2 := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with h_top_val_finite
  have sum_nonneg_2 : 0 ≤ h_combined := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have finsum_nonneg_bound : 0 ≤ w_param_2 := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := finite_place_log_sum_finite_support hx (F := F)
  obtain ⟨t, w_height_bound, height_one_spectrum_of_maximal⟩ := h_left_kernel_2 F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, h_sum_bound_5, hS, hnS, h_finite_support⟩ :=
      h_intro_17 F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => finite_place_log_sum_dichotomy_place_log_height_bounds_3 w hx
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (height_one_spectrum_of_maximal w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have isderm_implies_homogeneity : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : monomial_kind ι, κ.bounded_error_term W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.monomial_kind_degree D W : ℝ) * -Real.log (w t) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => infinite_place_approximation_bound w hx height_of_finite_family_nonneg hW D (height_one_spectrum_of_maximal w).1 (height_one_spectrum_of_maximal w).2
  choose infinite_place_coefficient_data h_second_component_6 using hinf
  have hfin := fun w : FinitePlace F => finite_place_approximation_case_split w hx isderm_implies_homogeneity (hm1 w) D (w ∈ S')
      (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with h_s_def_2
  refine ⟨fun b => if b then t else (m : F), infinite_place_coefficient_data, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨isderm_implies_homogeneity, ?_⟩
      change ht (m : F) ≤ _
      have h_log_house : bounded_height_framework.height_bound_monomial_system.log_house m ≤ 3 * w_param_2 / finrank ℚ F + 2 * height_offset F := h_sum_bound_5
      exact height_bound_linear_combination (d := (finrank ℚ F : ℝ)) (B := 3 * w_param_2) (c := 2) (E := height_offset F)
          (by positivity)
        (by linarith) ((bounded_height_framework.V.number_field_p_adic_transfer.height_bound_by_max_number_field_p_adic_transfer m).trans h_log_house) (by linarith)
    · refine ⟨height_of_finite_family_nonneg, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) =
          h_combined / W := by
        rw [h_weighted_log_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : h_combined / W ≤ h_combined := div_le_self sum_nonneg_2 (by exact_mod_cast hW)
      have h4 : h_combined / W / finrank ℚ F ≤ h_combined / finrank ℚ F :=
          div_le_div_of_nonneg_right h2 (by positivity)
      have h_height_bound_7 : ht t ≤ h_combined / W / finrank ℚ F + 4 * height_offset F := by rw [← h1]; exact w_height_bound
      exact height_bound_linear_combination (d := (finrank ℚ F : ℝ)) (B := h_combined) (c := 4) (E := height_offset F)
          (by positivity)
        (by linarith) (h_height_bound_7.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := h_second_component_6 w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (height_one_spectrum_of_maximal w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun kernel_nonzero =>
          hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 kernel_nonzero))),
      hm1 w, hc, h1⟩
  · have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_coefficient_data w).monomial_kind_degree D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := h_second_component_6 w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have h_sum_degree_bound : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_coefficient_data w).monomial_kind_degree D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * h_combined + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [h_weighted_log_sum, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).monomial_kind_degree D W : ℝ) * -Real.log (w (m : F)) ≤
        (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) +
        (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) + 2 * ∑ l, |Real.log
            (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
      intro w _
      obtain ⟨-, -, -, -, -, hp⟩ := hκ₁ w
      refine hp.trans ?_
      have hT : 0 ≤ -Real.log (w (m : F)) :=
          neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (hm1 w))
      have h1 : ((card ι : ℝ) + 1) * W ≤ (K + 1) * W :=
          mul_le_mul_of_nonneg_right (by linarith) hW'.le
      have h2 : (if w ∈ S' then ((card ι : ℝ) + 1) * W * -Real.log (w (m : F)) else 0) ≤
          (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) := by
        by_cases hP : w ∈ S'
        · rw [ite_eq_left hP, ite_eq_left hP]
          exact mul_le_mul_of_nonneg_right h1 hT
        · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]
      linarith
    have e1 : ∑ w ∈ S, (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) =
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have e2 : ∑ w ∈ S, (if w ∈ S' then -Real.log (w (m : F)) else 0) = ∑ w ∈ S',
        -Real.log (w (m : F)) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
    have eval_rename_sum_inr_eq_aeval_map : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = w_param_2 :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have bounded_rational_projection_from_linear_map : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (finite_place_norm_bounds.sum_log_place_bound_finite_place_norm_bounds_3 S (primorial_ne_zero W)).trans
          (mul_le_mul_of_nonneg_left ?_ moller_character_formula)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have reduction_coordinate_height_dichotomy : Real.log 4 ≤ 3 := by linarith
                                                                          [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy hW'.le
        _ = 3 * W := by ring
    have sum_deg_log_bound : ∑ w ∈ S, ((κ₁ w).monomial_kind_degree D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * w_param_2 + W *
              (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, eval_rename_sum_inr_eq_aeval_map]
      have := mul_le_mul_of_nonneg_left bounded_rational_projection_from_linear_map hW'.le
      linarith
    have log_sum_bound : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * w_param_2 / W := h_finite_support
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * w_param_2 := by
      rw [le_div_iff₀ hW'] at log_sum_bound
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_coefficient_data w).monomial_kind_degree D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).monomial_kind_degree D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_coefficient_data w).monomial_kind_degree D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).monomial_kind_degree D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((infinite_place_coefficient_data w).monomial_kind_degree D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).monomial_kind_degree D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact combined_cost_bound moller_character_formula hK0 hW'.le hJ1 sum_nonneg_2 (by linarith) h_sum_degree_bound sum_deg_log_bound hWY
    exact key

end bounded_height_framework.witt_vector_valuation_filtration

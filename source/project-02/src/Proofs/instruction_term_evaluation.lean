import Proofs.schneider_transcendence_height
import Proofs.valuation_ring_hom_props
import Proofs.place_norm_bounds

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework.schneider_transcendence_height.instruction_term_height_bounds

open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties (valuation_val_mul ring_hom_preserves_pow_discriminant_height_main ring_hom_preserves_one_discriminant_height_main val_inverse ring_hom_invertible_nonzero finite_place_abs_norm_gt_one
  finite_place_small_value_bound_valuation_ring_hom_properties_7)

inductive step_case (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev construction_data_structure_matrix_quadratic_forms : Type := step_case k K p Y.M Δ.count Δ.size

def eval_equation_poly (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def normalized_equation_value (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := eval_equation_poly Δ j l / Y.x b ^ Δ.deg j

def derivation_quotient_rule_derivation_quotient_extension (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / wit_jacobian_determinant D u ^ m) ^ Δ.level / y ^ m

def build_frame : construction_data_structure_matrix_quadratic_forms Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def good_hypotheses : construction_data_structure_matrix_quadratic_forms Δ (p := p) → Prop
  | .unit u => wit_jacobian_determinant D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => wit_jacobian_determinant D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => wit_jacobian_determinant D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ eval_equation_poly Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def exceptional_set_instruction_term_height_bounds : construction_data_structure_matrix_quadratic_forms Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ D m f u (normalized_equation_value Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => eval_equation_poly Δ j l' / eval_equation_poly Δ j l)
  | .const _ => ∅

open Classical in
def numerator_set_valuation_ring_hom_properties_7 : construction_data_structure_matrix_quadratic_forms Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {normalized_equation_value Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def active_denominator_set (c : construction_data_structure_matrix_quadratic_forms Δ (p := p)) : Finset K := if good_hypotheses Δ D E c then exceptional_set_instruction_term_height_bounds Δ D m f c else ∅

open Classical in
def conditional_denominator_set (c : construction_data_structure_matrix_quadratic_forms Δ (p := p)) : Finset K := if good_hypotheses Δ D E c then numerator_set_valuation_ring_hom_properties_7 Δ c else {1}

theorem valid_extracted_tuple_properties {c : construction_data_structure_matrix_quadratic_forms Δ (p := p)} {u : Fin p → K} (hc : good_hypotheses Δ D E c) (hu : build_frame Δ c = some u) :
    wit_jacobian_determinant D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [build_frame, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [good_hypotheses] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem const_of_none_eval {c : construction_data_structure_matrix_quadratic_forms Δ (p := p)} (hc : build_frame Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [build_frame, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_of_pow_mem_valuation_subring {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_div_pow_mem_valuation_subring {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine mem_of_pow_mem_valuation_subring he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem coeff_div_jacobian_in_subring {O : ValuationSubring K} {c : construction_data_structure_matrix_quadratic_forms Δ (p := p)} {u : Fin p → K} (hc : good_hypotheses Δ D E c)
    (hu : build_frame Δ c = some u) (hA : ∀ a ∈ active_denominator_set Δ D E m f c, a ∈ O) (hB : ∀ b ∈ conditional_denominator_set Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / wit_jacobian_determinant D u ^ m ∈ O := by
  have hA' : ∀ a ∈ exceptional_set_instruction_term_height_bounds Δ D m f c, a ∈ O := by simpa only [active_denominator_set, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ numerator_set_valuation_ring_hom_properties_7 Δ c, O.valuation b < 1 := by simpa only [conditional_denominator_set, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' 1 i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])).le
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' (x ^ Δ.level) i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have he0 : normalized_equation_value Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : normalized_equation_value Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [numerator_set_valuation_ring_hom_properties_7])).le
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' (normalized_equation_value Δ j b l ^ Δ.weight j) i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [build_frame] at hu

theorem eval_is_some_under_valuation {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : construction_data_structure_matrix_quadratic_forms Δ (p := p)}
    (hc : good_hypotheses Δ D E c) (hB : ∀ b ∈ conditional_denominator_set Δ D E c, O.valuation b < 1) : (build_frame Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [conditional_denominator_set, hc, numerator_set_valuation_ring_hom_properties_7])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem existence_of_good_coefficient (h_subalgebra_le : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ wit_jacobian_determinant D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / wit_jacobian_determinant D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : construction_data_structure_matrix_quadratic_forms Δ (p := p), good_hypotheses Δ D E c ∧ (∀ a ∈ active_denominator_set Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ conditional_denominator_set Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : good_hypotheses Δ D E (.const a⁻¹ : construction_data_structure_matrix_quadratic_forms Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [active_denominator_set, hV, exceptional_set_instruction_term_height_bounds]
    · simpa [conditional_denominator_set, hV, numerator_set_valuation_ring_hom_properties_7] using hlt
  obtain ⟨u, y, hE, left_kernel_of_one_minus_eps, hy0, hq, p_j_eq_two_false⟩ := h_subalgebra_le O hk
  rcases p_j_eq_two_false with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, frame_derivative_formula, hmax⟩, rfl⟩⟩
  · have hV : good_hypotheses Δ D E (.unit u : construction_data_structure_matrix_quadratic_forms Δ (p := p)) := ⟨left_kernel_of_one_minus_eps, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [active_denominator_set, hV, ↓reduceIte, exceptional_set_instruction_term_height_bounds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [conditional_denominator_set, hV, numerator_set_valuation_ring_hom_properties_7]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.system_positive_at_index.ne')
    have hV : good_hypotheses Δ D E (.small u x : construction_data_structure_matrix_quadratic_forms Δ (p := p)) := ⟨left_kernel_of_one_minus_eps, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [active_denominator_set, hV, ↓reduceIte, exceptional_set_instruction_term_height_bounds, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [conditional_denominator_set, hV, numerator_set_valuation_ring_hom_properties_7] using hx
  · have hv' : O.valuation x = O.valuation (normalized_equation_value Δ j b l) := frame_derivative_formula
    have h_e_eq_zero : eval_equation_poly Δ j l ≠ 0 := by
      intro h_e_eq_zero
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from h_e_eq_zero, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : good_hypotheses Δ D E (.eqn u j b l : construction_data_structure_matrix_quadratic_forms Δ (p := p)) := ⟨left_kernel_of_one_minus_eps, hE, h_e_eq_zero⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [active_denominator_set, hV, ↓reduceIte, exceptional_set_instruction_term_height_bounds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [derivation_quotient_rule_derivation_quotient_extension, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [conditional_denominator_set, hV, ↓reduceIte, numerator_set_valuation_ring_hom_properties_7, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem log_sup_bound_by_B {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem place_val_bound_via_jacobian {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : derivation_quotient_rule_derivation_quotient_extension Δ D m f u y i ∈ z.A) (integral_valued_implies_bounded_denominator : w (z.val (derivation_quotient_rule_derivation_quotient_extension Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (left_kernel_of_one_minus_eps : wit_jacobian_determinant D u ∈ z.A) (j_squared_eq_neg_one : wit_jacobian_determinant D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (wit_jacobian_determinant D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = derivation_quotient_rule_derivation_quotient_extension Δ D m f u y i * y ^ m * wit_jacobian_determinant D u ^ (m * Δ.level) := by
    simp only [derivation_quotient_rule_derivation_quotient_extension, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← ring_hom_preserves_pow_discriminant_height_main z hfi, key, valuation_val_mul z (mul_mem hq (pow_mem hy m)) (pow_mem left_kernel_of_one_minus_eps _),
    valuation_val_mul z hq (pow_mem hy m), ring_hom_preserves_pow_discriminant_height_main z hy, ring_hom_preserves_pow_discriminant_height_main z left_kernel_of_one_minus_eps, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (wit_jacobian_determinant D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (derivation_quotient_rule_derivation_quotient_extension Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (wit_jacobian_determinant D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (wit_jacobian_determinant D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator h0
    _ = _ := by ring

open Classical in
theorem log_sup_main_estimate {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (w : FinitePlace F)
    (c : construction_data_structure_matrix_quadratic_forms Δ (p := p)) (u : Fin p → K) (hc : good_hypotheses Δ D E c) (hu : build_frame Δ c = some u)
    (hA : ∀ a ∈ active_denominator_set Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ conditional_denominator_set Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (rational_in_zmultiples_implies_zero : z.val (f 0) ≠ 0)
    (left_kernel_of_one_minus_eps : wit_jacobian_determinant D u ∈ z.A) (hJ' : (wit_jacobian_determinant D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (cone_satisfaction : Δ.degree_preservation_with_transcendental z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (wit_jacobian_determinant D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := finite_place_abs_norm_gt_one w
  have log_bound_4 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_pos_n : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have j_squared_eq_neg_one : wit_jacobian_determinant D u ≠ 0 := (valid_extracted_tuple_properties Δ D E hc hu).1
  have h_pos_weight : 0 < w (z.val (wit_jacobian_determinant D u)) := FinitePlace.pos_iff.2 (ring_hom_invertible_nonzero z left_kernel_of_one_minus_eps hJ' j_squared_eq_neg_one)
  have hL : Δ.level ≠ 0 := Δ.system_positive_at_index.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_level_bound : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (wit_jacobian_determinant D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (wit_jacobian_determinant D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_sup_bound_by_B w (fun i => z.val (f i)) hL rational_in_zmultiples_implies_zero (mul_pos (pow_pos h_pos_weight m) (pow_pos h_pos_n m)).le h
    rw [Real.log_mul (pow_pos h_pos_weight m).ne' (pow_pos h_pos_n m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ exceptional_set_instruction_term_height_bounds Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [active_denominator_set, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ numerator_set_valuation_ring_hom_properties_7 Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [conditional_denominator_set, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [build_frame] at hu
  | unit u' =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply j_squared_eq_neg_one
      unfold wit_jacobian_determinant
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, imaginary_part_inequality⟩ := hA' (u' i) (by simp [exceptional_set_instruction_term_height_bounds])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [exceptional_set_instruction_term_height_bounds])
      have kernel_nonzero : z.val (u' i) ≠ 0 := ring_hom_invertible_nonzero z ha hb (hu0 i)
      rw [val_inverse z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 kernel_nonzero)] at hb1
      exact le_antisymm imaginary_part_inequality hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := log_sup_bound_by_B w (fun i => z.val (f i)) hL rational_in_zmultiples_implies_zero (pow_pos h_pos_weight m).le fun i => by
      have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' 1 i) (by simp [exceptional_set_instruction_term_height_bounds])
      refine (place_val_bound_via_jacobian Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) left_kernel_of_one_minus_eps j_squared_eq_neg_one).trans ?_
      rw [ring_hom_preserves_one_discriminant_height_main, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])
    have valuation_ring_hom_prop_2 := finite_place_small_value_bound_valuation_ring_hom_properties_7 w hx1
    refine h_level_bound fun i => ?_
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' (x ^ Δ.level) i) (by simp [exceptional_set_instruction_term_height_bounds])
    refine (place_val_bound_via_jacobian Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      left_kernel_of_one_minus_eps j_squared_eq_neg_one).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) valuation_ring_hom_prop_2 _
    rw [ring_hom_preserves_pow_discriminant_height_main z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_pos_weight.le _) _)
  | eqn u' j b l =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, hx_bound⟩ := hc
    have he0 : normalized_equation_value Δ j b l ≠ 0 := div_ne_zero hx_bound (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨h_result_31, he1⟩ := hB' (normalized_equation_value Δ j b l) (by simp [numerator_set_valuation_ring_hom_properties_7])
    have hg := cone_satisfaction j b l hx_bound (fun i => hA' (Y.x i / Y.x b) (by simp [exceptional_set_instruction_term_height_bounds]))
      (fun l' => hA' (eval_equation_poly Δ j l' / eval_equation_poly Δ j l) (by simp [exceptional_set_instruction_term_height_bounds])) h_result_31 he1
    have hg' : w (z.val (normalized_equation_value Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine h_level_bound fun i => ?_
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ D m f u' (normalized_equation_value Δ j b l ^ Δ.weight j) i) (by simp [exceptional_set_instruction_term_height_bounds])
    have h := place_val_bound_via_jacobian Δ D m f z w u' (normalized_equation_value Δ j b l ^ Δ.weight j) i (pow_mem h_result_31 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) left_kernel_of_one_minus_eps j_squared_eq_neg_one
    rw [ring_hom_preserves_pow_discriminant_height_main z h_result_31, map_pow] at h
    calc _ ≤ w (z.val (wit_jacobian_determinant D u')) ^ (m * Δ.level) * (w (z.val (normalized_equation_value Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (wit_jacobian_determinant D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg h_pos_weight.le _)
      _ = _ := by ring

end bounded_height_framework.schneider_transcendence_height.instruction_term_height_bounds

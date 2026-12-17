import Proofs.valuation_wronskian_implications
import Proofs.valuation_ring_hom_props
import Proofs.place_norm_bounds
import Proofs.finite_place_weight_ratio

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

inductive step_case (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) (P : diophantine_approximation_height_bounds.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev construction_data_structure_matrix_quadratic_forms : Type := step_case K P.K P.n Y.M Δ.count Δ.size

def eval_equation_poly (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def derivation_quotient_rule_derivation_quotient_extension (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.determinant_ratio u) ^ m) ^ Δ.level / y ^ m

def build_frame : construction_data_structure_matrix_quadratic_forms Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def good_hypotheses : construction_data_structure_matrix_quadratic_forms Δ P → Prop
  | .unit u => P.determinant_ratio u ≠ 0
  | .small u x => P.determinant_ratio u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.determinant_ratio u ≠ 0 ∧ x ≠ 0 ∧ eval_equation_poly Δ j l ≠ 0
  | .integer _ => True

open Classical in
def exceptional_set_instruction_term_height_bounds : construction_data_structure_matrix_quadratic_forms Δ P → Finset K
  | .unit u => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l, eval_equation_poly Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => eval_equation_poly Δ j l' / eval_equation_poly Δ j l)
  | .integer _ => ∅

open Classical in
def numerator_set_valuation_ring_hom_properties_7 : construction_data_structure_matrix_quadratic_forms Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def active_denominator_set (c : construction_data_structure_matrix_quadratic_forms Δ P) : Finset K := if good_hypotheses Δ P c then exceptional_set_instruction_term_height_bounds Δ P ι m f c else ∅

open Classical in
def conditional_denominator_set (c : construction_data_structure_matrix_quadratic_forms Δ P) : Finset K := if good_hypotheses Δ P c then numerator_set_valuation_ring_hom_properties_7 Δ P c else {1}

theorem nonzero_denominator_value {c : construction_data_structure_matrix_quadratic_forms Δ P} {u : Fin P.n → P.K} (hc : good_hypotheses Δ P c)
    (hu : build_frame Δ P c = some u) : P.determinant_ratio u ≠ 0 := by
  cases c <;> simp only [build_frame, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [good_hypotheses] at hc <;> first | exact hc | exact hc.1

theorem none_implies_integer {c : construction_data_structure_matrix_quadratic_forms Δ P} (hc : build_frame Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [build_frame, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_of_pow_mem_valuation_subring {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_div_pow_mem_valuation_subring {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine mem_of_pow_mem_valuation_subring he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem coeff_div_jacobian_in_subring {O : ValuationSubring K} {c : construction_data_structure_matrix_quadratic_forms Δ P} {u : Fin P.n → P.K} (hc : good_hypotheses Δ P c)
    (hu : build_frame Δ P c = some u) (hA : ∀ a ∈ active_denominator_set Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ conditional_denominator_set Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.determinant_ratio u) ^ m ∈ O := by
  have hA' : ∀ a ∈ exceptional_set_instruction_term_height_bounds Δ P ι m f c, a ∈ O := by simpa only [active_denominator_set, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ numerator_set_valuation_ring_hom_properties_7 Δ P c, O.valuation b < 1 := by simpa only [conditional_denominator_set, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' 1 i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])).le
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' (x ^ Δ.level) i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])).le
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [exceptional_set_instruction_term_height_bounds])
    exact mem_of_div_pow_mem_valuation_subring Δ.system_positive_at_index (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [build_frame] at hu

theorem existence_of_good_coefficient [NumberField k] (h_b_le_c_n : ax_valuation_divisibility) {τ : Fin p → K} (last_component_3 : Δ.delta_solution_property m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : transcendental_extension_setup (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : construction_data_structure_matrix_quadratic_forms Δ P, good_hypotheses Δ P c ∧ (∀ a ∈ active_denominator_set Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ conditional_denominator_set Δ P c, O.valuation b < 1 := by
  classical
  rcases valuation_subring_dichotomy (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [active_denominator_set, good_hypotheses, exceptional_set_instruction_term_height_bounds]
    · simpa [conditional_denominator_set, good_hypotheses, numerator_set_valuation_ring_hom_properties_7] using hn
  obtain ⟨u, y, left_kernel_of_one_minus_eps, hy0, hq, p_j_eq_two_false⟩ := h_b_le_c_n k K Y Δ p m τ f P ι h τ₀ f₀ last_component_3 hbase O hk
  rcases p_j_eq_two_false with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, frame_derivative_formula, hmax⟩, rfl⟩⟩
  · have hV : good_hypotheses Δ P (.unit u) := left_kernel_of_one_minus_eps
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
    have hV : good_hypotheses Δ P (.small u x) := ⟨left_kernel_of_one_minus_eps, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [active_denominator_set, hV, ↓reduceIte, exceptional_set_instruction_term_height_bounds, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [conditional_denominator_set, hV, numerator_set_valuation_ring_hom_properties_7] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (eval_equation_poly Δ j l / Y.x b ^ Δ.deg j) := frame_derivative_formula
    have hE : eval_equation_poly Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have h_theta_transformations : O.valuation (eval_equation_poly Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact h_theta_transformations hv'.symm
    have hV : good_hypotheses Δ P (.eqn u x j b l) := ⟨left_kernel_of_one_minus_eps, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l = x / (eval_equation_poly Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self h_theta_transformations]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [active_denominator_set, hV, ↓reduceIte, exceptional_set_instruction_term_height_bounds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [conditional_denominator_set, hV, numerator_set_valuation_ring_hom_properties_7] using hx

end bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

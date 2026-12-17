module
public import Proofs.witte_vector_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]

section Construction

variable {A : Subring L} (ρ : A →+* sum_type_with_bool_pair)

def fraction_subring_linear_recurrence_and_polynomial_bounds : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, alg_elem_in_bot_over_alg_closed⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb alg_elem_in_bot_over_alg_closed
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, alg_elem_in_bot_over_alg_closed⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem alg_elem_in_bot_over_alg_closed b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem fraction_subring_mem_iff {f : L} : f ∈ fraction_subring_linear_recurrence_and_polynomial_bounds ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def fraction_subring_to_fraction_field (f : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : sum_type_with_bool_pair :=
  ρ ⟨f * (fraction_subring_mem_iff ρ |>.1 f.2).choose, (fraction_subring_mem_iff ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (fraction_subring_mem_iff ρ |>.1 f.2).choose

theorem fraction_map_formula (f : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    fraction_subring_to_fraction_field ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (fraction_subring_mem_iff ρ |>.1 f.2).choose_spec
  set b₀ := (fraction_subring_mem_iff ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [fraction_subring_to_fraction_field, div_eq_div_iff hb₀ hb, e']

def fraction_subring_ring_hom : fraction_subring_linear_recurrence_and_polynomial_bounds ρ →+* sum_type_with_bool_pair where
  toFun := fraction_subring_to_fraction_field ρ
  map_one' := by
    rw [fraction_map_formula ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (fraction_subring_mem_iff ρ).1 f.2
    obtain ⟨c, hc, alg_elem_in_bot_over_alg_closed⟩ := (fraction_subring_mem_iff ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb alg_elem_in_bot_over_alg_closed
    rw [fraction_map_formula ρ _ _ hbc hm, fraction_map_formula ρ f b hb hfb, fraction_map_formula ρ g c hc alg_elem_in_bot_over_alg_closed,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, alg_elem_in_bot_over_alg_closed⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [fraction_map_formula ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (fraction_subring_mem_iff ρ).1 f.2
    obtain ⟨c, hc, alg_elem_in_bot_over_alg_closed⟩ := (fraction_subring_mem_iff ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : fraction_subring_linear_recurrence_and_polynomial_bounds ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 alg_elem_in_bot_over_alg_closed)
    rw [fraction_map_formula ρ _ _ hbc hm, fraction_map_formula ρ f b hb hfb, fraction_map_formula ρ g c hc alg_elem_in_bot_over_alg_closed,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, alg_elem_in_bot_over_alg_closed⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem existence_of_valuation_ring_extension (V : ValuationSubring k) (r : V →+* index_degree) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* sum_type_with_bool_pair)
    (dvr_unique : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, dvr_unique a⟩ = algebraMap index_degree sum_type_with_bool_pair (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (h_good_structure_bound : ∀ g : sum_type_with_bool_pair, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair, R.base_valuation_subring = V ∧ (∀ a : V, R.reduce_base_element a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.reduce_element a = ρ a := by
  classical
  have mvpoly_nonvanishing_eventually : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := fraction_subring_linear_recurrence_and_polynomial_bounds ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (fraction_subring_linear_recurrence_and_polynomial_bounds ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (mvpoly_nonvanishing_eventually hb)]
          rw [e]
          exact mul_mem (dvr_unique _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := mvpoly_nonvanishing_eventually ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (dvr_unique _) b.2 }
  have replace_form_fixed : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have monic_mapped : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), dvr_unique _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using dvr_unique ⟨c, hc⟩⟩
  have h_algebra_map_eq_4 : ∀ (a : A) (h : (a : L) ∈ W), fraction_subring_ring_hom ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change fraction_subring_to_fraction_field ρ ⟨a, h⟩ = ρ a
    rw [fraction_map_formula ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair :=
    { W := W
      mod_q_linear_map_from_integer_function := fraction_subring_ring_hom ρ
      valuation_ring_hom_valuation_power_series_derivations := r.comp (ValuationSubring.inclusion _ _ monic_mapped.le)
      additive_map_mod_q_surjective := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := h_good_structure_bound g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (mvpoly_nonvanishing_eventually hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change fraction_subring_to_fraction_field ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [fraction_map_formula ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (mvpoly_nonvanishing_eventually hb))
      mod_q_map_zero_iff := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (fraction_subring_ring_hom ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (replace_form_fixed).1 f.2
          change fraction_subring_to_fraction_field ρ f ≠ 0 at h
          rw [fraction_map_formula ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have rational_in_zmultiples_implies_zero : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ rational_in_zmultiples_implies_zero)⟩)
      h_surjective_3 := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, monic_mapped.ge x.2⟩, rfl⟩
      comap_condition := by
        intro a
        change fraction_subring_ring_hom ρ ⟨_, _⟩ = algebraMap index_degree sum_type_with_bool_pair (r ⟨a, _⟩)
        rw [← hρ ⟨a, monic_mapped.le a.2⟩]
        exact h_algebra_map_eq_4 ⟨_, dvr_unique ⟨a, monic_mapped.le a.2⟩⟩ _ }
  refine ⟨R, monic_mapped, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.base_valuation_subring := monic_mapped.ge a.2
    exact extension_data_valuation_ring_integral_closure.valuation_coe_subtype (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, extension_data_valuation_ring_integral_closure.coeff_coe_subtype]
    exact h_algebra_map_eq_4 a h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

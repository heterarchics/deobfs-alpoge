module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places
open NumberField Module bounded_height_framework.V diophantine_approximation_height_bounds

section Values
variable {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F)

theorem val_agrees_with_phi_valuation_filtration_derivatives {x : L} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

theorem val_of_not_mem_eq_zero {x : L} (hx : x ∉ z.A) : z.val x = 0 := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem hx hy), ← map_mul]
  rfl

theorem val_subtraction {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.sub_mem hx hy), ← map_sub]
  rfl

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
  exact map_zero z.φ

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
  exact map_one z.φ

theorem add_preserves_val {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.add_mem hx hy), ← map_add]
  rfl

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      add_preserves_val z (hf i (Finset.mem_insert_self i s)) (z.A.sum_mem fun l hl => hf l (Finset.mem_insert_of_mem hl)),
      ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]

theorem val_preserves_nat_pow {x : L} (hx : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  | succ n ih => rw [pow_succ, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (z.A.pow_mem hx n) hx, ih, pow_succ]

theorem rel_inv_eq_inv_val {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · subst h0
    rw [inv_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, inv_zero]
  · have h1 : z.val x * z.val x⁻¹ = 1 := by
      rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ h0, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
      exact map_one z.φ
    exact (eq_inv_of_mul_eq_one_right h1)

theorem valuation_map_div {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) : z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hy', rel_inv_eq_inv_val z hy hy', div_eq_mul_inv]

theorem val_ne_zero_2 {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
  rw [mul_inv_cancel₀ h0, h, zero_mul, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h1
  exact one_ne_zero h1

end Values

section Subring
variable {F : Type} [Field F] [NumberField F]

def finitePlace_valuation_subring (w : FinitePlace F) : ValuationSubring F :=
  ValuationSubring.ofSubring
    { carrier := {x | w x ≤ 1}
      mul_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) => by
        show w (a * b) ≤ 1
        rw [map_mul]
        calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (by positivity) zero_le_one
          _ = 1 := one_mul 1
      one_mem' := by show w 1 ≤ 1; simp
      add_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) =>
        show w (a + b) ≤ 1 from (FinitePlace.add_le w a b).trans (max_le ha hb)
      zero_mem' := by show w 0 ≤ 1; simp
      neg_mem' := fun {a} (ha : w a ≤ 1) => show w (-a) ≤ 1 by rwa [map_neg_eq_map] }
    fun x => by
      by_cases h : w x ≤ 1
      · exact Or.inl h
      · refine Or.inr ?_
        show w x⁻¹ ≤ 1
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem mem_finitePlace_valuation_subring {w : FinitePlace F} {x : F} : x ∈ finitePlace_valuation_subring w ↔ w x ≤ 1 :=
  ValuationSubring.mem_ofSubring _ _ x

theorem valuation_subring_val_eq_one_valuation_ring_finite_places {w : FinitePlace F} {x : F} (h : (finitePlace_valuation_subring w).valuation x = 1) :
    w x = 1 := by
  have hx : w x ≤ 1 := mem_finitePlace_valuation_subring.1 ((ValuationSubring.valuation_le_one_iff _ x).1 h.le)
  have hx' : w x⁻¹ ≤ 1 := by
    refine mem_finitePlace_valuation_subring.1 ((ValuationSubring.valuation_le_one_iff _ _).1 ?_)
    rw [map_inv₀, h, inv_one]
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at h
  rw [map_inv₀] at hx'
  have hpos : 0 < w x := (AbsoluteValue.pos_iff _).2 h0
  exact le_antisymm hx (by rwa [inv_le_one₀ hpos] at hx')

end Subring

section Sums
variable {F : Type} [Field F] [NumberField F]

abbrev theory_with_continuous_lub (T : Finset (FinitePlace F)) : Type := InfinitePlace F ⊕ T

def theory_with_continuous_lub.place_type_to_absolute_value {T : Finset (FinitePlace F)} : theory_with_continuous_lub T → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr w => w.1.1

def theory_with_continuous_lub.action_2 {T : Finset (FinitePlace F)} : theory_with_continuous_lub T → ℝ
  | .inl v => v.mult / finrank ℚ F
  | .inr _ => 1 / finrank ℚ F

theorem theory_with_continuous_lub.pair_integral_nonneg {T : Finset (FinitePlace F)} (p : theory_with_continuous_lub T) : 0 ≤ p.action_2 := by
  cases p <;> simp only [theory_with_continuous_lub.action_2] <;> positivity

theorem place_sum_split (T : Finset (FinitePlace F)) (f : InfinitePlace F → ℝ) (g : FinitePlace F → ℝ)
    (hg : ∀ w, g w ≠ 0 → w ∈ T) :
    ∑ p : theory_with_continuous_lub T, p.action_2 * Sum.elim f (fun w => g w.1) p =
      (∑ v, v.mult * f v + ∑ᶠ w, g w) / finrank ℚ F := by
  rw [finsum_eq_sum_of_support_subset g (s := T) (fun w hw => Finset.mem_coe.2 (hg w hw)),
    Fintype.sum_sum_type, add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_coe_sort T]
  congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> simp only [theory_with_continuous_lub.action_2, Sum.elim_inl,
    Sum.elim_inr] <;> ring

theorem place_sum_absolute_value (T : Finset (FinitePlace F)) (f : AbsoluteValue F ℝ → ℝ)
    (hf : ∀ w : FinitePlace F, f w.1 ≠ 0 → w ∈ T) :
    ∑ p : theory_with_continuous_lub T, p.action_2 * f p.place_type_to_absolute_value =
      (∑ v : InfinitePlace F, v.mult * f v.1 + ∑ᶠ w : FinitePlace F, f w.1) / finrank ℚ F := by
  rw [← place_sum_split T (fun v => f v.1) (fun w => f w.1) hf]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases p <;> rfl

theorem log_product_formula_valuation_ring_finite_places (hpf : bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_element)
    (T : Finset (FinitePlace F)) {x : F} (hx : x ≠ 0) (hT : ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) :
    ∑ p : theory_with_continuous_lub T, p.action_2 * Real.log (p.place_type_to_absolute_value x) = 0 := by
  rw [place_sum_absolute_value T (fun w => Real.log (w x)) hT]
  exact (congrArg (· / (finrank ℚ F : ℝ)) (hpf F x hx).2).trans (zero_div _)

theorem height_as_weighted_log_sum (T : Finset (FinitePlace F)) (x : F)
    (hT : ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) :
    ht x = ∑ p : theory_with_continuous_lub T, p.action_2 * max 0 (Real.log (p.place_type_to_absolute_value x)) := by
  rw [place_sum_absolute_value T (fun w => max 0 (Real.log (w x)))
      fun w hw => hT w fun h => hw (by rw [show Real.log (w.1 x) = 0 from h, max_self]),
    ht, NumberField.logHeight₁_eq]
  rfl

theorem place_weight_sum_constant (T : Finset (FinitePlace F)) (c : ℝ) :
    ∑ p : theory_with_continuous_lub T, p.action_2 * Sum.elim (fun _ => c) (fun _ => 0) p = c := by
  rw [Fintype.sum_sum_type]
  simp only [theory_with_continuous_lub.action_2, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq,
    div_self hd.ne', one_mul]

end Sums

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places

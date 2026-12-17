module
public import Proofs.differential_transcendence_construction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuation_specialization_and_algebraic_independence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : bounded_height_framework.V.pointed_stalk_hom K K₀) {x y : K}

private lemma valuation_agrees_with_phi (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold bounded_height_framework.V.pointed_stalk_hom.val
  rw [dif_pos hx]

private lemma val_additive_on_A_height_and_valuation_bounds (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [valuation_agrees_with_phi z (add_mem hx hy), valuation_agrees_with_phi z hx, valuation_agrees_with_phi z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [valuation_agrees_with_phi z (mul_mem hx hy), valuation_agrees_with_phi z hx, valuation_agrees_with_phi z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_neg_on_A (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [valuation_agrees_with_phi z (neg_mem hx), valuation_agrees_with_phi z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma valuation_zero_maps_zero : z.val 0 = 0 := by
  rw [valuation_agrees_with_phi z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuation_preserves_one_algebraic_independence_derivations_2 : z.val 1 = 1 := by
  rw [valuation_agrees_with_phi z (one_mem z.A)]
  exact map_one z.φ

private lemma val_int (n : ℤ) : z.val (n : K) = n := by
  rw [valuation_agrees_with_phi z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma val_inverse_on_A (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (boolean_component_weight : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact boolean_component_weight (valuation_zero_maps_zero z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hx hi, mul_inv_cancel₀ hx0, valuation_preserves_one_algebraic_independence_derivations_2 z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def derivation_compatibility_pred (z : bounded_height_framework.V.pointed_stalk_hom K K₀) (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : bounded_height_framework.V.pointed_stalk_hom K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma derivation_compatibility_pred.add (hx : derivation_compatibility_pred z D D₀ x) (hy : derivation_compatibility_pred z D D₀ y) :
    derivation_compatibility_pred z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, val_additive_on_A_height_and_valuation_bounds z hx.2.1 hy.2.1, val_additive_on_A_height_and_valuation_bounds z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma derivation_compatibility_pred.mul (hx : derivation_compatibility_pred z D D₀ x) (hy : derivation_compatibility_pred z D D₀ y) :
    derivation_compatibility_pred z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, val_additive_on_A_height_and_valuation_bounds z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      valuation_preserves_multiplication_algebraic_independence_derivations_2 z hx.1 hy.2.1, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hy.1 hx.2.1, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma valuation_int_mem (n : ℤ) : derivation_compatibility_pred z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, valuation_zero_maps_zero z, val_int z, D₀.map_intCast]

private lemma derivation_compatibility_pred.mem_inv_x (hx : derivation_compatibility_pred z D D₀ x) (hi : x⁻¹ ∈ z.A) (boolean_component_weight : z.val x ≠ 0) :
    derivation_compatibility_pred z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, val_neg_on_A z hm, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (mul_mem hi hi) hx.2.1, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hi hi, val_inverse_on_A z hx.1 hi boolean_component_weight, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma valuation_aeval_valuation_specialization_and_algebraic_independence (W : ι → K) (hW : ∀ i, derivation_compatibility_pred z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    derivation_compatibility_pred z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact valuation_int_mem c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section section_start
variable (W : ι → K) (w : ι → K₀) (h : structure_equivalence_under_substitution W w)

include h in
private lemma aeval_nonzero_transfer {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma ratio_preservation_valuation_specialization_and_algebraic_independence {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (aeval_nonzero_transfer W w h hq) (aeval_nonzero_transfer W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def rational_subring : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (aeval_nonzero_transfer W w h hq) (aeval_nonzero_transfer W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def specialization_map_valuation_specialization_and_algebraic_independence (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma specialization_map_well_defined {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [specialization_map_valuation_specialization_and_algebraic_independence, dif_pos hx]
  exact ratio_preservation_valuation_specialization_and_algebraic_independence W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma aeval_mem_rational_subring (p : MvPolynomial ι ℤ) : aeval W p ∈ rational_subring W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def specialization_ring_hom_valuation_specialization_and_algebraic_independence : rational_subring W w h →+* K₀ where
  toFun x := specialization_map_valuation_specialization_and_algebraic_independence W w x
  map_one' := by
    have := specialization_map_well_defined W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := specialization_map_well_defined W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p / aeval W q) * specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', specialization_map_well_defined W w h hm,
      specialization_map_well_defined W w h hq, specialization_map_well_defined W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p / aeval W q) + specialization_map_valuation_specialization_and_algebraic_independence W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (aeval_nonzero_transfer W w h hq) (aeval_nonzero_transfer W w h hq'), ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      specialization_map_well_defined W w h hm, specialization_map_well_defined W w h hq, specialization_map_well_defined W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def valuation_pair : bounded_height_framework.V.pointed_stalk_hom K K₀ := ⟨rational_subring W w h, specialization_ring_hom_valuation_specialization_and_algebraic_independence W w h⟩

private lemma valuation_val_eq_specialization {x : K} (hx : x ∈ rational_subring W w h) :
    (valuation_pair W w h).val x = specialization_map_valuation_specialization_and_algebraic_independence W w x :=
  valuation_agrees_with_phi (valuation_pair W w h) (x := x) hx

private lemma valuation_of_aeval_valuation_specialization_and_algebraic_independence (p : MvPolynomial ι ℤ) :
    (valuation_pair W w h).val (aeval W p) = aeval w p := by
  rw [valuation_val_eq_specialization W w h (aeval_mem_rational_subring W w h p)]
  simpa using specialization_map_well_defined W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end section_start

theorem chart_hom_existence {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : structure_equivalence_under_substitution W w) :
    ∃ z : bounded_height_framework.V.pointed_stalk_hom K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨valuation_pair W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [valuation_val_eq_specialization W w h ⟨p, q, hq, rfl⟩]
    exact specialization_map_well_defined W w h hq
  · have h_surj_5 : ∀ i, W i ∈ (valuation_pair W w h).A ∧ (valuation_pair W w h).val (W i) = w i := by
      intro i
      have h1 := aeval_mem_rational_subring W w h (X i)
      have h2 := valuation_of_aeval_valuation_specialization_and_algebraic_independence W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, derivation_compatibility_pred (valuation_pair W w h) D D₀ (W i) := fun i =>
      ⟨(h_surj_5 i).1, (hD i).1, by rw [(hD i).2, (h_surj_5 i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (valuation_pair W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have boolean_component_weight : (valuation_pair W w h).val (aeval W q) ≠ 0 := by
      rw [valuation_of_aeval_valuation_specialization_and_algebraic_independence W w h q]
      exact hq
    have hc := (valuation_aeval_valuation_specialization_and_algebraic_independence W hW p).mul ((valuation_aeval_valuation_specialization_and_algebraic_independence W hW q).mem_inv_x hi boolean_component_weight)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end valuation_height_bounds_4.derivation_height_main.valuation_specialization_and_algebraic_independence


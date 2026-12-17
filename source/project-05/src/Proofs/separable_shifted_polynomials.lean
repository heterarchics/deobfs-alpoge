module
public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private theorem separable_translation_invariant {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem is_coprime_shifted_polys {h : ℂ[X]} {R : ℝ}
    (hR : ∀ w : ℂ, h.eval w = 0 → ‖w‖ < R) {a b : ℂ} (hab : 2 * R ≤ ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hR _ h1, hR _ h2]

private theorem root_norm_bound_integer_poly {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {w : ℂ} (hw : (f.map (Int.castRingHom ℂ)).eval w = 0) :
    ‖w‖ < H + 1 := by
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with h_witt_eq
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlt : (‖w‖₊ : ℝ) < (cauchyBound h : ℝ) := by
    exact_mod_cast IsRoot.norm_lt_cauchyBound height_bound_with_discriminant_height_and_lattice_definitions hw
  have hcoeff : ∀ i, ‖h.coeff i‖ ≤ H := by
    intro i
    rw [h_witt_eq, coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast hH i
  have hlc : 1 ≤ ‖h.leadingCoeff‖ := by
    rw [h_witt_eq, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have hsup : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) ≤ H := by
    have : sup (range h.natDegree) (‖h.coeff ·‖₊) ≤ (H : NNReal) :=
      Finset.sup_le fun i _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_natCast]
        exact hcoeff i
    exact_mod_cast this
  have hcb : (cauchyBound h : ℝ) ≤ H + 1 := by
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have hpos : (0 : ℝ) < ‖h.leadingCoeff‖ := by linarith
    have : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) / ‖h.leadingCoeff‖ ≤ H := by
      rw [div_le_iff₀ hpos]
      nlinarith [NNReal.coe_nonneg (sup (range h.natDegree) (‖h.coeff ·‖₊))]
    linarith
  rw [← coe_nnnorm]
  linarith

theorem separability_preserved_by_shifted_composition : separability_preserved_by_auxiliary_construction := by
  intro f H J hf hH
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with h_witt_eq
  have h_rewrite_3 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := h_rewrite_3 ▸ hf.map
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hsep.ne_zero (by simp [h])
  set l := H_shift H with l_eq_to_list
  have hl : 2 * ((H : ℝ) + 1) < l := by
    rw [l_eq_to_list, H_shift]; push_cast; linarith
  have g_plus_two_le_error : (shifted_composition_product f J l).map (Int.castRingHom ℂ) =
      ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [shifted_composition_product, h, Polynomial.map_prod, Polynomial.map_comp]
  rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), g_plus_two_le_error]
  apply separable_prod'
  · intro x _ y _ hxy
    apply is_coprime_shifted_polys (R := (H : ℝ) + 1)
      (fun w hw => root_norm_bound_integer_poly rational_in_zmultiples_implies_zero hH hw)
    have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
      have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
      exact_mod_cast this
    have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    have h_last_bound : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith
  · intro x _
    exact separable_translation_invariant hsep _

end valuation_height_bounds_4.residue_field_derivations

import Proofs.ball_containment_height_bounds

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding

def zero_locus_closed_set (_ : Fin 1) : MvPolynomial (Fin 2) ℤ := X 0 * X 1 * (X 1 + -X 0)

theorem exists_nonzero_scalar_for_polynomial_condition (S : transcendence_data_transcendence_height_bounds_2 1) (pos : 0 < S.n) :
    ∃ q ≠ 0, ∀ i, S.bounded_degree_polynomial_family zero_locus_closed_set 1 0 (aeval S.x (X i : MvPolynomial (Fin 2) ℤ) ^ 1 * q) := by
  have hT : ∀ i, S.T i = 1 := fun i => by
    by_contra h
    have := S.dual i i
    rw [show S.T i = 0 from (by decide : ∀ b : Fin 2, b ≠ 1 → b = 0) _ h, S.one] at this
    simp at this
  have : Subsingleton (Fin S.n) := ⟨fun i j => S.basis.1.injective (by simp [hT])⟩
  let o : Fin S.n := ⟨0, pos⟩
  have hD : S.D o (S.x 1) = 1 := by simpa [hT] using S.dual o o
  have x₀ : S.x 1 ≠ 0 := fun h => by simp [h] at hD
  have x₁ : S.x 1 - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hD
  have atom_2 : ∀ a, S.max_det_abs (fun _ => a) = S.D o a / a := fun a => Matrix.det_eq_elem_of_subsingleton _ o
  have v₀ : S.max_det_abs (fun _ => 1 - (S.x 1)⁻¹) = (S.x 1 * (S.x 1 - 1))⁻¹ := by
    simp only [atom_2, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_inv, hD, smul_eq_mul]
    field_simp
    ring
  have v₁ : S.max_det_abs (fun _ => S.x 1 - 1) = (S.x 1 - 1)⁻¹ := by simp [atom_2, hD]
  refine ⟨(S.x 1 * (S.x 1 - 1))⁻¹, inv_ne_zero (mul_ne_zero x₀ x₁), fun i O b _ hb hx => ?_⟩
  have units : (∃ j, O.valuation (aeval (fun i => S.x i / S.x b) (zero_locus_closed_set j)) = 1) →
      O.valuation (S.x 1) = 1 ∧ O.valuation (S.x 1 - 1) = 1 := by
    rintro ⟨j, h⟩
    have le := fun i => (O.valuation_le_one_iff _).2 (hx i)
    simp only [zero_locus_closed_set, map_mul, map_add, map_neg, aeval_X] at h
    have split : ∀ {a b : O.ValueGroup}, a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 ∧ b = 1 := fun ha hb h =>
      ⟨ha.antisymm (h.ge.trans (mul_le_of_le_one_right' hb)), hb.antisymm (h.ge.trans (mul_le_of_le_one_left' ha))⟩
    obtain ⟨h, h₃⟩ := split (mul_le_one' (le 0) (le 1))
      ((O.valuation_le_one_iff _).2 (add_mem (hx 1) (neg_mem (hx 0)))) h
    obtain ⟨h₁, h₂⟩ := split (le 0) (le 1) h
    rw [S.one, map_div₀, map_one, one_div, inv_eq_one] at h₁
    rw [← sub_eq_add_neg, ← sub_div, S.one] at h₃
    simpa [h₁] using And.intro h₂ h₃
  fin_cases i
  · refine ⟨fun _ => 1 - (S.x 1)⁻¹, v₀ ▸ inv_ne_zero (mul_ne_zero x₀ x₁), ?_, fun h _ => ?_⟩
    · simp [v₀, S.one, x₀, x₁]
    · rw [show 1 - (S.x 1)⁻¹ = (S.x 1 - 1) / S.x 1 by field_simp, map_div₀, (units h).1, (units h).2, div_one]
  · refine ⟨fun _ => S.x 1 - 1, v₁ ▸ inv_ne_zero x₁, ?_, fun h _ => (units h).2⟩
    convert one_mem O using 1
    simp only [v₁, aeval_X, Fin.mk_one]
    field_simp

theorem log_height_bound_number_field_transcendence_height_bounds_2 {G : ℕ → ℕ} (h : parametric_height_inequality G) {g : ℕ} (hg : 4 ≤ g) (F : Type) [Field F] [NumberField F] (a : F)
    (h₀ : a ≠ 0) (h₁ : a ≠ 1) : logHeight ![1, a] ≤ fiber_card zero_locus_closed_set (fun _ => 3) ![1, a] + Real.log |(discr F : ℝ)| +
      1 / (g + 1) * logHeight ![1, a] + G (g + finrank ℚ F) := by
  have hom : ∀ i, (X i : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := isHomogeneous_X _
  simpa using h g 1 1 2 zero_locus_closed_set (fun _ => 3) X 1 0
    ⟨hg, fun _ => ⟨((hom 0).mul (hom 1)).mul ((hom 1).add (hom 0).neg), poly_degree_monotone_algebraic_independence_bounding hg (height_mul_algebraic_independence_bounding
      (height_mul_algebraic_independence_bounding (poly_variable_degree_bound 0) (poly_variable_degree_bound 1)) ((bounded_poly_closure_properties_holds _ Unit 1 1 _ _).2.2.2.2.2.1 (poly_variable_degree_bound 1)
        ((bounded_poly_closure_properties_holds _ Unit 1 1 _ 0).2.2.2.2.1 (poly_variable_degree_bound 0))))⟩, fun i => poly_degree_monotone_algebraic_independence_bounding (by omega) (poly_variable_degree_bound i)⟩
    zero_le_one le_rfl F ![1, a] rfl ⟨0, by simpa [zero_locus_closed_set, h₀, ← sub_eq_add_neg, sub_eq_zero] using h₁⟩
    fun S pos _ _ => (exists_nonzero_scalar_for_polynomial_condition S pos).elim fun q hq =>
      ⟨1, 1, 0, q, one_pos, by omega, by simp, by simp, hq⟩

end bounded_height_framework.transcendence_height_bounds

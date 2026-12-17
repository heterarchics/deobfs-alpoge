import Proofs.height_factorization_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open NumberField

private lemma house_bounded_by_places {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma norm_product_infinite_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma norm_bounds_via_root_discriminant {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ number_field_height_bound_filtration_height_bounds F * c)
    (hx : bounded_by_height x c) :
    (number_field_height_bound_filtration_height_bounds F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * number_field_height_bound_filtration_height_bounds F * c) ^ Module.finrank ℚ F := by
  rw [norm_product_infinite_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem house_and_log_bound_from_predicate_filtration_height_bounds_3 : house_and_log_bound_from_predicate_filtration_height_bounds_2 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_coeff_bound_2 : house (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := house_bounded_by_places _ hB hconj
  obtain ⟨hlo, hhi⟩ := norm_bounds_via_root_discriminant x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have ring_equiv_mul_div_identity : bounded_height_framework.negation_vector (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [bounded_height_framework.negation_vector, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_coeff_bound_2, ?_, ?_⟩
  · refine h_coeff_bound_2.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [bounded_height_framework.algebraic_number_theory_minkowski.local_height_weight, ring_equiv_mul_div_identity, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [bounded_height_framework.algebraic_number_theory_minkowski.local_height_weight, ring_equiv_mul_div_identity, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds

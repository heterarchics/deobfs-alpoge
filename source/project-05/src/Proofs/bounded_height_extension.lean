module
public import Proofs.height_algebra_map_bound
public import Proofs.degree_bound_extension_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_degree_annihilator_transfer

theorem exists_nonzero_poly_vanishing_at_theta {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {seq_E6_toM : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : poly_of_mv_poly_bounded_bounded_model_framework seq_E6_toM R)
    (h_intro_var_40 : ∃ k, aeval t (R.coeff k) ≠ 0) (r_expression : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ seq_E6_toM ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := h_intro_var_40
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact r_expression

end bounded_degree_annihilator_transfer

theorem simultaneous_bounded_height_extension {G : ℕ → ℕ} (h_poly_identity : parametrized_height_bounds.log_height_bounds_2 G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r seq_E6_toM : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, poly_of_mv_poly_bounded_bounded_model_framework seq_E6_toM (R l))
    (h_intro_var_40 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (r_expression : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * seq_E6_toM ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G seq_E6_toM * (1 + ∑ q, diophantine_approximation_height_bounds.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, total_coeff_degree⟩ := degree_bound_extension_of_number_field F₁ e (fun _ => seq_E6_toM) fun l =>
    bounded_degree_annihilator_transfer.exists_nonzero_poly_vanishing_at_theta F₁ t (e l) (R l) (hRb l) (h_intro_var_40 l) (r_expression l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have h_approx_bound_12 : ∀ l, diophantine_approximation_height_bounds.ht (y l) ≤ G seq_E6_toM * (1 + ∑ q, diophantine_approximation_height_bounds.ht (t q)) := by
    intro l
    have h := h_poly_identity seq_E6_toM F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, schur_vanishing_and_height_bounds.height_invariant_under_extension] using h
    · obtain ⟨k, hk⟩ := h_intro_var_40 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact r_expression l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using total_coeff_degree
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, diophantine_approximation_height_bounds.ht (y l) := schur_vanishing_and_height_bounds.log_height_sum_bound_schur_vanishing_and_height_bounds y
      _ ≤ finrank ℚ F' * ((r + 1) * (G seq_E6_toM * (1 + ∑ q, diophantine_approximation_height_bounds.ht (t q)))) := by
        gcongr
        calc ∑ l, diophantine_approximation_height_bounds.ht (y l) ≤ ∑ _l : Fin (r + 1), (G seq_E6_toM * (1 + ∑ q, diophantine_approximation_height_bounds.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => h_approx_bound_12 l
          _ = _ := by simp

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer

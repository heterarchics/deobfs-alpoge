import Proofs.hensel_dvr_implications

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_ring_hom_transfer
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

private def hahn_series_map_alg_hom {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem hahn_series_map_apply {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    hahn_series_map_alg_hom φ y = y.map φ := rfl

private theorem hahn_series_map_algebra_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [hahn_algebra_map_single_zero, hahn_algebra_map_single_zero]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem hahn_series_map_id {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem hahn_series_map_mat_mul_vec {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← hahn_series_map_apply]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hahn_series_map_apply, hahn_series_map_algebra_map]

theorem hahn_series_property_preserved_under_map (pair_step_hensel : hensel_laurent_derivatives) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : quotient_etale_pderiv_vanishing R}
    {X : Fin 3 → R⸨X⸩} (h : normalized_hensel_setup δ G X) (φ : R →+* R') :
    normalized_hensel_setup δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, aeval_homogeneous_scaling_span_integrality_transcendence, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply aeval_homogeneous_scaling_span_integrality_transcendence L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((pair_step_hensel δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem map_commutes_with_aeval_and_matrix_vector_mult {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : quotient_etale_pderiv_vanishing R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem scalar_matrix_vector_product_in_subalgebra {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem homogeneous_polynomial_zero_decomposition (pair_step_hensel : hensel_laurent_derivatives) (position : local_normalization) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : quotient_etale_pderiv_vanishing F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (aeval_homogeneous_scaling_span_integrality_transcendence : nonzero_solution_implies_nonvanishing_jacobian G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : quotient_etale_pderiv_vanishing F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), normalized_hensel_setup δ G₀ X₀ ∧ hensel_lift_data G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), special_subalgebra (fun i => (X i).map φ) = special_subalgebra (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ special_subalgebra (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ special_subalgebra (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have h_log_factorial_bound : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, h_eval_eq_zero, hpos⟩ := position δ F G x hG aeval_homogeneous_scaling_span_integrality_transcendence hx hunit h_log_factorial_bound
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((pair_step_hensel δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [h_eval_eq_zero] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← h_eval_eq_zero]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [smul_eq_algebraMap_mul]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (hahn_series_map_mat_mul_vec φ M.1 X₀)
    rw [hX]
    have h_series_prop := hahn_series_property_preserved_under_map pair_step_hensel hpos φ
    obtain ⟨rho_in_e, h_b_le_e⟩ := h_series_prop.2.2.2.2.2
    rw [map_commutes_with_aeval_and_matrix_vector_mult] at h_b_le_e h_series_prop
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have group_convolution_form : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((pair_step_hensel δ E _ h_series_prop.1).2 _ _ rho_in_e h_b_le_e).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) group_convolution_form).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [hahn_series_map_mat_mul_vec φ M.1 X₀ i]
    exact scalar_matrix_vector_product_in_subalgebra (special_subalgebra fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem existence_of_discriminant_like_element (pair_step_hensel : hensel_laurent_derivatives) (implies_valuation_transcendence : height_bound_transcendence) (integral_closure_clearing : integral_closure_and_clearing_denominators)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : quotient_etale_pderiv_vanishing O} {X₀ : Fin 3 → O⸨X⸩}
    (h : normalized_hensel_setup δ G₀ X₀) :
    ∃ D : step_function_structure_matrix_step_filtration_foundations O (genus_2 δ), D.good_hypotheses ∧ D.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = special_subalgebra fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, mv_poly_bounded⟩ := implies_valuation_transcendence δ O G₀ X₀ h
  refine ⟨D, hD, ?_, mv_poly_bounded⟩
  intro L _ _ ρ
  rw [mv_poly_bounded L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (integral_closure_clearing δ L _ _ (hahn_series_property_preserved_under_map pair_step_hensel h ρ)).1 ‹_›

theorem degree_at_least_three_implies_property (cells : pair_with_step_bound) (pair_step_hensel : hensel_laurent_derivatives) (implies_valuation_transcendence : height_bound_transcendence)
    (integral_closure_clearing : integral_closure_and_clearing_denominators) (smooth_discriminant : hahn_series_splitting) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : quotient_etale_pderiv_vanishing F} {X₀ : Fin 3 → F⸨X⸩} (h : normalized_hensel_setup δ G₀ X₀) : smooth_subalgebra_with_pole_count (genus_2 δ) (special_subalgebra X₀) := by
  obtain ⟨D, hD, hdisc, mv_poly_bounded⟩ := existence_of_discriminant_like_element pair_step_hensel implies_valuation_transcendence integral_closure_clearing h
  have fiber_product_construction : D.map (RingHom.id F) = D := by
    cases D
    simp only [step_function_structure_matrix_step_filtration_foundations.map, hahn_series_map_id]
  have norm_quotient_ge_one : D.ring = special_subalgebra X₀ := by
    have := mv_poly_bounded F (RingHom.id F)
    simpa only [fiber_product_construction, hahn_series_map_id] using this
  have hg : 0 < genus_2 δ := by
    unfold genus_2
    exact Nat.choose_pos (by omega)
  have h_j_bound_5 : IsUnit (small (genus_2 δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have aeval_homogeneous_scaling_span_integrality_transcendence := smooth_discriminant F (genus_2 δ) D hg h_j_bound_5 hD hdisc
  rw [norm_quotient_ge_one] at aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨add_order_eq_n, sieve_nonzero_cond, -⟩ := (cells.height_with_iff.h_order_valuation F (genus_2 δ) (special_subalgebra X₀)).2 D hD norm_quotient_ge_one
  exact ⟨aeval_homogeneous_scaling_span_integrality_transcendence, add_order_eq_n, sieve_nonzero_cond⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_ring_hom_transfer

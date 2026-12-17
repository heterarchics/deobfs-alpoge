module
public import Proofs.cone_determinant_polynomials
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem coeff_bound_mul_coefficient_bound_shift (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence (hP : bounded_height_number_field_conditions g P) (n : ℕ) : bounded_height_number_field_conditions (n * g) (P ^ n) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem degree_pderiv [DecidableEq σ] (hP : bounded_height_number_field_conditions g P) (i : σ) : bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_height_degree_bounds_2 {τ : Type} (hP : bounded_height_number_field_conditions g P) (f : σ → τ) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem degree_neg_height_degree_bounds_2 (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

theorem one_has_property : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem coeff_bound_zero_coefficient_bound_shift : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

theorem order_bound_sum {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem gheight_finset_prod {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem height_matrix_det_bound {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (card τ * (g + card τ)) M.det :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : good_basis_data G) {𝒞 : Cone} {g s : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} (hS : 𝓗.conditions s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (domain_conditions : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem nat_exp_growth_bound (hS : 𝓗.conditions s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.main_conjunction_of_bounds
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem valuation_of_cone_polynomials_valuations_2 (j : Fin g) (q : τ × 𝓗.E) : bounded_height_number_field_conditions (G^[2] s) (matrix_entry_poly 𝓗 a₀ E₀ j q) := by
  have log_height_bound_2 : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      bounded_height_number_field_conditions (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 (hS.triple_from_pair.2.2.1 _ _ _ _) _) (coeff_bound_variable_coefficient_bound_shift _)
  refine poly_degree_monotone_algebraic_independence_bounding (order_bound_sum _ _ log_height_bound_2) ?_
  rw [Finset.card_univ]
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) (by simpa using hG.B_lt_C s) ((nat_exp_growth_bound hS).1.trans (hG.iterate_G_ge_b 1 s))


theorem valuation_of_cone_polynomials_valuations_3 (hk : k ≤ g) : bounded_height_number_field_conditions (G^[4] s) (base_determinant_poly 𝓗 a₀ E₀ col σ) := by
  have homomorphism_lift_via_surjection : k ≤ G^[2] s := hk.trans ((nat_exp_growth_bound hS).2.2.2.2.1.trans (hG.iterate_G_ge_b 2 s))
  refine poly_degree_monotone_algebraic_independence_bounding (height_matrix_det_bound _ fun i j => valuation_of_cone_polynomials_valuations_2 hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.valuation_mul_mono (i := 3) (hG.up homomorphism_lift_via_surjection (by norm_num)) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl homomorphism_lift_via_surjection)

theorem height_adjugate_matrix (hk : k ≤ g) (i j : Fin k) :
    bounded_height_number_field_conditions (G^[4] s) ((submatrix_from_sigma (matrix_entry_poly 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have homomorphism_lift_via_surjection : k ≤ G^[2] s := hk.trans ((nat_exp_growth_bound hS).2.2.2.2.1.trans (hG.iterate_G_ge_b 2 s))
  rw [adjugate_apply]
  refine poly_degree_monotone_algebraic_independence_bounding (height_matrix_det_bound (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_has_property
      · exact coeff_bound_zero_coefficient_bound_shift
    · exact valuation_of_cone_polynomials_valuations_2 hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.valuation_mul_mono (i := 3) (hG.up homomorphism_lift_via_surjection (by norm_num)) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl homomorphism_lift_via_surjection)

theorem valuation_of_cone_polynomials_valuations_4 (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    bounded_height_number_field_conditions (G^[6] s) (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) := by
  have homomorphism_lift_via_surjection : k ≤ G^[4] s := hk.trans ((nat_exp_growth_bound hS).2.2.2.2.1.trans (hG.iterate_G_ge_b 4 s))
  unfold cofactor_expansion_entry
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact poly_degree_monotone_algebraic_independence_bounding (valuation_of_cone_polynomials_valuations_3 hG hS a₀ E₀ col σ hk) (hG.lift_iterate_monotone (by norm_num) le_rfl)
    · exact coeff_bound_zero_coefficient_bound_shift
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine degree_neg_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (order_bound_sum _ _ fun c _ => coeff_bound_mul_coefficient_bound_shift
      (valuation_of_cone_polynomials_valuations_2 hG hS a₀ E₀ _ _) (height_adjugate_matrix hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 5) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up le_rfl (by norm_num)) le_rfl) (hG.up homomorphism_lift_via_surjection (by norm_num))

theorem valuation_of_cone_polynomials_valuations_5 (hk : k ≤ g) (I : Fin k → 𝓗.E) : bounded_height_number_field_conditions (G^[8] s) (minor_determinant_matrix 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (nat_exp_growth_bound hS).2.2.2.2.1.trans (hG.iterate_G_ge_b 6 s)
  refine poly_degree_monotone_algebraic_independence_bounding (height_matrix_det_bound (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact valuation_of_cone_polynomials_valuations_4 hG hS a₀ E₀ col σ hk i _
    · exact poly_degree_monotone_algebraic_independence_bounding (height_rename_height_degree_bounds_2 (hS.triple_from_pair.2.1 _) _) (hG.iterate_G_ge_b 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.valuation_mul_mono (i := 7) (hG.up hgs (by norm_num)) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl hgs)

theorem valuation_of_cone_polynomials_valuations_6 (hk : k ≤ g) (j : diophantine_approximation_bounds 𝓗 k) : bounded_height_number_field_conditions (G^[9] s) (numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ j) := by
  have h_iterate_lower_bound_2 : s ≤ G^[8] s := hG.iterate_G_ge_b 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact poly_degree_monotone_algebraic_independence_bounding (valuation_of_cone_polynomials_valuations_4 hG hS a₀ E₀ col σ hk i j) (hG.lift_iterate_monotone (by norm_num) le_rfl)
  · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 (hS.triple_from_pair.2.1 _) _) (valuation_of_cone_polynomials_valuations_5 hG hS a₀ E₀ col σ hk I))
      (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_iterate_lower_bound_2 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (nat_exp_growth_bound hS).2.2.2.2.1
    refine poly_degree_monotone_algebraic_independence_bounding (height_rename_height_degree_bounds_2 (coeff_bound_mul_coefficient_bound_shift (hS.triple_from_pair.2.1 _) (pow_ball_containment_algebraic_dependence (hS.triple_from_pair.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.valuation_mul_mono (i := 0) hr le_rfl
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) (hG.iterate_G_ge_b 1 s) h1) (by norm_num)
  · exact one_has_property

theorem valuation_of_cone_polynomials_valuations_7 (hk : k ≤ g) (hPc : ∀ c, bounded_height_number_field_conditions (G s) (domain_conditions c)) (j : diophantine_approximation_bounds 𝓗 k) :
    bounded_height_number_field_conditions (G^[9] s) (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (nat_exp_growth_bound hS).2.2.2.2.1
  have homomorphism_lift_via_surjection : k ≤ s := hk.trans (nat_exp_growth_bound hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact poly_degree_monotone_algebraic_independence_bounding (valuation_of_cone_polynomials_valuations_3 hG hS a₀ E₀ col σ hk) (hG.lift_iterate_monotone (by norm_num) le_rfl)
  · refine poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (pow_ball_containment_algebraic_dependence (valuation_of_cone_polynomials_valuations_3 hG hS a₀ E₀ col σ hk) _)
      (pow_ball_containment_algebraic_dependence (height_rename_height_degree_bounds_2 (hS.triple_from_pair.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.valuation_mul_mono (hr.trans (hG.iterate_G_ge_b 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.valuation_mul_mono (i := 0) homomorphism_lift_via_surjection le_rfl) (by norm_num)
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 h2) (by norm_num)
  · exact one_has_property
  · refine poly_degree_monotone_algebraic_independence_bounding (height_rename_height_degree_bounds_2 (degree_pderiv (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.g_lower_bound_linear s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.valuation_mul_mono (i := 1) h2 le_rfl) (by norm_num)
  · refine poly_degree_monotone_algebraic_independence_bounding (height_rename_height_degree_bounds_2 (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (hS.triple_from_pair.2.2.2 _) (hS.triple_from_pair.1 _))
      (hS.triple_from_pair.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) le_rfl le_rfl
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) h1 (hG.iterate_G_ge_b 1 s)) (by norm_num)

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

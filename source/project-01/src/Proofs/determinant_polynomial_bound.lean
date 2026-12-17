module
public import Proofs.valuation_cone_polynomials
public import Proofs.generalized_cramer_identity
public import Proofs.rational_function_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def determinant_matrix_poly (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => linear_entry_poly 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem aeval_determinant_eq {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (eval_base x v) (determinant_matrix_poly 𝓗 a₀ col I) =
      submatrix_det (fun e (q : τ × 𝓗.E) => 𝓗.swap_properties x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (eval_base x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => linear_entry_poly 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [determinant_matrix_poly, h, submatrix_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, cone_relation_eval_eq]

theorem aeval_extended_determinant_identity {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (eval_base x v) (minor_determinant_matrix 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (cofactor_expansion_entry (fun j q => aeval (eval_base x v) (matrix_entry_poly 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.embed_option_sigma x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (eval_base x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ)
      (fun i => derivative_poly 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [minor_determinant_matrix, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, matrix_entry_eval_commutes]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, derivative_poly,
      cone_polynomial_data.embed_option_sigma, RingHom.coe_coe, aeval_rename]
    rfl

theorem derivation_preserves_ideal_vanishing {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : cone_polynomial_data.busemann_retraction_structure 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := bounded_height_framework_2.V.height_bound_system.pair_nonvanishing_indexed_family.derivation_commutes_with_aeval D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem base_cardinality_bound {G : ℕ → ℕ} (hG : good_basis_data G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) (hs.trans (hG.iterate_G_ge_b 1 s)) (hG.valuation_mul_mono (i := 0) hτ hs)

theorem subset_cardinality_iterated_bound {G : ℕ → ℕ} (hG : good_basis_data G) {s : ℕ} (hS : 𝓗.conditions s) (hk : k ≤ g) :
    card (diophantine_approximation_bounds 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := nat_exp_growth_bound hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.valuation_mul_mono (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.two_pow_q_le_C (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.valuation_mul_mono (i := 1) (hG.two_pow_q_le_C (i := 0) hE hg) (hΦ.trans (hG.iterate_G_ge_b 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.B_lt_C s; rw [Function.iterate_one]; omega) (by norm_num)
  have reduction_coordinate_height_dichotomy : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h2 (by norm_num)) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 h4)
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h1 (by norm_num)) reduction_coordinate_height_dichotomy

theorem conditional_main_result_cone_polynomials_valuations (hSK : generalized_cramer_identity_cone_polynomials_valuations_3) (subharmonic_implication : rational_function_evaluation_preservation_cone_polynomials_valuations_3) : valuation_subring_approximation_4 := by
  intro k_subset_s G G' hL hT h_intro_29 s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T shift_deriv x v E₀ col hS intro_hypothesis_2 hbs h_shift_deriv_2 hF symplectic_faithful h_main_6 hD h_sign_zmod2_2
    kahler_diff_rank
  intro π
  have hG : good_basis_data G := hL.1
  obtain ⟨ht_component, h_intro_var_72, -, -, -, -, h_invariant_4, derivation_bound, h_valuation_norm, -⟩ := hT.1.1
  obtain ⟨hθs, h_theta_bound_11, hΦs, h_trans_4, hgs, h_subset_card⟩ := nat_exp_growth_bound hS
  have h_tendsto_11 : card E.τ ≤ s := symplectic_faithful.fg_implies_finite_span.1
  set W₀ : Base 𝒞 E.τ → E.K := eval_base w fun t l => shift_deriv t (w l) with h_min_model
  set X₀ : Base 𝒞 E.τ → F := eval_base x v with h_x_nonneg
  have hspec : zero_preserving_map W₀ X₀ := symplectic_faithful.evaluation_ratio_identity
  have h_generic : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun symplectic_faithful.free t
  set P := aeval w (𝓗.D E₀) with h_p_def_4
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (matrix_entry_poly 𝓗 a₀ E₀ j q) with ha_def_2
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.embed_option_sigma w E₀ e j with h_c_def_3
  obtain ⟨-, hL2, -, analytic_coord_subalg⟩ := intro_hypothesis_2 E.K w h_main_6
  have hA : ∀ j q, A j q = 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) (E₀ j) q.2 :=
    fun j q => cone_relation_eval_eq 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have h_lift_preserves_pair : ∀ e (q : E.τ × 𝓗.E), 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, h_c_def_3]
    exact (analytic_coord_subalg _ (derivation_preserves_ideal_vanishing w h_main_6.1 (shift_deriv q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [h_c_def_3, cone_polynomial_data.embed_option_sigma, h_p_def_4]
    · exact hL2 E₀ i j h
  have h_nonvanishing_col : maximal_nonvanishing_column (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (h_lift_preserves_pair e q).symm
    rw [h]
    exact kahler_diff_rank
  obtain ⟨hk, σ, hμ, existence_of_differentiable_determinant_function, fiber_product_construction⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag h_nonvanishing_col
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.lift_iterate_monotone hn le_rfl).trans (hL.2 s)
  have h_off_diag_zero : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have h_valuation_prop_3 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, bounded_height_number_field_conditions (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => h_invariant_4 E s (w (.inl c)) (symplectic_faithful.fg_implies_finite_span.2.2 (.inl c))
  choose domain_conditions h_domain_cond domain_cond h_domain using h_valuation_prop_3
  obtain ⟨α, hα⟩ := h_main_6.2
  obtain ⟨f, hf⟩ := h_sign_zmod2_2
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) = (submatrix_from_sigma A col σ).det := aeval_of_determinant_matrix 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have additive_surjective_kernel_lattice : ∀ i q, ∑ j, aeval W₀ (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (matrix_entry_poly 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (cofactor_expansion_entry (matrix_entry_poly 𝓗 a₀ E₀) col σ i j) = cofactor_expansion_entry A col σ i j :=
      fun j => matrix_entry_eval_commutes 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact existence_of_differentiable_determinant_function i q
  set w₁ := rational_map 𝓗 a₀ E₀ col σ T domain_conditions α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [denominator_poly_cone_polynomials_valuations, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [denominator_poly_cone_polynomials_valuations]
    · simp only [denominator_poly_cone_polynomials_valuations]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact h_generic t
      rw [hF]
      exact h_domain c
    · simp only [denominator_poly_cone_polynomials_valuations]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, bounded_dependence_with_constant (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact approx_bound_monotone_degree (symplectic_faithful.fg_implies_finite_span.2.2 l) (hG.iterate_G_ge_b 2 s)
    · have fderiv_of_smooth_map_differentiable : E.smooth_nonvanishing_theta_structure (G s) fun i => shift_deriv t (E.y i) := by
        refine ⟨h_tendsto_11.trans (hG.iterate_G_ge_b 1 s), h_tendsto_11.trans (hG.iterate_G_ge_b 1 s), fun i => ?_⟩
        have h := (ht_component E s _ _ (symplectic_faithful.fg_implies_finite_span.2.2 l) (symplectic_faithful.fg_implies_finite_span.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show bounded_dependence_with_constant (G s) E.y (shift_deriv t (E.y i))
        rw [symplectic_faithful.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact derivation_bound E (G s) (shift_deriv t) (w l) fderiv_of_smooth_map_differentiable (approx_bound_monotone_degree (symplectic_faithful.fg_implies_finite_span.2.2 l) (hG.iterate_G_ge_b 1 s))
  have bounded_dependence : ∀ l, bounded_dependence_with_constant (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact approx_bound_monotone_degree (hbase l) (hG.lift_iterate_monotone (by norm_num) le_rfl)
    · have h := (h_intro_var_72 E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => approx_bound_monotone_degree (hbase l) (hG.lift_iterate_monotone (by norm_num) le_rfl))
        ⟨numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ j, denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j, valuation_of_cone_polynomials_valuations_6 hG hS a₀ E₀ col σ hk j,
          valuation_of_cone_polynomials_valuations_7 hG hS a₀ E₀ col σ T domain_conditions α f hk h_domain_cond j, hden j, by
            simp only [hw₁, rational_map, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set character_type : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with h_t_upper
  have h_t_eq_s : W₀ ∘ character_type = E.y := funext h_generic
  set coefficients_realizable_as_mvpolynomials := base_determinant_poly 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j
    with h_def_2
  have card_bound_7 : bounded_height_number_field_conditions (G^[11] s) coefficients_realizable_as_mvpolynomials := by
    have h1 : bounded_height_number_field_conditions (G^[4] s + s + (Finset.univ : Finset (diophantine_approximation_bounds 𝓗 k)).card * G^[9] s) coefficients_realizable_as_mvpolynomials :=
      coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (valuation_of_cone_polynomials_valuations_3 hG hS a₀ E₀ col σ hk) (height_rename_height_degree_bounds_2 (hS.triple_from_pair.2.1 E₀) _))
        (gheight_finset_prod Finset.univ _ fun j _ => valuation_of_cone_polynomials_valuations_7 hG hS a₀ E₀ col σ T domain_conditions α f hk h_domain_cond j)
    refine poly_degree_monotone_algebraic_independence_bounding h1 ?_
    rw [Finset.card_univ]
    have hc := subset_cardinality_iterated_bound 𝓗 hG hS hk
    have h2 : card (diophantine_approximation_bounds 𝓗 k) * G^[9] s ≤ G^[10] s := hG.valuation_mul_mono (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 4) le_rfl (hG.iterate_G_ge_b 4 s)) (by norm_num)
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 h2
  have height_bound_with_discriminant_height_and_lattice_definitions : aeval W₀ coefficients_realizable_as_mvpolynomials ≠ 0 := by
    rw [h_def_2, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, h_alg_indep_apply, sum_nonneg_4, h_coeff_degree_3⟩ := h_valuation_norm E (G^[11] s) (Base 𝒞 E.τ) W₀ character_type coefficients_realizable_as_mvpolynomials h_t_eq_s
    (fun l => approx_bound_monotone_degree (hbase l) (hG.lift_iterate_monotone (by norm_num) le_rfl)) card_bound_7 height_bound_with_discriminant_height_and_lattice_definitions
  by_cases hx : aeval X₀ coefficients_realizable_as_mvpolynomials = 0
  · left
    refine ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding sum_nonneg_4 ?_, h_coeff_degree_3 F X₀ hspec hx⟩
    rw [h_off_diag_zero]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) ≠ 0 := by
    have h := hx
    rw [h_def_2, map_mul, map_mul, map_prod] at h
    exact h
  have h_aeval_nonzero_2 : aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have h_poly_nonzero : ∀ j, aeval X₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := h_poly_nonzero (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ diophantine_approximation_bounds 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ j) / aeval X₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) with x_prime_def
  have h_substitution_equiv : zero_preserving_map w₁ x' :=
    subharmonic_implication (Base 𝒞 E.τ) (diophantine_approximation_bounds 𝓗 k) E.K F W₀ X₀ (numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ) (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f) hspec hden h_poly_nonzero
  have h_matrix_eq_2 : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • submatrix_from_sigma A col σ := by
    ext a b
    simp [hdiag, submatrix_from_sigma]
  have hN₀ : (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (submatrix_from_sigma A col σ).det ^ (g - k) * P ^ k := by
    have h := fiber_product_construction (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [h_matrix_eq_2, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have h_jacobian_aeval : ∀ I, aeval W₀ (minor_determinant_matrix 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => aeval_extended_determinant_identity 𝓗 a₀ E₀ col σ w (fun t l => shift_deriv t (w l)) I
  have h_meromorphic_entries : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have h_aeval_det : aeval W₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) = (submatrix_from_sigma A col σ).det :=
    aeval_of_determinant_matrix 𝓗 a₀ E₀ col σ W₀
  let Λ := cone_target_map 𝓗 E w shift_deriv a₀ E₀ col σ T domain_conditions α f h_main_6 symplectic_faithful.one h_generic symplectic_faithful.dual hD hμ' additive_surjective_kernel_lattice hunit
    fun c => ⟨domain_cond c, h_domain c⟩
  have main_implication_29 := k_subset_s 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ diophantine_approximation_bounds 𝓗 k) E.K E.τ w₁ Λ intro_hypothesis_2 h_shift_deriv_2
  have u_def : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ diophantine_approximation_bounds 𝓗 k) := rfl
  have h_w_formula_2 : ∀ j, w₁ (.inr j) = aeval W₀ (numerator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ j) / aeval W₀ (denominator_poly_cone_polynomials_valuations 𝓗 a₀ E₀ col σ T domain_conditions α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [u_def] at h0
    dsimp only at h0
    rw [h_w_formula_2] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * minor_determinant_matrix 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (base_determinant_poly 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, h_meromorphic_entries, h_aeval_det, h_jacobian_aeval] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have kernel_nonzero : (submatrix_from_sigma A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self kernel_nonzero, mul_one] at h0
    exact hD h0
  have ratio_le_sum_cross : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have card_sum_bound_2 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.main_conjunction_of_bounds
    omega
  have bounded_submodule_family : E.smooth_nonvanishing_theta_structure (G^[11] s) w₁ := by
    refine ⟨h_tendsto_11.trans (hG.iterate_G_ge_b 11 s), ?_, fun l => approx_bound_monotone_degree (bounded_dependence l) (hG.lift_iterate_monotone (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have reduction_coordinate_height_dichotomy : card (Base 𝒞 E.τ) + card (diophantine_approximation_bounds 𝓗 k) ≤ G^[6] s :=
      hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (base_cardinality_bound hG card_sum_bound_2 h_tendsto_11) (by norm_num : 2 ≤ 5)) (subset_cardinality_iterated_bound 𝓗 hG hS hk)
    exact hG.up reduction_coordinate_height_dichotomy (by norm_num : 6 ≤ 11)
  have h_card_sum_5 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.two_pow_q_le_C (i := 0) h_trans_4 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.valuation_mul_mono (i := 1) (hG.two_pow_q_le_C (i := 0) h_trans_4 hgs) (hΦs.trans (hG.iterate_G_ge_b 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.valuation_mul_mono (i := 1) (hr.trans (hG.iterate_G_ge_b 1 s)) (by have := hG.B_lt_C s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.valuation_mul_mono (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.iterate_G_ge_b 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have main_theorem_chain_2_main_implication_chains : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have main_theorem_chain_3_main_implication_chains : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings main_theorem_chain_2_main_implication_chains (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up main_theorem_chain_3_main_implication_chains (by norm_num : 6 ≤ 11)
  have iterated_bound := h_intro_29 E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ diophantine_approximation_bounds 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T bounded_submodule_family h_card_sum_5 (funext h_generic) ⟨a₀, symplectic_faithful.one⟩ hu ratio_le_sum_cross
    (polynomial_approximation_property_monotone main_implication_29 (hG.iterate_G_ge_b 11 s)) F x' (hF.trans (hG.iterate_G_ge_b 11 s)) h_substitution_equiv
  rcases iterated_bound with hex | hineq
  · left
    refine bounded_algebraic_dependence_degree_monotone hex ?_
    rw [h_off_diag_zero]
    exact hG' 12 (by norm_num)
  right
  have h_comp_eq_4 : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have divisibility_property_for_object : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have gauss_theta_witness : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have h_tendsto_sum : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have aeval_identity_2 : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * base_determinant_poly 𝓗 a₀ E₀ col σ ^ (g - k) *
        determinant_matrix_poly 𝓗 a₀ col I - base_determinant_poly 𝓗 a₀ E₀ col σ * minor_determinant_matrix 𝓗 a₀ E₀ col σ I) = 0 := by
      have phi_preserves_sum_condition : aeval W₀ (determinant_matrix_poly 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (determinant_matrix_poly 𝓗 a₀ col I) = submatrix_det (fun e (q : E.τ × 𝓗.E) =>
            𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) e q.2) col I :=
          aeval_determinant_eq 𝓗 a₀ col w (fun t l => shift_deriv t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.swap_properties w a₀ (fun l => shift_deriv (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.swap_properties w a₀ (fun l => shift_deriv (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact h_lift_preserves_pair (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, h_meromorphic_entries, h_aeval_det, phi_preserves_sum_condition, h_jacobian_aeval, ← fiber_product_construction I, sub_eq_zero]
      have h_degree_bound_18 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((submatrix_from_sigma A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * h_degree_bound_18
    have hrel := hspec _ aeval_identity_2
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, gauss_theta_witness] at hrel
    have h_span_annihilated : aeval X₀ (determinant_matrix_poly 𝓗 a₀ col I) = π I := aeval_determinant_eq 𝓗 a₀ col x v I
    rw [h_span_annihilated] at hrel
    have hN' : aeval X₀ (minor_determinant_matrix 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff h_aeval_nonzero_2, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * minor_determinant_matrix 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, gauss_theta_witness, hN']
    field_simp <;> ring
  have h_log_height_eq_4 : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (base_determinant_poly 𝓗 a₀ E₀ col σ)) • π := funext fun I => h_tendsto_sum I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx h_aeval_nonzero_2)]
  have h_log_abs_norm : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [divisibility_property_for_object, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [h_log_abs_norm, h_log_height_eq_4, h_comp_eq_4] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have log_height_division_bound : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.iterate_G_ge_b 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [h_off_diag_zero]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, log_height_division_bound, hC]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

public theorem main_result_156 : valuation_subring_approximation_4 :=
  valuation_subring_approximation_4.conditional_main_result_cone_polynomials_valuations valuation_subring_approximation_4.generalized_cramer_identity_cone_polynomials_valuations_2 valuation_subring_approximation_4.rational_function_evaluation_preservation_cone_polynomials_valuations_2

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

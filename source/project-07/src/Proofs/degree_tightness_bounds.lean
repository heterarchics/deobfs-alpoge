module

public import Proofs.parametrized_height_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.empty_module_42
public import Proofs.derivation_transcendence_basis
public import Proofs.multiplicative_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent, Nat.one_le_two_pow]

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, hx⟩

private theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_hold σ σ g g' P Q
  exact h hP hQ

private theorem g_tightness_prod {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_hold σ τ g g 0 0
  exact (h s f hf).2

private theorem gheight_optionEquivLeft {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : main_estimates_and_descent g R) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_hold σ σ g g 0 0
  exact h R hR

private theorem aeval_optionEquivLeft_eval2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_nonzero_algebraic_independent {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem valuation_aeval_commutes_parametrized_height_bounds_2 {ι K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, valuation_data_diophantine_approximation_framework_2.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left (z.A.mul_mem ha hb), valuation_data_diophantine_approximation_framework_2.val, dite_eq_left ha, valuation_data_diophantine_approximation_framework_2.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem val_ne_zero_2 {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem logHeight1_ratio_bound {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem product_evaluation_rearrangement {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem lift_preserves_auxiliary_construction_parametrized_height_bounds_2_3 : valuation_homomorphism_properties := by
  intro G G' hG hL h_bound_32 hR g P T f theta_in_nonunits hind hq
  classical
  have h_thousand_le := hG.1
  obtain ⟨h_extra_19, h_intro_var_28, h_intro_ctx, -, -, -, -, -, h_valuation_norm, -⟩ := hL
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, bounded_dependence_with_constant g E.y (P.x l) := theta_in_nonunits.2.2.1
  have term_yproqc : ∀ i, bounded_dependence_with_constant (G^[1] g) E.y (ρ i) := fun i =>
    (h_intro_var_28 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb corollary_Q hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with h_def_q
  have hqf : ∀ i, q * f i = aeval P.x (p i) := product_evaluation_rearrangement P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T theta_in_nonunits.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := h_thousand_le.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := h_thousand_le.frame_growth_lower_bound g; have := theta_in_nonunits.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := h_thousand_le.frame_growth_lower_bound g; have := theta_in_nonunits.1; simp; omega
  have quadratic_form_real_part_nonnegativity : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have h_card_sum_5 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    h_thousand_le.c_plus_8_le_C (h_thousand_le.c_plus_8_le_C quadratic_form_real_part_nonnegativity hM1) ((by omega : 1 ≤ P.M + 1).trans (h_thousand_le.up hM1 (by norm_num)))
  have hpb : ∀ i, main_estimates_and_descent (G^[3] g) (p i) := fun i => by
    refine integrality_degree_monotone_polynomial_homogenization_lift (product_degree_bound_homogenization_degree_bounds_2 (ha i) (g_tightness_prod _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact quadratic_form_real_part_nonnegativity
    exact h_thousand_le.c_plus_8_le_C (h_thousand_le.up hg1 (by norm_num)) (h_thousand_le.entropy_subadditive hc hg1)
  have not_indep_x : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ main_estimates_and_descent (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine h_intro_ctx E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le quadratic_form_real_part_nonnegativity
    · simpa using hn1
    · rintro (_ | i)
      exacts [approximation_monotone_in_degree_approximation_ring_operations (hxs l) hg1, term_yproqc i]
    · intro hi
      refine bounded_height_framework.V.homogeneous_aeval_and_localization.derivations_bound_algebraic_independence P.shift_deriv (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R r_nonneg hRb h_config_exists using not_indep_x
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using r_nonneg l)
  have hcs : ∀ l, bounded_dependence_with_constant (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : bounded_dependence_with_constant (G^[3] g) E.y (aeval ρ (c l)) :=
      (h_intro_var_28 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => approximation_monotone_in_degree_approximation_ring_operations (term_yproqc i) (h_thousand_le.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl))
        ⟨c l, 1, (gheight_optionEquivLeft (hRb l)).2 _, pred_holds_for_one _, by simp, by simp⟩
    exact (h_extra_19 E _ _ _ h1 h1).2.2.2.1
  have h_bounded_dependence_6 : bounded_dependence_with_constant (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : bounded_dependence_with_constant (G^[4] g) E.y (aeval P.x (p 0)) :=
      (h_intro_var_28 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => approximation_monotone_in_degree_approximation_ring_operations (hxs l) (h_thousand_le.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g))
        ⟨p 0, 1, hpb 0, pred_holds_for_one _, by simp, by simp⟩
    exact (h_extra_19 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have h_extra_24 : Field.bounded_family_operations (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (h_thousand_le.up h_card_sum_5 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact h_bounded_dependence_6
      · exact approximation_monotone_in_degree_approximation_ring_operations (term_yproqc i) (h_thousand_le.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)
      · exact approximation_monotone_in_degree_approximation_ring_operations (hcs l) (h_thousand_le.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)
  obtain ⟨h, h_bounded_poly_2, hhx, existence_special_eigenvector⟩ := h_bound_32 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (h_thousand_le.up quadratic_form_real_part_nonnegativity (by norm_num)),
      (Fintype.card_fin _).trans_le (h_thousand_le.up hM1 (by norm_num)),
      fun l => approximation_monotone_in_degree_approximation_ring_operations (hxs l) (h_thousand_le.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g)⟩ P.adjoin_eq_top_2 h_extra_24
  obtain ⟨H, h_alg_indep_apply, h_second_component_9, h_coeff_degree_2⟩ := h_valuation_norm E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => approximation_monotone_in_degree_approximation_ring_operations (hxs l) (h_thousand_le.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g)) h_bounded_poly_2 hhx
  refine ⟨p, q, fun i => ⟨integrality_degree_monotone_polynomial_homogenization_lift (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift h_second_component_9 (hG.le (i := 7) le_rfl (by norm_num)), h_coeff_degree_2 F y hy hhy⟩
  right
  obtain ⟨z, h_z_mem, hzx⟩ := existence_special_eigenvector F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have complex_sign_to_zmod2 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(valuation_aeval_commutes_parametrized_height_bounds_2 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have h_rho_eval_nonzero : ∀ i, ρ i ∈ z.A := fun i =>
    h_z_mem _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have hermitian_matrix_eq : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    h_z_mem _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set one_point_to_pair_snd : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have h_scaled_variance : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight one_point_to_pair_snd := fun i => by
    have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => corollary_Q j) rational_in_zmultiples_implies_zero) rational_in_zmultiples_implies_zero
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have valuation_aeval_commutes_2 := (valuation_aeval_commutes_parametrized_height_bounds_2 z P.x hxA (p 0)).1
    have hu0 : one_point_to_pair_snd 0 ≠ 0 := by
      rw [show one_point_to_pair_snd 0 = aeval y (p 0) from rfl, ← complex_sign_to_zmod2]
      exact val_ne_zero_2 z hp0 valuation_aeval_commutes_2 (h_z_mem _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = one_point_to_pair_snd i.succ / one_point_to_pair_snd 0 := by
      rw [eq_div_iff hu0, show one_point_to_pair_snd i.succ = aeval y (p i.succ) from rfl,
        show one_point_to_pair_snd 0 = aeval y (p 0) from rfl, ← complex_sign_to_zmod2, ← complex_sign_to_zmod2, ← hrel, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z valuation_aeval_commutes_2 (h_rho_eval_nonzero i),
        mul_comm]
    rw [e]
    exact logHeight1_ratio_bound one_point_to_pair_snd i.succ 0
  have bounded_integral_power_and_root : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have h_z_in_analytic : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, h_rho_eval_nonzero i]
    have h_sum_eval_zero := (valuation_aeval_commutes_parametrized_height_bounds_2 z _ h_z_in_analytic (R l)).2
    rw [h_config_exists l, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at h_sum_eval_zero
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, aeval_optionEquivLeft_eval2] at h_sum_eval_zero
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (gheight_optionEquivLeft (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ h_sum_eval_zero.symm
    have boolean_component_weight := valuation_aeval_commutes_parametrized_height_bounds_2 z ρ h_rho_eval_nonzero (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← boolean_component_weight.2]
    exact val_ne_zero_2 z (aeval_nonzero_algebraic_independent hind (hc0 l)) boolean_component_weight.1 (hermitian_matrix_eq l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have l_pos : 0 ≤ logHeight one_point_to_pair_snd := logHeight_nonneg _
  set ring_hom_commutes : ℝ := (G (G^[2] g) : ℝ) with valuation_bound_4
  have valuation_bound_4 : 0 ≤ ring_hom_commutes := Nat.cast_nonneg _
  have hypothesis_name : ∀ l, logHeight₁ (y l) ≤ ring_hom_commutes * (finrank ℚ F + P.n * logHeight one_point_to_pair_snd) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight one_point_to_pair_snd / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (h_scaled_variance i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (ring_hom_commutes * (1 + P.n * (logHeight one_point_to_pair_snd / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((bounded_integral_power_and_root l).trans
            (mul_le_mul_of_nonneg_left (by linarith) valuation_bound_4)) hd.le
      _ = ring_hom_commutes * (finrank ℚ F + P.n * logHeight one_point_to_pair_snd) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      h_thousand_le.entropy_subadditive (h_thousand_le.up hM1 (by norm_num : 1 ≤ 3)) (h_thousand_le.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      h_thousand_le.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (h_thousand_le.entropy_subadditive h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := bounded_height_framework.V.homogeneous_aeval_and_localization.log_height_le_sum_log_heights y
    _ ≤ ∑ _l : Fin (P.M + 1), ring_hom_commutes * (finrank ℚ F + P.n * logHeight one_point_to_pair_snd) :=
      Finset.sum_le_sum fun l _ => hypothesis_name l
    _ = (P.M + 1) * ring_hom_commutes * (finrank ℚ F + P.n * logHeight one_point_to_pair_snd) := by simp; ring
    _ ≤ (P.M + 1) * ring_hom_commutes * ((P.n + 1) * (finrank ℚ F + logHeight one_point_to_pair_snd)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight one_point_to_pair_snd) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight one_point_to_pair_snd) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds

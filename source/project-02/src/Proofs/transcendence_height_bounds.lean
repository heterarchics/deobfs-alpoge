module
public import Proofs.growth_function_iterates
public import Proofs.poly_coefficient_norms
public import Proofs.integral_adjoin_derivation

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.derivation_valuation_main

private theorem vanishing_order_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem subalgebra_elem_is_integral {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem degree_monotone_predicate (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P := (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem valuation_neg_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) := (bounded_poly_closure_properties_holds σ σ g g P 0).2.2.2.2.1 hP

private theorem height_bound_addition_bound_increases (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_rename_injective_number_field_approximation_and_witt_vectors (f : σ → τ) (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem g_tightness_option_equiv {R : MvPolynomial (Option σ) ℤ} (hR : bounded_height_number_field_structure g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem degree_bound_aeval_2 (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : bounded_height_number_field_structure g p) :
    bounded_dependence_with_constant (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact height_bound_addition_bound_increases (degree_monotone_predicate (by omega) (degree_of_variable none))
      (valuation_neg_ball_containment_transcendence (degree_monotone_predicate (by omega) (height_rename_injective_number_field_approximation_and_witt_vectors some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem approximation_combination {w : σ → K} {g : ℕ} {x : K} (hx : bounded_rational_expression g w x) :
    bounded_dependence_with_constant (g + 2) w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => corollary_Q ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact degree_monotone_predicate (by omega) (height_bound_addition_bound_increases (valuation_mul_ball_containment_transcendence (degree_of_variable none) (height_rename_injective_number_field_approximation_and_witt_vectors some hb))
      (valuation_neg_ball_containment_transcendence (degree_monotone_predicate (by omega) (height_rename_injective_number_field_approximation_and_witt_vectors some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem aeval_option_decompose_approximation_derivation_extension {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_nonvanishing [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem log_derivative_product_rule_transcendence_degree_height_bounds {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem derivative_quotient_rule_transcendence_degree_height_bounds {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem log_derivative_quotient_rule {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [derivative_quotient_rule_transcendence_degree_height_bounds D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem log_derivative_multiset_product (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, log_derivative_product_rule_transcendence_degree_height_bounds D hx h0, h]

private theorem log_derivative_linear_shift_identity {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem main_lift_preserves_transcendental_extension : transcendence_degree_height_bounds.prop_implies_of_relation := by
  classical
  intro main_result_height_bound_roth_theorem_6 a G G' reduce_polynomial_identity_to_S M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := reduce_polynomial_identity_to_S
  have coeff_zero_ne : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.iterate_monotone_teichmuller_lift_construction_3 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.iterate_growth_bound_growing_function_iteration_bounds 1 g).trans (coeff_zero_ne 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.iterate_growth_bound_growing_function_iteration_bounds 2 g).trans (coeff_zero_ne 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.iterate_bound_apply_g (hT.iterate_bound_apply_g (hT.iterate_growth_bound_growing_function_iteration_bounds 1 g))).trans (coeff_zero_ne 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have kernel_nonzero : ∀ {k : ℕ} {b : M}, bounded_dependence_with_constant k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, h_alg_indep_apply, -, h_second_component_24⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at h_second_component_24
    exact aeval_nonvanishing hc h_alg_indep_apply h_second_component_24
  set B : Set M := {b | bounded_dependence_with_constant (g + 1) y b}
  have h_b_finite : B.Finite := (main_result_height_bound_roth_theorem_6 M γ (g + 1) y hy).1
  have log_nonneg_bound : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, degree_monotone_predicate (by omega) (degree_of_variable none), by simp⟩
  obtain ⟨α, card_le_g_pow, h_alpha_prop⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) h_b_finite ⟨0, log_nonneg_bound⟩
  have hα0 : τ - α ≠ 0 := kernel_nonzero card_le_g_pow
  have h_u_good : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_alpha_prop b hb) zero_le'
  have hsub : ∀ b ∈ B, bounded_dependence_with_constant (G' g) y (α - b) := by
    intro b hb
    have am := hT.height_closed_under_ring_ops ⟨M, γ, y, hy⟩
    have hα' : bounded_dependence_with_constant (G (g + 1)) y α := vanishing_order_monotone (by have := hT.c_plus_8_le_C (g + 1); omega) card_le_g_pow
    have hnb : bounded_dependence_with_constant (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact vanishing_order_monotone hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | bounded_rational_expression g c s ∧ s ∈ O}
  have h_finite_chars : Q.Finite :=
    (main_result_height_bound_roth_theorem_6 M (Option γ) (g + 2) c hc).1.subset fun s hs => approximation_combination hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (h_b_finite.image _).union h_finite_chars
  have image_subset_2 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact h_u_good b hb
    · exact hs.2
  obtain ⟨h_witness_107, h_o_exists, -, h_nm⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', vanishing_order_monotone hg1 card_le_g_pow, h_witness_107.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs h_remainder_11 => hTR s (Or.inr ⟨hs, h_remainder_11⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => h_o_exists _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => h_o_exists r hr) (Algebra.adjoin_le image_subset_2)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨obtain_pair_3, second_component_4⟩ := h_nm D fun j => hD (some j)
  have h_val_le_one : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    subalgebra_elem_is_integral (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have nonvanishing_log_representation : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [log_derivative_linear_shift_identity D hq (kernel_nonzero hb)]
    have hu := subalgebra_elem_is_integral (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((h_val_le_one q).mul hu).add
      ((is_integral_mono_derivation_valuation_main hle (second_component_4 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have h_dual_deriv_3 : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [derivative_quotient_rule_transcendence_degree_height_bounds D (kernel_nonzero hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (subalgebra_elem_is_integral (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((h_val_le_one q).sub (nonvanishing_log_representation b hb))
  have coefficients_realizable_as_mvpolynomials : ∀ p : MvPolynomial (Option γ) ℤ, bounded_height_number_field_structure g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have homogeneous_form_eval_diophantine_approximation_main_2 : aeval c p = P.eval τ := aeval_option_decompose_approximation_derivation_extension c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [homogeneous_form_eval_diophantine_approximation_main_2, h, Polynomial.eval_zero])
    have bounded_integral_power_and_root : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      vanishing_order_monotone (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [aeval_option_decompose_approximation_derivation_extension]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [homogeneous_form_eval_diophantine_approximation_main_2]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have h_lead_ne_zero : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : bounded_dependence_with_constant (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact vanishing_order_monotone hg2 (degree_bound_aeval_2 y ((g_tightness_option_equiv hp).2 _))
    obtain ⟨h_c_times_e_ne_zero, H_product_rule⟩ := log_derivative_multiset_product D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact kernel_nonzero (bounded_integral_power_and_root β hβ))
    rw [hfac, log_derivative_product_rule_transcendence_degree_height_bounds D h_lead_ne_zero h_c_times_e_ne_zero, H_product_rule, Multiset.map_map]
    refine (is_integral_mono_derivation_valuation_main hle (second_component_4 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact nonvanishing_log_representation β (bounded_integral_power_and_root β hβ)
  have hquot : ∀ s, bounded_rational_expression g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', h_eq_pair, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero h_eq_pair hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, log_derivative_quotient_rule D hp0 h_eq_pair]
    exact (coefficients_realizable_as_mvpolynomials p hp hp0).sub (coefficients_realizable_as_mvpolynomials p' hp' h_eq_pair)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (is_integral_closed_under_adjoin_with_derivation R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨subalgebra_elem_is_integral (hle hs), is_integral_mono_derivation_valuation_main hle (obtain_pair_3 s hs)⟩
  refine ⟨subalgebra_elem_is_integral (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, h_remainder_11⟩
  · exact h_dual_deriv_3 b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (subalgebra_elem_is_integral (hTR s (Or.inr ⟨hsq, h_remainder_11⟩))).mul (hquot s hsq)

end bounded_height_framework.transcendence_degree_height_bounds

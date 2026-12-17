module
public import Proofs.iterated_eval_valuation_ring

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
open valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma valuation_mul_on_ring (hV : ultrafilter_limit_field_axioms) {O : upper_range_set F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valuation_apply_x O (x * z) = valuation_apply_x O x * valuation_apply_x O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma valuation_sub_on_ring (hV : ultrafilter_limit_field_axioms) {O : upper_range_set F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valuation_apply_x O (x - z) = valuation_apply_x O x - valuation_apply_x O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma adjoin_two_elements_polynomial {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = eval_poly_in_poly t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [eval_poly_in_poly]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [eval_poly_in_poly]⟩
  | algebraMap c => exact ⟨C (C c), by simp [eval_poly_in_poly]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [eval_poly_in_poly]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [eval_poly_in_poly]⟩

omit [NumberField F] in
lemma bivariate_common_divisor (A B : F[X][X]) : ∃ d, bounded_bivariate_polynomial A d ∧ bounded_bivariate_polynomial B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma derivation_bivariate_polynomial_eval {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (eval_poly_in_poly t y w) = eval_poly_in_poly t y w' + eval_poly_in_poly t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [eval_poly_in_poly, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [eval_poly_in_poly, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma bivariate_taylor_at_point (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set q_coeff_base := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - q_coeff_base.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : q_coeff_base.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ q_coeff_base := by rw [dvd_iff_isRoot]; exact hb
  have is_unit_preserved_under_ring_map : q_coeff_base.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← is_unit_preserved_under_ring_map, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma valuation_divisibility_lift (hV : ultrafilter_limit_field_axioms) {P : F[X][X]} {t y : K}
    (hM : entropy_axioms_full P t y) {O : upper_range_set F K} (t_in_o : t ∈ O.1) (h_key_input : y ∈ O.1)
    (hs : valuation_apply_x O (eval_poly_in_poly t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, eval_poly_in_poly t y w = (t - algebraMap F K (valuation_apply_x O t)) ^ k * o →
      ∃ u v : F[X][X], valuation_apply_x O (eval_poly_in_poly t y v) ≠ 0 ∧
        eval_poly_in_poly t y w * eval_poly_in_poly t y v = (t - algebraMap F K (valuation_apply_x O t)) ^ k * eval_poly_in_poly t y u := by
  set a := valuation_apply_x O t with ha
  set b := valuation_apply_x O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have h_k_bound_2 : t - algebraMap F K a ∈ O.1 := sub_mem t_in_o (hcst a)
  have g_nonzero_tau : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_val_eq_shift : valuation_apply_x O (t - algebraMap F K a) = 0 := by
    rw [valuation_sub_on_ring hV t_in_o (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w : F[X][X], eval_poly_in_poly t y w ∈ O.1 ∧
      valuation_apply_x O (eval_poly_in_poly t y w) = w.evalEval a b := fun w => iterated_eval_in_valuation_ring hV t_in_o h_key_input w
  have hP0 : eval_poly_in_poly t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := bivariate_taylor_at_point a b P (by
    rw [← (homogeneous_form_eval_diophantine_approximation_main_2 P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have h_integrality : valuation_apply_x O (eval_poly_in_poly t y p₂) ≠ 0 := by
    rw [(homogeneous_form_eval_diophantine_approximation_main_2 p₂).2, hp₂, ← (homogeneous_form_eval_diophantine_approximation_main_2 (derivative P)).2]
    exact hs
  have form_eval_eq : eval_poly_in_poly t y P = (t - algebraMap F K a) * eval_poly_in_poly t y p₁ +
      (y - algebraMap F K b) * eval_poly_in_poly t y p₂ := by
    conv_lhs => rw [hP]
    simp [eval_poly_in_poly]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [eval_poly_in_poly]⟩
    rw [(homogeneous_form_eval_diophantine_approximation_main_2 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (homogeneous_form_eval_diophantine_approximation_main_2 w).2, hw, valuation_mul_on_ring hV (pow_mem h_k_bound_2 _) ho, pow_succ,
        valuation_mul_on_ring hV (pow_mem h_k_bound_2 _) h_k_bound_2, h_val_eq_shift]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := bivariate_taylor_at_point a b w hwv
    have ev_submodule_eq_one : eval_poly_in_poly t y w = (t - algebraMap F K a) * eval_poly_in_poly t y w₁ +
        (y - algebraMap F K b) * eval_poly_in_poly t y w₂ := by
      conv_lhs => rw [hw']
      simp [eval_poly_in_poly]
    have key : (t - algebraMap F K a) * eval_poly_in_poly t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * eval_poly_in_poly t y p₂)) := by
      have e1 : eval_poly_in_poly t y (w₁ * p₂ - w₂ * p₁) = eval_poly_in_poly t y w₁ * eval_poly_in_poly t y p₂ -
          eval_poly_in_poly t y w₂ * eval_poly_in_poly t y p₁ := by simp [eval_poly_in_poly]
      rw [e1]
      linear_combination (-(eval_poly_in_poly t y p₂)) * ev_submodule_eq_one + (eval_poly_in_poly t y w₂) * form_eval_eq -
        (eval_poly_in_poly t y w₂) * hP0 + (eval_poly_in_poly t y p₂) * hw
    obtain ⟨u, v, boolean_component_weight, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * eval_poly_in_poly t y p₂)
      (mul_mem ho (homogeneous_form_eval_diophantine_approximation_main_2 p₂).1) (mul_left_cancel₀ g_nonzero_tau key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : eval_poly_in_poly t y (p₂ * v) = eval_poly_in_poly t y p₂ * eval_poly_in_poly t y v := by simp [eval_poly_in_poly]
      rw [e2, valuation_mul_on_ring hV (homogeneous_form_eval_diophantine_approximation_main_2 p₂).1 (homogeneous_form_eval_diophantine_approximation_main_2 v).1]
      exact mul_ne_zero h_integrality boolean_component_weight
    · have e2 : eval_poly_in_poly t y (p₂ * v) = eval_poly_in_poly t y p₂ * eval_poly_in_poly t y v := by simp [eval_poly_in_poly]
      have e1 : eval_poly_in_poly t y (w₁ * p₂ - w₂ * p₁) = eval_poly_in_poly t y w₁ * eval_poly_in_poly t y p₂ -
          eval_poly_in_poly t y w₂ * eval_poly_in_poly t y p₁ := by simp [eval_poly_in_poly]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (eval_poly_in_poly t y p₂ * eval_poly_in_poly t y v) * ev_submodule_eq_one -
        (eval_poly_in_poly t y w₂ * eval_poly_in_poly t y v) * form_eval_eq + (eval_poly_in_poly t y w₂ * eval_poly_in_poly t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma derivation_preserves_valuation_ring_valuation_ring_transcendental_bounds (hV : ultrafilter_limit_field_axioms) {P : F[X][X]} {t y : K} (hM : entropy_axioms_full P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : upper_range_set F K} (t_in_o : t ∈ O.1) (h_key_input : y ∈ O.1)
    (hs : valuation_apply_x O (eval_poly_in_poly t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := valuation_apply_x O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w : F[X][X], eval_poly_in_poly t y w ∈ O.1 ∧
      valuation_apply_x O (eval_poly_in_poly t y w) = w.evalEval a (valuation_apply_x O y) := fun w => iterated_eval_in_valuation_ring hV t_in_o h_key_input w
  have g_nonzero_tau : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_d_eq_eval : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := derivation_bivariate_polynomial_eval (y := y) hD P
    have hP0 : eval_poly_in_poly t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (inverse_in_valuation_ring_nonzero hV (homogeneous_form_eval_diophantine_approximation_main_2 (derivative P)).1 hs).1
    have kernel_nonzero : eval_poly_in_poly t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(eval_poly_in_poly t y P') * (eval_poly_in_poly t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (homogeneous_form_eval_diophantine_approximation_main_2 P').1) hinv
  have h_obtain_3 : ∀ w : F[X][X], D (eval_poly_in_poly t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := derivation_bivariate_polynomial_eval (y := y) hD w
    rw [hw']
    exact add_mem (homogeneous_form_eval_diophantine_approximation_main_2 w').1 (mul_mem (homogeneous_form_eval_diophantine_approximation_main_2 _).1 h_d_eq_eval)
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 bilinear_form_add_left_pointwise_product_bilinear_shift
  obtain ⟨u₀, rfl⟩ := adjoin_two_elements_polynomial hr
  obtain ⟨v₀, rfl⟩ := adjoin_two_elements_polynomial hs'
  by_cases hv₀ : eval_poly_in_poly t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, h_divides, h_val_lt_one_10⟩ := bivariate_common_divisor P v₀
  obtain ⟨V, R, hR, -, is_valuation_ring_2⟩ := bezout_identity_bounded_degree hM h_divides h_val_lt_one_10 hv₀
  obtain ⟨R₁, hR₁, product_rule_arg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have r1_eval_ne_zero : R₁.eval a ≠ 0 := by
    intro h
    exact product_rule_arg (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := eval_poly_in_poly t y u₀ / eval_poly_in_poly t y v₀ with hf_def
  have hfR : eval_poly_in_poly t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : eval_poly_in_poly t y (u₀ * V) = eval_poly_in_poly t y u₀ * eval_poly_in_poly t y V := by simp [eval_poly_in_poly]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, hf_def]
    field_simp
    linear_combination (eval_poly_in_poly t y u₀) * is_valuation_ring_2 + (eval_poly_in_poly t y u₀) * e2
  have h_aeval_in_o : aeval t R₁ ∈ O.1 := by
    have := (homogeneous_form_eval_diophantine_approximation_main_2 (C R₁)).1
    simpa [eval_poly_in_poly] using this
  obtain ⟨u, v, boolean_component_weight, huv⟩ := valuation_divisibility_lift hV hM t_in_o h_key_input hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf h_aeval_in_o) hfR
  set q := eval_poly_in_poly t y (C R₁ * v) with hq
  have h_approx_2 : q = aeval t R₁ * eval_poly_in_poly t y v := by rw [hq]; simp [eval_poly_in_poly]
  have hqv : valuation_apply_x O q ≠ 0 := by
    rw [(homogeneous_form_eval_diophantine_approximation_main_2 _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (homogeneous_form_eval_diophantine_approximation_main_2 v).2]
    exact mul_ne_zero r1_eval_ne_zero boolean_component_weight
  have hfq : f * q = eval_poly_in_poly t y u := by
    rw [hfR] at huv
    rw [h_approx_2]
    apply mul_left_cancel₀ (pow_ne_zero m g_nonzero_tau)
    linear_combination huv
  have h_q_inv_le_j := (inverse_in_valuation_ring_nonzero hV (homogeneous_form_eval_diophantine_approximation_main_2 _).1 hqv).1
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (eval_poly_in_poly t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (h_obtain_3 u) (mul_mem hf (h_obtain_3 _))) h_q_inv_le_j

end valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds

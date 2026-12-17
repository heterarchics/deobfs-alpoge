import Proofs.germ_height_bound
import Proofs.size_tower_growth_bounds
import Proofs.log_height_norm_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)

private theorem valuation_of_unit_is_one_height_bound_roth_theorem {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem valuation_pow_multiplicative {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  | succ k ih => rw [pow_succ, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (pow_mem hx k) hx, ih, pow_succ]

private theorem valuation_inv_eq_inv_val {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem bound_mono_dvd {F : Type} [Field F] [NumberField F] (hl : is_valuation_ring)
    (w : theory_with_continuous_lub F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem divisibility_monotone_height_bound_roth_theorem (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : ev_join_meet_defect N S ∣ ev_join_meet_defect N S' := by
  unfold ev_join_meet_defect
  have h1 : computable_factorial_computable_function_closure_5 (2 ^ S) ∣ computable_factorial_computable_function_closure_5 (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem germ_monotonicity_germ_valuation_monotonicity {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hle : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (property_monotone_in_b (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic hle) hs)⟩

private theorem size_gt_identity (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem norm_bound_composite (hl : is_valuation_ring) (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (hT : ghost_map_span_estimate)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3) (hs : s < a) (integrality_from_condition : m ≤ a) (ht : ∀ j, 𝒢.constrained_simplex 2 L (t j))
    (hf : 𝒢.constrained_simplex 2 L f) (hσ : 𝒢.constrained_simplex 2 L σ)
    (cone_witt_cond : ∀ O : ValuationSubring 𝒢.K, rationals_and_elements_in_valuation_subring O t → σ * f ^ m ∈ O) (w : theory_with_continuous_lub F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (ev_join_meet_defect N (size (L + threshold_power a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have h_a_le_l : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have h_j_bound_2 : choice_admissibility 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := size_gt_identity L
      omega
    · simp only [mv_polynomial_coefficient_sum_abs, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.constrained_simplex 2 (L + threshold_power a 1) (σ * f ^ m) := by
    have h := (field_ext_intro F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa h_a_le_l le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) h_j_bound_2
    rwa [hden] at h
  have complex_sign_to_zmod2 : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z hσ.1 (pow_mem hf.1 m), valuation_pow_multiplicative 𝒢.z hf.1]
  rw [← complex_sign_to_zmod2]
  by_cases corollary_Q : σ * f ^ m = 0
  · rw [corollary_Q, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := binomial_coefficient_positivity a 1
  have h_cost_bound_4 : 2 * threshold_power a 1 ≤ threshold_power a 2 := binom_double_le_succ a 1
  have h_binom_double_le_2 : 2 * threshold_power a 2 ≤ threshold_power a 3 := binom_double_le_succ a 2
  have binom_double_le_succ_inst : 2 * threshold_power a 3 ≤ threshold_power a 4 := binom_double_le_succ a 3
  have h_double_le_succ : 2 * threshold_power a 4 ≤ threshold_power a 5 := binom_double_le_succ a 4
  have hR1 : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + threshold_power a 1) 0 := germ_monotonicity_germ_valuation_monotonicity 𝒢 hP (by omega) (by rw [tower_base_zero]; omega)
  have h_valuation_subring_4 : 𝒢.constrained_simplex 2 (L + threshold_power a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((field_ext_intro F 𝒢 a 2 (L + threshold_power a 1)).2.2.2.2.1 _ hR1 hb).2
  have valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + threshold_power a 1 + 1) 0 :=
    germ_monotonicity_germ_valuation_monotonicity 𝒢 hP (by omega) (by rw [tower_base_zero]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + threshold_power a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) valuation_compat
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (ht j)) (fun _ => h_valuation_subring_4)
    (fun O hO => ⟨0, valuation_of_unit_is_one_height_bound_roth_theorem O (inv_ne_zero corollary_Q)
      (by rw [inv_inv]; exact cone_witt_cond O hO)⟩) w N hw
  obtain ⟨hinv, kernel_nonzero⟩ := valuation_inv_eq_inv_val 𝒢.z hb.1 h_valuation_subring_4.1 corollary_Q
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => kernel_nonzero (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (bound_mono_dvd hl w (divisibility_monotone_height_bound_roth_theorem N
    (size_monotone_inductive_step_arithmetic (show L + threshold_power a 1 + 1 + threshold_power a 4 ≤ L + threshold_power a 5 by omega))))

private theorem option_equiv_pderiv_none {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem optionEquiv_eval2_aeval {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem log_height_bound_independent (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) (h_intro_ctx : germ_implicit_function) (h_l1_norm_height : polynomial_l1_norm_height)
    {G : ℕ → ℕ} (hR : parametrized_height_bounds.log_height_bounds_2 G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.constrained_simplex 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + threshold_power a 1 + threshold_power a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with h_def_3
  have h_a_le_l : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := binomial_coefficient_positivity a 1
  have h_cost_bound_4 : 2 * threshold_power a 1 ≤ threshold_power a 2 := binom_double_le_succ a 1
  have h_binom_double_le_2 : 2 * threshold_power a 2 ≤ threshold_power a 3 := binom_double_le_succ a 2
  have r_nonneg : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 := 𝒢.germ_monotone (by norm_num) hP
  have sigma_zero_result := (field_ext_intro F 𝒢 a 2 L).2.2.2.2.1 (σ 0) r_nonneg (hσ 0)
  have hr : ∀ l, 𝒢.constrained_simplex 2 (L + 1 + threshold_power a 1) (r l) := fun l => by
    have h := size_bound_mul 𝒢 (field_ext_intro F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (hσ l.succ)) sigma_zero_result.2
    simpa [h_def_3, div_eq_mul_inv] using h
  have valuation_compat_expansion : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + 1 + threshold_power a 1) 2 := germ_monotonicity_germ_valuation_monotonicity 𝒢 hP (by omega) (by omega)
  have valuation_conditions_2 : 𝒢.constrained_simplex 2 (L + 1 + threshold_power a 1) (𝒢.T i) :=
    𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (((field_ext_intro F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have homogeneous_poly_deriv_at_zero : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((h_intro_ctx F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (field_ext_intro F 𝒢 a 2 L).2.2.1 d
    have boolean_component_weight : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj boolean_component_weight) i
  obtain ⟨P, hPs, hPe, h_divides_2⟩ := (h_intro_ctx F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + threshold_power a 1) (𝒢.T i) valuation_compat_expansion hind hr
    valuation_conditions_2 homogeneous_poly_deriv_at_zero
  set g₀ := size (L + 1 + threshold_power a 1 + threshold_power a 2) with hg₀
  have hbdd : main_estimates_and_descent g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_4, -⟩ :=
    h_l1_norm_height (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with h_w_def_2
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have h_sum_elim_eq : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have bounded_integral_power_and_root : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [optionEquiv_eval2_aeval, ← h_sum_elim_eq]
    have h := (aeval_val_commutes 𝒢.z _ hmem P).2
    rw [hPe, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at h
    exact h.symm
  have h_deg : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply h_divides_2
    rw [h_sum_elim_eq, ← optionEquiv_eval2_aeval, option_equiv_pderiv_none, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := cubic_diophantine_bound_for_helper_fn (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (h_alg_independent_4 P hbdd) h_deg bounded_integral_power_and_root
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [h_w_def_2, h_def_3, Function.comp_apply, div_eq_mul_inv]
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (hσ l.succ).1 sigma_zero_result.2.1, (valuation_inv_eq_inv_val 𝒢.z (hσ 0).1 sigma_zero_result.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem size_arithmetic_inequality {a L n m k : ℕ} (h_a_le_l : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + threshold_power a 1 + threshold_power a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + threshold_power a 3) := by
  set M := L + 1 + threshold_power a 1 + threshold_power a 2 with matrix_def_proof
  have two_dvd_m : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) two_dvd_m
    unfold size
    rw [pow_succ]
    omega
  have hd_one_one : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have exp_nilpotent_intertiner : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) hd_one_one
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have main_implication_one_holds_number_theoretic_transfer : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left main_implication_one_holds_number_theoretic_transfer 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + threshold_power a 3 := by
    have h_cost_bound_4 : 2 * threshold_power a 1 ≤ threshold_power a 2 := binom_double_le_succ a 1
    have h_binom_double_le_2 : 2 * threshold_power a 2 ≤ threshold_power a 3 := binom_double_le_succ a 2
    have hc1 : 1000 ≤ threshold_power a 1 := by
      simp only [threshold_power, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have pow_succ_rewrite : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + threshold_power a 3) := size_monotone_inductive_step_arithmetic hM

private theorem real_inequality_chain_height_bound_roth_theorem {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have d_l_nonneg : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg d_l_nonneg (sub_nonneg.2 hm)]
  have h_s_q_le_eta : 0 ≤ s * Q := mul_nonneg hs hQ
  have aeval_homogeneous_scaling_span_integrality_transcendence : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have h_q_lt_two_pow : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) h_s_q_le_eta]
  have h_sqm_bound : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) h_s_q_le_eta]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg h_s_q_le_eta hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right h_q_lt_two_pow hd, mul_le_mul_of_nonneg_right h_sqm_bound hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem trivial_theorem_2 : germ_implication_f := by
  intro hl hF h_l1_norm_height hR field_ext_intro h_intro_ctx hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ integrality_from_condition ht hf hσ h_sigma_exists_2 hind cone_witt_cond c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : theory_with_continuous_lub F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (ev_join_meet_defect N (size (L + threshold_power a 5))) := fun w l =>
    norm_bound_composite hl field_ext_intro hT 𝒢 hP hs integrality_from_condition (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => cone_witt_cond (c w) O hO l) w N (hc w)
  have r_nonneg : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 := 𝒢.germ_monotone (by norm_num) hP
  have h_nonzero_eval : 𝒢.z.val (σ 0) ≠ 0 := ((field_ext_intro F 𝒢 a 2 L).2.2.2.2.1 (σ 0) r_nonneg (hσ 0)).1 h_sigma_exists_2
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((field_ext_intro F 𝒢 a 2 L).2.2.2.2.1 (f i) r_nonneg (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := bounded_height_framework.distance_completeness.germ_implication_f.log_height_bound_via_norms hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ h_nonzero_eval hβ hb
  have h_smul_collinear : parametrized_height_bounds.log_height_bounds_2 (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] := hR 0 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have hypothesis_name := fun i => log_height_bound_independent field_ext_intro h_intro_ctx h_l1_norm_height h_smul_collinear 𝒢 hP ha hσ h_sigma_exists_2 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + threshold_power a 1 + threshold_power a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := size_arithmetic_inequality (n := 𝒢.s) hP.2.1 hP.1 integrality_from_condition hk
  have h_cast_le_2 := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at h_cast_le_2
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (size (L + 1 + threshold_power a 1 + threshold_power a 2)) = Q at hypothesis_name h_cast_le_2
  clear hk hnum h_smul_collinear hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => hypothesis_name i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact real_inequality_chain_height_bound_roth_theorem hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_cast_le_2

end bounded_height_framework.V.height_bound_roth_theorem

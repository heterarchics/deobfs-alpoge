import Proofs.rational_approximation_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.FiniteDimAlgebraicClosure

noncomputable section

open Filter Topology Matrix ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.tangent_space_structure

theorem matrix_vector_norm_bound_matrix_norm_bounds_and_linear_maps {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def integer_matrix_to_complex {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem constraint_edge_eval {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : linear_map_preserves_reduction A s = integer_matrix_to_complex A *ᵥ s := rfl

theorem injective_matrix_lower_bound {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, linear_map_preserves_reduction G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖linear_map_preserves_reduction G E‖ := by
  classical
  let good_rank_condition : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have det_bound_divisibility : (good_rank_conditionᵀ * good_rank_condition).det ≠ 0 := by
    intro h0
    obtain ⟨v, ratio_le_sum_cross, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (good_rank_condition *ᵥ v) ⬝ᵥ (good_rank_condition *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply ratio_le_sum_cross
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (integer_matrix_to_complex G)ᵀ * integer_matrix_to_complex G with hH
  have h_diff_on_ball_6 : H.det = (((good_rank_conditionᵀ * good_rank_condition).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, integer_matrix_to_complex, good_rank_condition, Matrix.mul_apply]
  have moller_column_decomposition : 1 ≤ ‖H.det‖ := by
    rw [h_diff_on_ball_6, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs det_bound_divisibility
  have h_continuous_on_5 : ∀ k i, ‖integer_matrix_to_complex G k i‖ ≤ x := fun k i => by
    simpa [integer_matrix_to_complex, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have h_nonneg_13 : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, integer_matrix_to_complex G k i * integer_matrix_to_complex G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖integer_matrix_to_complex G k i * integer_matrix_to_complex G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (h_continuous_on_5 k i) (h_continuous_on_5 k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact h_nonneg_13 a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((integer_matrix_to_complex G)ᵀ *ᵥ linear_map_preserves_reduction G E) := by
    rw [constraint_edge_eval, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have box_power := matrix_vector_norm_bound_matrix_norm_bounds_and_linear_maps H.adjugate _ (by positivity) hadj ((integer_matrix_to_complex G)ᵀ *ᵥ linear_map_preserves_reduction G E)
  have box_scalar_multiple := matrix_vector_norm_bound_matrix_norm_bounds_and_linear_maps (integer_matrix_to_complex G)ᵀ x (by linarith) (fun i k => h_continuous_on_5 k i) (linear_map_preserves_reduction G E)
  rw [← e, norm_smul, Fintype.card_fin] at box_power
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) moller_column_decomposition
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖linear_map_preserves_reduction G E‖) :=
        box_power.trans (mul_le_mul_of_nonneg_left box_scalar_multiple (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem uniform_bound_via_rational_approximation (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, linear_map_preserves_reduction A (theta_linear_map κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖linear_map_preserves_reduction A (theta_linear_map κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have corollary_Q : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, linear_map_preserves_reduction G E = ((b : ℤ) : ℂ) • linear_map_preserves_reduction A (theta_linear_map κ' E) := by
    intro E
    funext a
    simp only [linear_map_preserves_reduction, G, theta_linear_map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := injective_matrix_lower_bound G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left corollary_Q)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem linear_projection_decomposition {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem scalar_mul_cancel_on_linear_map {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem real_inequality_scaling {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem L_le_size_L {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem implies_false {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism K 0)
    (circuit_decomposition_def : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : related_configurations T S circuit_decomposition_def False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => L_le_size_L (S m) (fun x => ‖theta_linear_map μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖theta_linear_map μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖theta_linear_map μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact real_inequality_scaling _ _ (hb m).1 ((hb m).2 x hx)
  · rw [scalar_mul_cancel_on_linear_map _ _ _ (hb m).1]
    simpa using h

theorem implies_true_2 {K : ℕ} {ι L infinite_place_coefficient_data : Type} [Fintype infinite_place_coefficient_data] (T : ℕ → ℝ) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (S : ultrafilter_limit_homomorphism K 0)
    (circuit_decomposition_def : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → infinite_place_coefficient_data → Fin K → ℤ)
    (hA : ∀ᶠ m in graded_data_structure, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, linear_map_preserves_reduction (A m) s = 0 → root_coefficient_relations (circuit_decomposition_def m) d ζ → root_coefficient_relations (circuit_decomposition_def m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖linear_map_preserves_reduction (A m) x.1‖ ≤ T m) : related_configurations T S circuit_decomposition_def True := by
  classical
  intro s' ℓ μ μ' κ κ' h_frobenius_defect_eq ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, linear_map_preserves_reduction (A m) (theta_linear_map κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := uniform_bound_via_rational_approximation infinite_place_coefficient_data κ'
    have h_cd_positive : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (theta_linear_map κ)‖ with hN
    have valuation_bound_submodule : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (theta_linear_map μ' x.1) (theta_linear_map μ' x'.1)]
        refine real_inequality_scaling _ _ (h_cd_positive m) ?_
        have analytic_approx_2 := hT.2 m
        have valuation_subring_integral : 0 ≤ T m := by linarith
        have index_three := hb (A m) (T m) analytic_approx_2 h2.1 h1 (theta_linear_map μ' x.1 - theta_linear_map μ' x'.1)
        have e : linear_map_preserves_reduction (A m) (theta_linear_map κ' (theta_linear_map μ' x.1 - theta_linear_map μ' x'.1)) = linear_map_preserves_reduction (A m) x.1 - linear_map_preserves_reduction (A m) x'.1 -
            integer_matrix_to_complex (A m) *ᵥ theta_linear_map κ (theta_linear_map μ x.1 - c0 - (theta_linear_map μ x'.1 - c0)) := by
          simp only [constraint_edge_eval, ← Matrix.mulVec_sub]
          congr 1
          have e1 := h_frobenius_defect_eq x.1
          have e2 := h_frobenius_defect_eq x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have box_power : ‖theta_linear_map μ x.1 - c0 - (theta_linear_map μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) valuation_subring_integral]
        have box_scalar_multiple : ‖theta_linear_map κ (theta_linear_map μ x.1 - c0 - (theta_linear_map μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (theta_linear_map κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left box_power valuation_bound_submodule)
        have card_le_two_pow_threshold := (matrix_vector_norm_bound_matrix_norm_bounds_and_linear_maps (integer_matrix_to_complex (A m)) (T m) valuation_subring_integral (fun k j => by
          simpa [integer_matrix_to_complex, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left box_scalar_multiple (by positivity))
        rw [Fintype.card_fin] at card_le_two_pow_threshold
        have complex_expression_le_bound : ‖linear_map_preserves_reduction (A m) (theta_linear_map κ' (theta_linear_map μ' x.1 - theta_linear_map μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) card_le_two_pow_threshold)
          nlinarith
        calc ‖theta_linear_map μ' x.1 - theta_linear_map μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              index_three.trans (mul_le_mul_of_nonneg_left complex_expression_le_bound (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [scalar_mul_cancel_on_linear_map _ _ _ (h_cd_positive m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_cd_positive m),
        mul_inv_cancel_left₀ (h_cd_positive m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, linear_map_preserves_reduction (A m) (theta_linear_map κ' E) = 0 → E = 0) →
        ∀ E, linear_map_preserves_reduction (A m) (theta_linear_map κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, linear_map_preserves_reduction (A m) (theta_linear_map κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, e2_intertwining⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := linear_projection_decomposition e e2_intertwining
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, constraint_edge_eval, Matrix.mulVec_smul, ← constraint_edge_eval, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => L_le_size_L (S m) (fun x => ‖B m (theta_linear_map μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (theta_linear_map μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (theta_linear_map μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact real_inequality_scaling _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [scalar_mul_cancel_on_linear_map _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem instance_matrix_norm_bounds_and_linear_maps : ideal_geometry_conjectures.multivariate_system_framework.iterated_height_bound_statement :=
  final_consequence_chain ideal_geometry_conjectures.GL.gl_separation_existence.local_stability_under_furstenberg_existence analytic_linear_factor_bounds.reduction_preserves_structure_result analytic_linear_factor_bounds.locality_transfer_result analytic_linear_factor_bounds.analytic_zeta_polynomial_dependence_holds
    analytic_polynomial_strata.no_analytic_curve_contradiction_holds analytic_polynomial_strata.pullback_descent_with_analytic_section_proved analytic_polynomial_strata.proves_main_prop analytic_linear_factor_bounds.pullback_polynomial_vanishing_result
    analytic_linear_factor_bounds.concentration_implies_locality_result analytic_polynomial_strata.gl_main_theorem_instance_1 analytic_polynomial_strata.gl_secondary_theorem

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (symmetric_positive_definite_imaginary : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev exp_half_product : cone_data_transcendence_cone_existence where
  K := K
  ι := ι
  L := L
  clifford_algebra_relations m d ζ := bezout_coprime_data F (a m) ζ ∧ root_coefficient_relations (R m) d ζ
  full_data_transcendence_bounded_freeness m d ζ := ζ ∈ symmetric_positive_definite_imaginary m ∧ (∃ p' ∈ symmetric_positive_definite_imaginary m, d = v m p') ∧ root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def substitute_coefficients_into_polynomial (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev galois_analytic_division_framework (d : ℕ → ι → ℤ) : cone_data_transcendence_cone_existence where
  K := K
  ι := Empty
  L := Empty
  clifford_algebra_relations m d' ζ := bezout_coprime_data F (a m) ζ ∧ root_coefficient_relations (substitute_coefficients_into_polynomial R d m) d' ζ
  full_data_transcendence_bounded_freeness m _ ζ := (exp_half_product F symmetric_positive_definite_imaginary v a R).full_data_transcendence_bounded_freeness m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem eval_substituted_iff_original (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    root_coefficient_relations (substitute_coefficients_into_polynomial R d m) d' ζ ↔ root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [substitute_coefficients_into_polynomial, analytic_linear_factor_bounds.eval_bind_one_composition]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (int_to_complex_embedding_multivariate_system_framework (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem rel_U_K_eq (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((exp_half_product F symmetric_positive_definite_imaginary v a R).R l m ζ) = 0) ↔ root_coefficient_relations (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [analytic_linear_factor_bounds.eval_bind_one_composition]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem index_type_constructor [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (h_hermite_cond : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (root_of_unity_map '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T)
    (total_coeff_degree : ∀ m l, (R m l).totalDegree ≤ δ)
    (existence_special_eigenvector : ∀ m, ∀ p ∈ symmetric_positive_definite_imaginary m, p ∈ 𝔉 ∧ bezout_coprime_data F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ symmetric_positive_definite_imaginary m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, linear_map_preserves_reduction A s = 0 → root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (v m p')) ζ → root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (v m p')) (ζ + s)) ∧
      ∀ p ∈ symmetric_positive_definite_imaginary m, root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (v m p')) p → ‖linear_map_preserves_reduction A p‖ ≤ T m)
    (S : ultrafilter_limit_homomorphism K 0) (g : gl_poly_matrix (exp_half_product F symmetric_positive_definite_imaginary v a R)) (hR : D.diophantine_sieve_existence (exp_half_product F symmetric_positive_definite_imaginary v a R) S g) (hB : growth_param_conditions T S) :
    False := by
  classical
  refine D.reduction_map_lift_addMonoidHom (exp_half_product F symmetric_positive_definite_imaginary v a R) T ⟨fun m d ζ h => (rel_U_K_eq F symmetric_positive_definite_imaginary v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (rel_U_K_eq F symmetric_positive_definite_imaginary v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', dual_basis_structure_galois_valuation_descent, h1, h2, h3, -⟩ := main_diophantine_approximation_theorem (exp_half_product F symmetric_positive_definite_imaginary v a R) T S g hT hB hM F a 𝔉 c R δ h_hermite_cond hF
      total_coeff_degree (fun _ _ _ => Iff.rfl) (holds_monotone hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(existence_special_eigenvector m _ h1).1, ⟨(existence_special_eigenvector m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (existence_special_eigenvector m _ hp').2.2) False (implies_false T S R) Pm δ' hd hP
    exact ⟨S', dual_basis_structure_galois_valuation_descent, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ symmetric_positive_definite_imaginary m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, linear_map_preserves_reduction A s = 0 → root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (d m)) ζ → root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (d m)) (ζ + s)) ∧
        ∀ p ∈ symmetric_positive_definite_imaginary m, root_coefficient_relations (R m) (int_to_complex_embedding_multivariate_system_framework (d m)) p → ‖linear_map_preserves_reduction A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ symmetric_positive_definite_imaginary m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine instance_matrix_norm_bounds_and_linear_maps (galois_analytic_division_framework F symmetric_positive_definite_imaginary v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ ideal_geometry_conjectures.transcendental_integrability.main_dichotomy_holds ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform.zero_set_finiteness_bound_algebraic_closure_finiteness
      ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.f_holds ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', dual_basis_structure_galois_valuation_descent, h1, h2, h3, h4⟩ := main_diophantine_approximation_theorem (galois_analytic_division_framework F symmetric_positive_definite_imaginary v a R d) T S g hT hB hM F a 𝔉 c
        (substitute_coefficients_into_polynomial R d) δ h_hermite_cond hF (fun m l => (analytic_linear_factor_bounds.bind_one_degree_bound_analytic_linear_factor_bounds _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (total_coeff_degree m l)) (fun _ _ _ => Iff.rfl) (holds_monotone hR fun m x h =>
          ⟨(existence_special_eigenvector m _ h.1.1).1, ⟨(existence_special_eigenvector m _ h.1.1).2.1, (eval_substituted_iff_original R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (implies_true_2 T hT S _ A (by
          filter_upwards [hR, analytic_polynomial_strata.eventually_nonempty_stratum hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (eval_substituted_iff_original R d m _ _).2 (a2 s ζ hs ((eval_substituted_iff_original R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', dual_basis_structure_galois_valuation_descent, h1, h2, h3.inj, h3.base, h3.analytic_factorization_3, h3.is_pull_family_cond, h3.eval_polarization, h3.gal_lift_eq_embedding,
        h3.zeta_emb_eq, h3.eg_injective, h3.h_gal_lift_eq_2, h3.laurent_exists, h3.coefficient_identity_for_G, h3.dist_eq_drop, h3.not_in_lambda, h3.w_bound_2,
        h3.h_eventually_equal, h4 trivial, h3.encode, h3.nsmul_kernel_card_eq⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (exp_half_product F symmetric_positive_definite_imaginary v a R).full_data_transcendence_bounded_freeness m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => int_to_complex_embedding_multivariate_system_framework (d m), ζ,
        analyticAt_const, box_scalar_multiple, card_le_two_pow_threshold, rfl, complex_expression_le_bound,
        bound_le_two_pow_threshold.mono fun s hs => ⟨hs.1, (eval_substituted_iff_original R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => int_to_complex_embedding_multivariate_system_framework (d m) e + 1)) h0
      simp at h1

end

end

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.FiniteDimAlgebraicClosure

namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework

theorem instance_analytic_germ_subspace : main_subspace_theorem_statement := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c h_hermite_cond hF ε hε
  classical
  by_contra kernel_nonzero
  have key := fun m : ℕ => not_exists.1 kernel_nonzero (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T symmetric_positive_definite_imaginary v a R analytic_approx_2 total_coeff_degree existence_special_eigenvector hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : ultrafilter_limit_homomorphism K 0 := fun m => (symmetric_positive_definite_imaginary m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine FiniteDimAlgebraicClosure.index_type_constructor F symmetric_positive_definite_imaginary v a R κ 𝔉 c δ h_hermite_cond hF T' ?_ total_coeff_degree
    (fun m p hp => ⟨(existence_special_eigenvector m p hp).1, (existence_special_eigenvector m p hp).2.1, fun e => ((existence_special_eigenvector m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (analytic_approx_2 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) graded_data_structure atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (existence_special_eigenvector m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [bounded_families_cusp_forms.eventually_one_le_m] with m hm
    have hcard : (S m).card = (symmetric_positive_definite_imaginary m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_one_le_t_pow : 1 ≤ T m ^ ε := Real.one_le_rpow (analytic_approx_2 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_one_le_t_pow
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (analytic_approx_2 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis

import Proofs.cone_bound_implication_chain
import Proofs.holomorphic_slice_convergence
import Proofs.harnack_inequality
import Proofs.norm_sq_scaling
import Proofs.complex_norm_continuity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_sqrt_norm_sq (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_sq_zero : squared_norm_sum_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation N) = 0 := by simp [squared_norm_sum_main_multivariable_approximation]

private lemma energy_nonneg_cone_bound_implication_chain (X : ℂ → complex_vector_main_multivariable_approximation N) : 0 ≤ winding_number_integral X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling _) (norm_sq_nonneg_norm_sq_properties_and_scaling _)

private lemma pairing_scalar_invariance (hG : weight_bound_properties) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) (V : complex_vector_main_multivariable_approximation N) {c : ℂ} (hc : c ≠ 0) :
    normalized_schur_complement (c • y) (c • V) = normalized_schur_complement y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_scalar_mul {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section kahler_pair
variable (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)

private lemma holomorphic_scalar_mul (hP : regularity_conditions) {x : complex_vector_main_multivariable_approximation N} {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : C.valid_params_structure x X)
    {c : ℂ} (hc : c ≠ 0) : C.valid_params_structure x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have kernel_nonzero : squared_norm_sum_main_multivariable_approximation (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have norm_inv_two_complex_le_one : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_scalar_mul hd c hz, norm_sq_smul_norm_sq_properties_and_scaling]
  field_simp

private lemma energy_scalar_invariance {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : C.toPair.local_chart_compatibility X) {c : ℂ} (hc : c ≠ 0) :
    winding_number_integral (fun z => c • X z) = winding_number_integral X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have kernel_nonzero : squared_norm_sum_main_multivariable_approximation (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have norm_inv_two_complex_le_one : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_scalar_mul hX.1 c hz, norm_sq_smul_norm_sq_properties_and_scaling]
  field_simp

private lemma integral_scale_invariant (hF : differential_operator_axiom_holds) (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : C.toPair.local_chart_compatibility X)
    {c : ℂ} (hc : c ≠ 0) : C.weighted_log_integral δ φ (fun z => c • X z) = C.weighted_log_integral δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_scalar_mul hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma scalar_invariance_cone_bound_implication_chain (hG : weight_bound_properties) (hF : differential_operator_axiom_holds) (hφ : smooth_scale_invariant φ) (ε : ℝ) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : C.toPair.local_chart_compatibility X) {c : ℂ} (hc : c ≠ 0) : C.modified_energy_functional δ φ ε (fun z => c • X z) = C.modified_energy_functional δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [kahler_pair.modified_energy_functional, integral_scale_invariant C δ φ hF hφ hX hc, energy_scalar_invariance C hX hc, deriv_scalar_mul hX.1 c h0,
    pairing_scalar_invariance hG (hX.2 0 h0).1.1 _ hc]

private lemma constant_map_holomorphic {x : complex_vector_main_multivariable_approximation N} (hx : x ∈ C.nondegenerate_locus) : C.valid_params_structure x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [squared_norm_sum_main_multivariable_approximation]⟩

private lemma constant_zero_cone_bound_implication_chain (hF : differential_operator_axiom_holds) (hφ : smooth_scale_invariant φ) (ε : ℝ) {x : complex_vector_main_multivariable_approximation N} (hx : x ∈ C.cone_set) :
    C.modified_energy_functional δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have group_convolution_form : C.submodule_x δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [product_upper_set]
  simp [kahler_pair.modified_energy_functional, kahler_pair.weighted_log_integral, winding_number_integral, normalized_schur_complement, squared_norm_sum_main_multivariable_approximation, group_convolution_form]

private lemma pairing_bound_by_D (hG : weight_bound_properties) (hP : regularity_conditions) {x : complex_vector_main_multivariable_approximation N} {D : ℝ} (h_intro_var2 : C.toPair.derivative_bound x D)
    {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : C.valid_params_structure x X) : normalized_schur_complement (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_log_height_nonneg_3 : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h_log_height_nonneg_3 hc
  have hdisc : C.toPair.local_chart_compatibility fun z => c⁻¹ • X z := (holomorphic_scalar_mul C hP hX (inv_ne_zero hc0)).1
  have h := h_intro_var2 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_scalar_mul hd.1 _ h0] at h
  have he : normalized_schur_complement (X 0) (deriv X 0) = normalized_schur_complement x (c⁻¹ • deriv X 0) := by
    rw [← pairing_scalar_invariance hG h_log_height_nonneg_3 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end kahler_pair

section kahler_pair
variable (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)

private lemma numeric_inequality_p_fourth_root (hG : weight_bound_properties) (hP : regularity_conditions) {x : complex_vector_main_multivariable_approximation N} {D A ε : ℝ} (h_intro_var2 : C.toPair.derivative_bound x D)
    (hA : ∀ X, C.valid_params_structure x X → -A ≤ C.weighted_log_integral δ φ X) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : C.valid_params_structure x X) :
    C.modified_energy_functional δ φ ε X ≤ D + A - ε * winding_number_integral X := by
  have h1 := pairing_bound_by_D C hG hP h_intro_var2 hX
  have h2 := hA X hX
  simp only [kahler_pair.modified_energy_functional]
  linarith

private lemma existence_of_function (hH : cauchy_integral_torus) (hG : weight_bound_properties) (hP : regularity_conditions) (hF : differential_operator_axiom_holds)
    (hE : derivative_norm_integral_bound) (hD : scaling_log_bound) (h_h_le_u : limit_closure_of_admissible) (hφ : smooth_scale_invariant φ) {x : complex_vector_main_multivariable_approximation N} {D A : ℝ} (hx : x ∈ C.nondegenerate_locus)
    (h_intro_var2 : C.toPair.derivative_bound x D) (hA : ∀ X, C.valid_params_structure x X → -A ≤ C.weighted_log_integral δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.minimizer_condition δ φ ε x X := by
  set S := {g | ∃ X, C.valid_params_structure x X ∧ C.modified_energy_functional δ φ ε X = g} with hS
  have kernel_nonzero : S.Nonempty := ⟨_, fun _ => x, constant_map_holomorphic C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := numeric_inequality_p_fourth_root C δ φ (ε := ε) hG hP h_intro_var2 hA hX
    nlinarith [energy_nonneg_cone_bound_implication_chain X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.valid_params_structure x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.modified_energy_functional δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup kernel_nonzero (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, holomorphic_scalar_mul C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [scalar_invariance_cone_bound_implication_chain C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X h_analytic_at_2 h_log_height_nonneg_3 indep_transfer_2 using hseq
  set L := (D + A - M + 1) / ε with hL
  have h_etale_field : ∀ k, winding_number_integral (X k) ≤ L := by
    intro k
    have h1 := numeric_inequality_p_fourth_root C δ φ (ε := ε) hG hP h_intro_var2 hA (h_analytic_at_2 k)
    have h2 := indep_transfer_2 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < squared_norm_sum_main_multivariable_approximation x := by
    rcases (norm_sq_nonneg_norm_sq_properties_and_scaling x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * squared_norm_sum_main_multivariable_approximation x ≤ squared_norm_sum_main_multivariable_approximation (X k z) ∧ squared_norm_sum_main_multivariable_approximation (X k z) ≤ Real.exp κ * squared_norm_sum_main_multivariable_approximation x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := harnack_inequality.harnack_inequality_for_nonvanishing (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (h_analytic_at_2 k).1.1 (fun z hz => ((h_analytic_at_2 k).1.2 z hz).1.1) (h_analytic_at_2 k).2.2 (h_etale_field k) z hz
    rwa [h_log_height_nonneg_3 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure r hr
    exact ⟨Real.sqrt (Real.exp κ * squared_norm_sum_main_multivariable_approximation x), fun k z hz =>
      (norm_le_sqrt_norm_sq _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, h_diff_at_7, hconv⟩ :=
    holomorphic_slice_evaluation.locally_uniform_subsequence_convergence hH X (fun k => (h_analytic_at_2 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_second_6 : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz h_extra_hyp_2
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure ‖z‖ (by simpa using hz)
    have analytic_at_squared_norm : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by unfold squared_norm_sum_main_multivariable_approximation; fun_prop
    have ideal_restriction_norm_bound : Real.exp (-κ) * squared_norm_sum_main_multivariable_approximation x ≤ squared_norm_sum_main_multivariable_approximation (Y z) :=
      ge_of_tendsto ((analytic_at_squared_norm.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [h_extra_hyp_2, norm_sq_zero] at ideal_restriction_norm_bound
    have : 0 < Real.exp (-κ) * squared_norm_sum_main_multivariable_approximation x := by positivity
    linarith
  have log_height_nonneg_5 : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [h_log_height_nonneg_3] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have map_into_cone : C.toPair.local_chart_compatibility Y :=
    h_h_le_u N n C.toPair (fun k => X (σ k)) Y (fun k => (h_analytic_at_2 (σ k)).1) hconv h_second_6 (log_height_nonneg_5 ▸ hx)
  obtain ⟨h_decomp_10, delta_neighborhood⟩ := squared_norm_and_schur_complement.main_convergence_and_limit_bound hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => h_analytic_at_2 (σ k)) (fun k => h_log_height_nonneg_3 (σ k)) (fun k => h_etale_field (σ k)) Y map_into_cone hconv
  have h_defect_bound : M ≤ C.modified_energy_functional δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, h_log_le_sub_one_2⟩ := ((delta_neighborhood (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := indep_transfer_2 (σ k)
    have h_sigma_lower_bound_2 : (K : ℝ) ≤ σ k := by exact_mod_cast h_log_le_sub_one_2.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, h_decomp_10, fun Z morphism_evaluation_at_points => (le_csSup hbdd ⟨Z, morphism_evaluation_at_points, rfl⟩).trans h_defect_bound⟩

end kahler_pair

theorem main_theorem_cone_bound_implication_chain_3 : prop_g_main_multivariable_approximation := by
  intro hH hG _ hE hP hF hD hT h_h_le_u N n C δ φ x D hφ hx h_intro_var2 h_log_le_2 η hη
  obtain ⟨A, hA⟩ :=
    norm_sq_properties_and_scaling.functional_bounded_below hG hP hF hD hT C δ φ hφ x h_log_le_2
  have group_morphism_eq_of_hom_eq : ∀ ε : ℝ, 0 < ε → ∃ X, C.minimizer_condition δ φ ε x X := fun ε hε =>
    existence_of_function C δ φ hH hG hP hF hE hD h_h_le_u hφ hx h_intro_var2 hA hε
  choose! st_decompose hXe using group_morphism_eq_of_hom_eq
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with e_def
  have he : ∀ k, 0 < e k := fun k => by positivity
  have h_e_succ : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [e_def, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.modified_energy_functional δ φ (e k) (st_decompose (e k)) with a_norm_sq
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (constant_map_holomorphic C hx)
    rwa [constant_zero_cone_bound_implication_chain C δ φ hF hφ _ hx.1] at this
  have h_a_le_d : ∀ k, a k ≤ D + A := fun k => by
    have := numeric_inequality_p_fourth_root C δ φ (ε := e k) hG hP h_intro_var2 hA (hXe (e k) (he k)).1
    nlinarith [energy_nonneg_cone_bound_implication_chain (st_decompose (e k)), he k]
  have reduce_polynomial_identity_to_S : ∀ k, a k + e k / 2 * winding_number_integral (st_decompose (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [a_norm_sq, kahler_pair.modified_energy_functional, h_e_succ] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have size_bound_2 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [size_bound_2 m, h_a_le_d m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have h_div_le : e k ≤ η / 2 := by
    simp only [e_def]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, st_decompose (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := reduce_polynomial_identity_to_S k
    nlinarith
  · have h1 := pairing_bound_by_D C hG hP h_intro_var2 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (energy_nonneg_cone_bound_implication_chain (st_decompose (e k)))
    simp only [a_norm_sq, kahler_pair.modified_energy_functional] at h2
    linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

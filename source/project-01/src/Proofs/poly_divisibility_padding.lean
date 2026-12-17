module
public import Proofs.integral_element_degree
public import Proofs.mv_poly_coeff_bounds
public import Proofs.height_radical_membership_lift
public import Proofs.simultaneous_vanishing_lift_2
public import Proofs.weighted_vanishing_lift
public import Proofs.etale_localization_transfer
public import Proofs.weighted_homogeneous_radical
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions a P) (hab : a ≤ b) :
    bounded_height_number_field_conditions b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv a q)
    (hab : a ≤ b) : bounded_univariate_poly_of_mv b q :=
  ⟨h.1.trans hab, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hab⟩

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (b : ℕ) : bounded_height_number_field_conditions b (0 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_conditions]

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : bounded_height_number_field_conditions b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem good_sequence_injective_embedding {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : bounded_sized_family s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : bounded_sized_family S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hsS, hz⟩

private def pad_prefix {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem pad_to_length_preserves_property {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (pad_prefix f m j) := by
  unfold pad_prefix
  split_ifs
  exacts [hf _, h0]

private theorem pad_to_length_range_subset {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (pad_prefix f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [pad_prefix]⟩

private theorem pad_to_length_span_ideal_eq {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (pad_prefix f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact pad_to_length_preserves_property (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (pad_to_length_range_subset f hnm)

private theorem factorial_smul_ideal_monotone {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem product_divides_factorial {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem main_result_conditional_approximation_cone_lift : lift_preserves_simultaneous_vanishing_lift_3 := by
  intro G G' hL hT h_intro_43 g M s P cone_satisfaction_2 hP
  have hG : good_basis_data G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := cone_satisfaction_2.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have h_extra_hypothesis_5 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have h_last_component_15 : card (derivation_rank_kernel_structure g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, h_lift_preserves_pair, hn₂⟩ := h_intro_43 g M s P cone_satisfaction_2 hP
  obtain ⟨c, hc, hcs, W, h_scaled_weight, hW, D, h_derivative_extension, hD⟩ := frame_polynomial_existence hG hT hP cone_satisfaction_2
  obtain ⟨r, ch, hr, h_linear_le_tower, obtain_cover_2, hch, h_pred_trace_4, h_nonvanishing_cover, k₁, k₂, hk₁, hk₂⟩ :=
    weighted_homogeneous_polynomial_decomposition P n₂ h_lift_preserves_pair.2.1 h_lift_preserves_pair.2.2.2.1 hn₂ σ₀ h_lift_preserves_pair.1 h_lift_preserves_pair.2.2.1
  obtain ⟨f₀, hf₀, hf_vanishing, h_lift_vanishing⟩ := main_existence_theorem_simultaneous_vanishing_lift_2 hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.two_pow_le_V_pow (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.valuation_mul_mono h2g h2g
  have implication_chain_17 : card (derivation_rank_kernel_structure g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.valuation_mul_mono h2g h2g
  have ht : card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.two_pow_q_le_C (hG.up (i := 0) h_last_component_15 (by norm_num)) implication_chain_17
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.iterate_G_ge_b 1 s)
  have h_q_6 : G s + 1 ≤ G^[3] s := hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) le_rfl h1) (by norm_num)
  have h_bound_sum_2 : 4 ^ g + card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) * (G s + 1) ≤ G^[5] s :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h4 (by norm_num)) (hG.valuation_mul_mono ht h_q_6)
  set B := G^[5] s with b_def
  have hsB : s ≤ B := hG.iterate_G_ge_b 5 s
  have h2B : G^[2] s ≤ B := hG.lift_iterate_monotone (by norm_num) le_rfl
  have coeff_sum_bounded : ∀ f, bounded_height_number_field_conditions B (W f) := fun f => poly_degree_monotone_algebraic_independence_bounding (h_scaled_weight f).2 h2B
  have h_intro_var2 : ∀ E, bounded_height_number_field_conditions B (D E) := fun E => poly_degree_monotone_algebraic_independence_bounding (h_derivative_extension E).2 h2B
  have bounded_height_4 : ∀ k, bounded_height_number_field_conditions B (ch k) := fun k => poly_degree_monotone_algebraic_independence_bounding (h_linear_le_tower k) h_bound_sum_2
  set f := pad_prefix f₀ B with hf_def
  have hf : ∀ j, f j ∈ P.invariant_subspace_under_lie_action ∧ bounded_height_number_field_conditions B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.action_2 e :=
    pad_to_length_preserves_property (p := fun F => F ∈ P.invariant_subspace_under_lie_action ∧ bounded_height_number_field_conditions B F ∧ ∃ e, F.IsWeightedHomogeneous P.action_2 e)
      ⟨Ideal.zero_mem _, coeff_bound_zero_coefficient_bound_shift B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, poly_degree_monotone_algebraic_independence_bounding (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have h_t_mem_invariant : ∀ F ∈ P.invariant_subspace_under_lie_action, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [hf_def, pad_to_length_span_ideal_eq f₀ h2B]
    exact factorial_smul_ideal_monotone h2B (hf_vanishing F hF)
  obtain ⟨N₁, hN₁, n_bound_2, delta_bound_hypothesis⟩ :=
    main_existence_factorial_radical hG hT hP hsB cone_satisfaction_2 hc W hW coeff_sum_bounded D hD h_intro_var2 ch hch bounded_height_4
  obtain ⟨Nf, nf_exists, h_nf_property, last_component_3⟩ := main_prime_specialization_existence hG hT hP hsB cone_satisfaction_2 h_lift_preserves_pair hc W hW coeff_sum_bounded D hD h_intro_var2 ch hch
    bounded_height_4 k₁ k₂ hk₁ hk₂ (obtain_cover_2 k₁) (obtain_cover_2 k₂)
  have h_iterate_eq : G^[7] B = G^[12] s := by rw [b_def, ← Function.iterate_add_apply]
  have h_fact_dvd : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have analytic_bound : G^[3] (G^[7] B) ≤ G' s := by
    rw [h_iterate_eq, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, fin2_decompose, eqn, Δ, hm, h_separation_6, h_is_homogeneous_3, h_det_formula, h_deformation, hcd, teichmuller_eqn, flat_graded_quotient⟩ :=
    main_result_simultaneous_vanishing_lift hG hT hP hsB le_rfl analytic_bound cone_satisfaction_2 f hf h_t_mem_invariant hc W hW coeff_sum_bounded D hD h_intro_var2 ch hch bounded_height_4
      (fun f => (h_scaled_weight f).1) (fun E => (h_derivative_extension E).1) obtain_cover_2
  have het := etale_localization_multivariate hG hT hP hsB cone_satisfaction_2 hc W hW coeff_sum_bounded D hD h_intro_var2 ch hch bounded_height_4
    (fun f => (h_scaled_weight f).1) (fun E => (h_derivative_extension E).1) obtain_cover_2 (G^[7] B)! h_fact_dvd
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have h_iter_le : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have coeff_map_2 : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [h_iterate_eq]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl
    have one_minus_s_sq : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le one_minus_s_sq (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.valuation_mul_mono (hG.thousand_le_double_iterate s |>.trans' (by norm_num))
      (hG.up (hG.two_pow_q_le_C (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : main_data_structure_simultaneous_vanishing_lift P :=
    { c := c, quadratic_constant_positive := hc, W := W, is_weighted_homogeneous_2 := fun f => (h_scaled_weight f).1, w_aeval_eq := hW,
      D := D, is_weighted_homogeneous := fun E => (h_derivative_extension E).1, aeval_eq_c_mul_det := hD,
      r := r, ch := ch, weighted_homog := obtain_cover_2, height_function := hch, h_aeval_nonzero_5 := h_pred_trace_4, prod_pow_units_mem_subgroup := h_nonvanishing_cover,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, fin2_decompose := fin2_decompose, eqn := eqn, Δ := Δ, in_ring := h_separation_6, weighted_homogeneous := h_is_homogeneous_3, det_divides_delta := h_det_formula,
      span := h_deformation, nonvanishing_cond := hcd, radical_membership := teichmuller_eqn, etale := het,
      N₁ := N₁, n1_pos := hN₁, orthogonal_complement_in_submodule_mem_iff := delta_bound_hypothesis, Nf := Nf, nf_pos := nf_exists, fibre := last_component_3 }
  have hd : d.conditions (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) hs h_extra_hypothesis_5) (by norm_num)
    · have heq : (Sum.elim (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) (global_target_map g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) (algebra_map_coefficient M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact good_sequence_injective_embedding hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact product_divides_factorial dvd_rfl (n_bound_2.trans h_fact_dvd) (h_nf_property.trans h_fact_dvd) coeff_map_2
    · exact ⟨fun f => poly_degree_monotone_algebraic_independence_bounding (h_scaled_weight f).2 h_iter_le, fun E => poly_degree_monotone_algebraic_independence_bounding (h_derivative_extension E).2 h_iter_le,
        fun k => poly_degree_monotone_algebraic_independence_bounding (h_linear_le_tower k) (h_bound_sum_2.trans (hL.le (i := 5) le_rfl (by norm_num))),
        coeff_bound_variable_coefficient_bound_shift (le_trans (by omega) hsS) _⟩
    · refine ⟨pad_prefix f (G' s), pad_to_length_preserves_property (p := fun F => F ∈ P.invariant_subspace_under_lie_action ∧ bounded_height_number_field_conditions (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.action_2 e)
          ⟨Ideal.zero_mem _, coeff_bound_zero_coefficient_bound_shift _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, poly_degree_monotone_algebraic_independence_bounding (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [pad_to_length_span_ideal_eq f hBS]
        exact factorial_smul_ideal_monotone hBS (h_t_mem_invariant F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := h_lift_vanishing y
        refine ⟨q, hq, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 hqb h_iter_le, ?_⟩
        rw [pad_to_length_span_ideal_eq f hBS, hf_def, pad_to_length_span_ideal_eq f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨opaque_X_property_from_group_data, n, Δ', hn, hΔ, hb, det_bound_divisibility, homogeneous_submodule_as_span⟩ := flat_graded_quotient α
        exact ⟨fun i => pad_to_length_range_subset f hBS (opaque_X_property_from_group_data i), n, Δ', hn, hΔ, hb, det_bound_divisibility,
          pad_to_length_preserves_property (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) homogeneous_submodule_as_span⟩
  exact main_data_structure_simultaneous_vanishing_lift.bounded_data_implies_existence d hd cone_satisfaction_2

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

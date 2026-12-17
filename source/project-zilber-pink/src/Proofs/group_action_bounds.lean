import Proofs.automorphic_forms_symplectic

set_option autoImplicit false

noncomputable section
namespace automorphic_forms.automorphic_form_factorization
open Matrix Complex
open matrix_quadratic_form_bounds hiding modular_form_structure eval_family_on_support
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (separating_model_data g M))} {f : triplet_structure g → ℂ}

structure good_element_structure_graded_factorization_step : Prop where
  l1 : inverse_sq_list
  choice_q_H_pi_bound : symplectic_action_axiom
  lie_algebra_decomp : axiom_dimension_formula
  existence_bound_nat_param : group_element_matrix_bound
  e7_weight_finset : integral_closure_valuation_2
  a2 : differential_order
  st : power_existence_for_subgroups
  twist_map : axiom_finite_level_set
  ac : galois_height_theory

theorem action_composition_group_action_height_bounds_2 (choice_q_H_pi_bound : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := choice_q_H_pi_bound g
  rw [a1, a1, a1, ← ((a_le_t_minus_invR_times_J_with_Q _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem action_inv_right (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ h, inv_mul_cancel, (choice_q_H_pi_bound g).1]
  refine Eq.trans ?_ ((choice_q_H_pi_bound g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem action_preserves_set_and_transforms_cocycle (ac : galois_height_theory) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance γ.1 τ ∈ symm_implies g ∧
    cast_to_complex (multiplicative_action_instance γ.1 τ) = delta_to_real_matrix γ * cast_to_complex τ * (delta_to_real_matrix γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((multiplicative_action_instance γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := ac g
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := (a_le_t_minus_invR_times_J_with_Q _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at bound_iterated k_leq_R_bound card_le_two_pow_T
  rw [(a1 γ τ).2] at card_le_two_pow_T
  exact ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩

theorem matrix_product_trace_bound {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem exponential_polynomial_bounded {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem entry_and_determinant_bounds (existence_bound_nat_param : group_element_matrix_bound) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : triplet_structure g, hermite_reduction_conditions c ρ → 0 ≤ sum_of_diagonal_imaginary_parts ρ ∧
    (∀ p q, |cast_to_complex ρ p q| ≤ B * (1 + sum_of_diagonal_imaginary_parts ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + sum_of_diagonal_imaginary_parts ρ) ^ g := by
  obtain ⟨c', h', h⟩ := existence_bound_nat_param g c hc
  have i_two_ge_one := inv_pos.2 hc
  have inv_gamma_mul_eq_one := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have y0_in_domain_X : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ sum_of_diagonal_imaginary_parts ρ := Finset.sum_nonneg fun i _ => y0_in_domain_X i
  have bound_iterated : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + sum_of_diagonal_imaginary_parts ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ sum_of_diagonal_imaginary_parts ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => y0_in_domain_X i) (Finset.mem_univ p)]
  have k_leq_R_bound : ∀ p q, |(cast_to_complex ρ + multiplicative_map_preserves_nilpotent (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have card_le_two_pow_T : |multiplicative_map_preserves_nilpotent (ρ.map im) p q| ≤ c⁻¹ * (1 + sum_of_diagonal_imaginary_parts ρ) := by
      have : 0 ≤ c⁻¹ * (1 + sum_of_diagonal_imaginary_parts ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [multiplicative_map_preserves_nilpotent, bound_iterated, this]
    have block_matrix_assembly := abs_sub ((cast_to_complex ρ + multiplicative_map_preserves_nilpotent (ρ.map im)) p q) (multiplicative_map_preserves_nilpotent (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at block_matrix_assembly
    nlinarith [k_leq_R_bound p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [cast_to_complex, multiplicative_map_preserves_nilpotent] using k_leq_R_bound (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) bound_iterated
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem norm_determinant_invariance_under_action (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (γ : G) {τ : triplet_structure g} (t : τ ∈ h_omega_set 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.teichm_ller_lift γ τ t, norm_mul, norm_pow]
  ring

theorem polynomial_growth_bound_of_function (H : good_element_structure_graded_factorization_step) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯) (hf : modular_form_structure 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ h_omega_set 𝔥, ∀ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + sum_of_diagonal_imaginary_parts (multiplicative_action_instance γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, one_le_y_x, y2⟩ := S.exists_decomposition.ne
  obtain ⟨n1, shift_two, -⟩ := (H.lie_algebra_decomp g τ₀).2.1 𝔥 ⟨t₀, S.exists_decomposition.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ one_le_y_x⟩
  have fin := H.twist_map g c 𝔥 τ₀ hc n1
  rw [← shift_two] at fin
  haveI := (H.a2 g M 𝒯 S.compatible_structure_canonical_family).2.2.1
  obtain ⟨C, n, hC⟩ := hf.grow_function
  obtain ⟨B, e_base_sequence, hB⟩ := entry_and_determinant_bounds (g := g) H.existence_bound_nat_param hc
  choose K K0 hK using fun γ : multiplicative_submultiplicative g => matrix_product_trace_bound (delta_to_real_matrix γ⁻¹) (delta_to_real_matrix γ⁻¹)⁻¹
  let φ : multiplicative_submultiplicative g → Set (triplet_structure g) × (multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) := fun γ => (multiplicative_action_instance γ.1 '' h_omega_set 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : multiplicative_action_instance γ.1 τ ∈ multiplicative_action_instance β.1 '' h_omega_set 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have g_inverse_lipschitz : multiplicative_action_instance β⁻¹.1 (multiplicative_action_instance γ.1 τ) = σ := by rw [← e, action_inv_right H.choice_q_H_pi_bound β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [action_composition_group_action_height_bounds_2 H.choice_q_H_pi_bound _ _ t.1, g_inverse_lipschitz])
  have eventually_property_c_at_top : a γ' τ = σ := by rw [(x τ t).1, action_composition_group_action_height_bounds_2 H.choice_q_H_pi_bound _ _ t.1, g_inverse_lipschitz]
  obtain ⟨t0, bound_iterated, -⟩ := hB _ r
  have k_leq_R_bound := hK β _ _ bound_iterated
  rw [← (action_preserves_set_and_transforms_cocycle H.ac β⁻¹ r.1).2.1, g_inverse_lipschitz] at k_leq_R_bound
  have index_three : 0 ≤ ((cast_to_complex σ)ᵀ * cast_to_complex σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (cast_to_complex σ q p)
  rw [← norm_determinant_invariance_under_action S.exists_decomposition γ' t, ← hf.inv γ' m τ t, eventually_property_c_at_top, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + sum_of_diagonal_imaginary_parts (multiplicative_action_instance γ.1 τ))))]

theorem sequence_selector_def (H : good_element_structure_graded_factorization_step) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯) (hf : modular_form_structure 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ h_omega_set 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖rational_theta_series M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖Z_F_family M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖rational_theta_series M τ‖ ^ 4 ^ g) ∧
      ‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.compatible_structure_canonical_family
  obtain ⟨C, n, C0, hC⟩ := polynomial_growth_bound_of_function H S hf hc
  obtain ⟨B, e_base_sequence, hB⟩ := entry_and_determinant_bounds (g := g) H.existence_bound_nat_param hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have two_pow_le_ack_three : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.e7_weight_finset g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, bound_iterated, k_leq_R_bound⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have h_finrank_nonneg_2 : 0 < ((multiplicative_action_instance γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det = ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ ^ 4 * ((multiplicative_action_instance γ.1 τ).map im).det := by
    rw [← (action_preserves_set_and_transforms_cocycle H.ac γ t.1).2.2, pow_mul ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.compatible_structure_canonical_family).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) bound_iterated)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, monomial_to_poly⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := monomial_to_poly τ t.1
    have integer_matrix_one : ∀ i, ‖rational_theta_series M (multiplicative_action_instance γ.1 τ) (π i)‖ = ‖s‖ * ‖rational_theta_series M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have total_scale := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, integer_matrix_one, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at total_scale
    have power_p_minus_one_in_closure : δ ≤ ‖s‖ * ‖rational_theta_series M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (integer_matrix_one i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [Z_F_family, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le power_p_minus_one_in_closure _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (total_scale.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) k_leq_R_bound h_finrank_nonneg_2.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem product_polynomial_homogeneous (l : filtration_pair g M 𝒯) {T : Finset (separating_model_data g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (separating_model_data g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem hypothesis_bundle_instantiation (H : good_element_structure_graded_factorization_step) : automorphic_form_factorization := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.compatible_structure_canonical_family
  obtain ⟨-, -, -, nz, -, -, -, ratio_sequence⟩ := H.a2 g M 𝒯 S.compatible_structure_canonical_family
  have ch : bounded_homogeneous_function_structure M (4 ^ g) (Z_F_family M T) := by
    convert ratio_sequence _ _ (product_polynomial_homogeneous S.compatible_structure_canonical_family hT) using 1
    funext τ
    simp [Z_F_family]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.jet_implies.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.compatible_structure_canonical_family
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have g_inverse_lipschitz : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, g_inverse_lipschitz]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := sequence_selector_def H S hf
    obtain ⟨K, hK⟩ := exponential_polynomial_bounded δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end automorphic_forms.automorphic_form_factorization

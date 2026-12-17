import Proofs.quadratic_form_bounded_approx
import Proofs.polynomial_growth_subring
import Proofs.group_action_bounds
import Proofs.symplectic_tau_action
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action
import Proofs.homogeneous_norm_relation
import Proofs.quadratic_form_bounds_6
import Proofs.symplectic_quadratic_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B
open Matrix Complex almost_complex_lattice_automorphic MvPolynomial
open matrix_quadratic_form_bounds (triplet_structure separating_model_data symm_implies rational_theta_series lift_matrix_invariance filtration_pair Z_F_family den period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma index_type_option_holds)
open automorphic_forms.automorphic_form_factorization (action_preserves_set_and_transforms_cocycle entry_and_determinant_bounds exponential_polynomial_bounded product_polynomial_homogeneous)
open matrix_determinant_diophantine_approximation (section_retraction_structure theta_transformation_determinant_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up)
variable {g M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem sequence_selector_def (l : filtration_pair g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ symm_implies g,
    1 ≤ C₁ * (‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖Z_F_family M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖rational_theta_series M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, e_base_sequence, hB⟩ := entry_and_determinant_bounds (g := g) matrix_quadratic_form_bounds.root_counting_bound_unconditional hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (matrix_quadratic_form_bounds.main_finiteness_implies_coordinate_dependence_bound g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, bound_iterated, k_leq_R_bound⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det = ‖rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ)‖ ^ 4 * ((matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ).map im).det := by
    rw [← (action_preserves_set_and_transforms_cocycle (automorphic_forms.group_action_on_matroid.rational_conjugation_uniqueness period_domain_axiom_holds_matrix_quadratic_form_bounds) γ t).2.2, pow_mul ‖rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ)‖ 2 2, (index_type_option_holds g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) bound_iterated)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) k_leq_R_bound r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, monomial_to_poly⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := monomial_to_poly τ t
    have integer_matrix_one : ∀ i, ‖rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) (π i)‖ = ‖s‖ * ‖rational_theta_series M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have total_scale := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, integer_matrix_one, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at total_scale
    have power_p_minus_one_in_closure : δ ≤ ‖s‖ * ‖rational_theta_series M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (integer_matrix_one i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [Z_F_family, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le power_p_minus_one_in_closure _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (total_scale.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem uniform_norm_bound_on_set (l : filtration_pair g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (separating_model_data g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ symm_implies g, ‖eval (rational_theta_series M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, two_pow_le_ack_three, δ0, s⟩ := sequence_selector_def l
  obtain ⟨C, hC⟩ := ((index_type_option_holds g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := exponential_polynomial_bounded δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (rational_theta_series M τ) (∏ i ∈ T, X i) = Z_F_family M T τ by simp [Z_F_family], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖rational_theta_series M τ‖ ^ 4 ^ g * (C * ‖rational_theta_series M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : data_bundle_almost_complex_lattice_automorphic} {τ : vec_2 D.n ℝ → triplet_structure g} {p b : ℕ} {𝒥 : vec_2 D.n ℝ → ℂ} (coefficient_true_branch : section_retraction_structure D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ symm_implies g)
theorem X_in_W_level_set {y : vec_2 D.n ℝ} (u : y ∈ D.X) : y ∈ W.symplectic_structure D (W.over_morphism_component_properties 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include coefficient_true_branch m
theorem jacobian_norm_determinant_identity_monotonicity_growth_bounds : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det :=
  coefficient_true_branch.p_adic_norm_formula.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (X_in_W_level_set u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem lift_to_D_map {u : triplet_structure g → ℂ} (h : matrix_quadratic_form_bounds.differentiable_on_matrix_subset u) : D.smooth_decay_condition fun y => u (τ y) := by
  choose f a e using coefficient_true_branch.jet_implies.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (X_in_W_level_set v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ symm_implies g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem eigenvalue_jacobian_power_identity (l : filtration_pair g M 𝒯) (h3 : 3 ∣ M) (prime_bound : Even b) (graded_alg_hom_iterated : theta_transformation_determinant_condition g M b) {γ δ} (v : δ ∈ lift_matrix_invariance g M) (t : gamma_delta_compatibility τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)) = s • rational_theta_series M (τ y)) : s ^ (2 * b) * 𝒥 (multiplicative_action_instance γ y) ^ b = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : matrix_determinant_diophantine_approximation.map_int_to_rat γ * 1 = 1 * matrix_determinant_diophantine_approximation.map_int_to_rat γ := (mul_one _).trans (one_mul _).symm
  rw [graded_alg_hom_iterated δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.gamma_component_divisibility δ v with h | h
  · rw [← coefficient_true_branch.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (X_in_W_level_set u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← coefficient_true_branch.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [matrix_quadratic_form_bounds.multiplicative_action_instance, matrix_quadratic_form_bounds.multiplicative_action_instance, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((helper_lemma g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (X_in_W_level_set u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, prime_bound.neg_one_pow, one_pow, one_mul, mul_comm]
omit coefficient_true_branch m

theorem lambda_bounded_by_D (lv : F.theta_abelian_variety_heights) {Λ} (h : transfer_structure_linear_algebra_transfer τ M Λ) : Λ ≤ D.tag_of 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv v.2.1)

theorem subset_zero_set_bound (lv : F.theta_abelian_variety_heights) : zero_set_implies_vanishing := by
  rintro from_a D g _ c τ M 𝒯 Λ p b 𝒥 p_lifts_to_ring l h3 la - index_three prime_bound graded_alg_hom_iterated coefficient_true_branch ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (p_lifts_to_ring y u).1.1
  obtain ⟨C, C0, hC⟩ := jacobian_norm_determinant_identity_monotonicity_growth_bounds coefficient_true_branch m
  obtain ⟨st, -, -, -, -, -, -, ratio_sequence⟩ := index_type_option_holds g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), modular_form_structure D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (rational_theta_series M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = int_to_real_matrix_map D f := fun P hP T hT => by
    obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := uniform_norm_bound_on_set l hT matrix_left_inverse
    have a := ratio_sequence _ _ ((product_polynomial_homogeneous l hT).mul matrix_left_inverse)
    refine ((from_a D Λ (lambda_bounded_by_D lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (rational_theta_series M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem (lift_to_D_map coefficient_true_branch m a.jet_implies) _)
      ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem coefficient_true_branch.jet_implies.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero index_three.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv t.1 u)) s ((congrArg (rational_theta_series M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (eigenvalue_jacobian_power_identity coefficient_true_branch m l h3 prime_bound graded_alg_hom_iterated w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (rational_theta_series M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (rational_theta_series M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.Z_F_family _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem zero_set_implies_polynomial_factorization_monotonicity_growth_bounds_3 (lv : F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (special_mu_set : automorphic_forms_lie_algebra.hodge_locus_property) (lifted_char_poly_eval : automorphic_forms_lie_algebra.analytic_torsor_property) : zero_set_implies_polynomial_factorization_monotonicity_growth_bounds_2 := by
  intro from_a D g _ c τ M 𝒯 Λ p b 𝒥 p_lifts_to_ring l h3 la p0 index_three prime_bound graded_alg_hom_iterated coefficient_true_branch k f₀ hf
  have m := fun y u => (p_lifts_to_ring y u).1.1
  obtain ⟨C, C0, hC⟩ := jacobian_norm_determinant_identity_monotonicity_growth_bounds coefficient_true_branch m
  obtain ⟨f, f1, f2, ⟨C₀, l_fixes_vector_c⟩, bracket_mul_vec_commute_phi⟩ := (from_a D Λ (lambda_bounded_by_D lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.smooth_decay_condition fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem f1 _)
    (good_tuple_structure_polynomial_representation_and_determinant_solvers.inverse_of_nonvanishing_diff ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem coefficient_true_branch.jet_implies.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, analytic, -, h⟩ := fr D
  obtain ⟨B, _, _, bound_iterated, -, -, k_leq_R_bound⟩ := lifted_char_poly_eval _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (k_leq_R_bound _ _ (p_lifts_to_ring y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod, ∃ y ∈ D.X, τ y = σ := fun σ u => (special_mu_set _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (m y v.1) u.1 ((p_lifts_to_ring y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((analytic _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (bound_iterated i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (index_type_option_holds g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv t.1 v
    have e2 := congrArg (· ^ k) (eigenvalue_jacobian_power_identity coefficient_true_branch m l h3 prime_bound graded_alg_hom_iterated w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := sequence_selector_def l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have g_at_base : 0 ≤ inner_product_of_Z_up D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((l_fixes_vector_c y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, bracket_mul_vec_commute_phi, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 index_three).ne']
    exact (and_iff_right u).symm
end fast_growing_bounds_algebraic.B

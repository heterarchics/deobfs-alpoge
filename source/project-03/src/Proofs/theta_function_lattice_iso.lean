import Proofs.matrix_quadratic_forms_2
import Proofs.period_matrix_symplectic
import Proofs.theta_function_lattice_2

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private symplectic_form_invariance_under_lattice_map from Proofs.period_matrix_symplectic
open private scalar_multiple_divisor_eval from Proofs.lattice_uniform_boundedness

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • energy_vector m)
include hs ht

private theorem periodic_function_scaling_under_map (h : symmetric_positive_definite_imaginary Ω') {c : ℂ} (k : ∀ a, gaussian_lattice_product Ω' (S a) = c * gaussian_lattice_product Ω a) (a : V (Fin g)) :
    alg_ev_map 1 t (gaussian_lattice_product Ω') (S a) = c * ex (sym (S t) t) * alg_ev_map 1 t (gaussian_lattice_product Ω) a := by
  have e₁ := lattice_shift_factorization (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [theta_at_none_equals_base h.1, theta_at_none_equals_base h.1, embed_int_smul, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [alg_ev_map, alg_ev_map, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier]
  congr 1
  refine ex_periodic_mod_two (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [sym_add_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, sym_self_zero_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry (a := energy_vector m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem symplectic_form_invariance_under_shift {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • energy_vector u)
    (he : S e = e + (4 : ℝ) • energy_vector v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (energy_vector m) (energy_vector u) + 4 * sym (energy_vector m) (energy_vector v) + sym (energy_vector v) (energy_vector u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, sym_self_zero_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry (b := t) (a := energy_vector _)]
      at e₁ ⊢
    linarith
  simp only [sym_of_embed_pair_formula] at key
  exact ex_periodic_mod_two _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem period_lattice_isomorphism_existence {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0)
    (hM : bounding_constant_definition g ∣ M) (h : symmetric_positive_definite_imaginary Ω') {κ : ℂ} (e : evaluate_quadratic_form M z.Ω = κ • evaluate_quadratic_form M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, affine_transform Ω' (S a) = N *ᵥ affine_transform z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = scaled_lattice_vector_matrix_quadratic_forms_2 M l + (2 : ℝ) • energy_vector m := by
  obtain ⟨T, -, boolean_component_weight⟩ := number_field_linear_equiv_exists z M₀ hM h e
  obtain ⟨P, hP⟩ := z.symm_implies.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := h.lift_equiv_from_images
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : affine_transform Ω' (S a) = T (affine_transform z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, one_point_coords 2 z.Ω a = c • one_point_coords 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := boolean_component_weight (affine_transform z.Ω a)
    rw [z.symm_implies.gaussian_power_formula, h.gaussian_power_formula, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_never_zero_periodic_function_fourier _)]⟩
  have pair_of_fin2 {W : Matrix (Fin g) (Fin g) ℂ} (hW : symmetric_positive_definite_imaginary W) (a) : one_point_coords 2 W ((2 : ℝ)⁻¹ • a) = lift_to_away_den 2 W a := funext fun b => by
    rw [theta_shift_identity_matrix_quadratic_forms_2 hW, ring_automorphism_lifting.K.one_point_coords, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = scaled_lattice_vector_matrix_quadratic_forms_2 M l + (2 : ℝ) • energy_vector m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_2 M l)
    rw [map_smul, pair_of_fin2 z.symm_implies, pair_of_fin2 h] at hc
    have c₀ : c ≠ 0 := fun q => evaluation_nonzero_hensel_lift_main_2 z.symm_implies even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [scalar_multiple_divisor_eval z.symm_implies h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (proportional_characteristics_differ_by_lattice h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := symplectic_form_invariance_under_lattice_map z.symm_implies h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, embed_int_smul, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [embed_additive_theta_exponential_symmetry, embed_int_smul, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, sym_add_left_theta_exponential_symmetry]; ring) (fun _ _ _ => by simp [sym_smul_left_theta_exponential_symmetry, mul_sub])
    (fun _ _ _ => by simp only [map_add, sym_add_right_theta_exponential_symmetry]; ring) fun _ _ _ => by simp [sym_smul_right_theta_exponential_symmetry, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (linear_form_vanishes_on_embedding (N := B.flip b) fun l =>
    LinearMap.congr_fun (linear_form_vanishes_on_embedding (N := B (energy_vector l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem theta_function_proportionality_matrix_quadratic_forms {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : bounding_constant_definition g ∣ M) (h : symmetric_positive_definite_imaginary Ω') {κ : ℂ} (e : evaluate_quadratic_form M z.Ω = κ • evaluate_quadratic_form M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, lift_to_away_den M z.Ω a = κ • lift_to_away_den M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := period_lattice_isomorphism_existence z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.symm_implies.val_add_lattice h S.toLinearMap N hN hs fun l => by
    simpa only [scaled_lattice_vector_matrix_quadratic_forms_2, embed_int_smul, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have T_r_determine_point := (z.symm_implies.theta_higher_form_proportionality_equivalence h M₀ κ).1 (funext fun b => by
    simpa [ring_automorphism_lifting.K.one_point_coords, alg_ev_map, sym, ex_zero, evaluate_quadratic_form] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (scaled_lattice_vector_matrix_quadratic_forms_2 M l)) (scaled_lattice_vector_matrix_quadratic_forms_2 M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 z.symm_implies even_two two_ne_zero (scaled_lattice_vector_matrix_quadratic_forms_2 M l))
    rw [theta_shift_identity_matrix_quadratic_forms_2 z.symm_implies, alg_ev_map] at hb
    replace hb := right_ne_zero_of_mul hb
    have matrix_dim : scaled_base_point b = (2 * j : ℝ) • scaled_lattice_vector_matrix_quadratic_forms_2 M (up b) := by
      rw [eq_scaled_up, scaled_lattice_vector_matrix_quadratic_forms_2, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : scaled_lattice_vector_matrix_quadratic_forms_2 M l + scaled_base_point b = scaled_lattice_vector_matrix_quadratic_forms_2 M (l + (2 * j : ℤ) • up b) := by
      rw [matrix_dim, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, boolean_component_weight⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := periodic_function_scaling_under_map (S := S.toLinearMap) hs hw h hc 0
    have e₂ := symplectic_form_invariance_under_shift (S := S.toLinearMap) hs hm (eq_scaled_up b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, matrix_dim, map_smul, boolean_component_weight, embed_int_smul, Int.cast_natCast]
      module)
    have e₃ : gaussian_lattice_product z.Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M _) = _ := T_r_determine_point (l + (2 * j : ℤ) • up b)
    simp only [map_zero, alg_ev_map, sym_zero_right, Complex.ofReal_zero, mul_zero, ex_zero, one_mul, zero_add] at e₁
    rw [← scaled_lattice_vector_matrix_quadratic_forms_2, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, theta_shift_identity_matrix_quadratic_forms_2 z.symm_implies, theta_shift_identity_matrix_quadratic_forms_2 h, eq_scaled_up, smul_eq_mul]
  exact ((congrArg (κ * ·) (periodic_function_scaling_under_map (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem homogeneous_polynomial_vanishing_equivalence {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : derivation_rank_kernel_structure g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : bounding_constant_definition g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω')
    (hy : residue_pair_def i y (theta_series_zero_linear_term M Ω)) (hy' : residue_pair_def i y (theta_series_zero_linear_term M Ω'))
    {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) G = 0) ↔ ∀ z, eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : connected_decomposition_group_action (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = bilinear_form_evaluation_matrix_quadratic_forms b := by
    rw [map_pow, hζ, bilinear_form_evaluation_matrix_quadratic_forms, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : symmetric_positive_definite_imaginary W) {κ : ℂ} (e : theta_series_zero_linear_term M W = κ • (i ∘ y)) :
      evaluate_quadratic_form M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [twisted_eval_symmetric_case hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, evaluate_quadratic_form, mul_div_cancel_left₀ _ (show bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 from ex_never_zero_periodic_function_fourier _)]
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hy
  obtain ⟨κ', scaling_factor, e'⟩ := hy'
  have T_r_determine_point : evaluate_quadratic_form M Ω = (κ / κ') • evaluate_quadratic_form M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ scaling_factor]
  obtain ⟨T, hT⟩ := theta_function_proportionality_matrix_quadratic_forms ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, infinite_place_coefficient_data, null h e⟩ M₀ h₄ hM h' T_r_determine_point
  have key (a) : eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a)) G = 0 ↔ eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω' (affine_transform Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := theta_function_proportional_to_lattice_sum (M := M) h' (T a)
    have e₁ : theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) = (d * (κ / κ') / d') • theta_series_with_shift_gaussian_theta_transformations_3 M Ω' (affine_transform Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show lift_to_away_den M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, eval_homogeneous_scalar_mul_gaussian_theta_transformations hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero infinite_place_coefficient_data scaling_factor)) d₀'))]
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := h'.lift_equiv_from_images
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω' z) G = 0)).symm)

end matrix_quadratic_forms

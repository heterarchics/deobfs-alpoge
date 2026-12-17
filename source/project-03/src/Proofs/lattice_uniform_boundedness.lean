import Proofs.lattice_congruence_analytic
import Proofs.implicit_function_frechet_deriv
import Proofs.theta_two_modular

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions in
private theorem scalar_multiple_divisor_eval {N : ℕ} (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : evaluate_quadratic_form M Ω = κ • evaluate_quadratic_form M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = κ • lift_to_away_den N Ω' (scaled_lattice_vector_matrix_quadratic_forms_2 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : ring_automorphism_lifting.K.one_point_coords M W 0 = evaluate_quadratic_form M W :=
    funext fun b => by simp [ring_automorphism_lifting.K.one_point_coords, alg_ev_map, sym, ex_zero, evaluate_quadratic_form]
  have key := (h.theta_higher_form_proportionality_equivalence h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, scaled_base_point b = (M : ℝ)⁻¹ • energy_vector u := ⟨(j : ℤ) • up b, by
    rw [eq_scaled_up, embed_int_smul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : scaled_lattice_vector_matrix_quadratic_forms_2 M l + scaled_base_point b = (M : ℝ)⁻¹ • energy_vector (l + u) := by rw [scaled_lattice_vector_matrix_quadratic_forms_2, hu, ← smul_add, ← embed_additive_theta_exponential_symmetry]
  rw [Pi.smul_apply, theta_shift_identity_matrix_quadratic_forms_2 h, theta_shift_identity_matrix_quadratic_forms_2 h', alg_ev_map, alg_ev_map, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem nonvanishing_at_lattice_point {N n : ℕ} (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (connected_decomposition_group_action (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (lift_to_away_den N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem homogeneous_vanishing_extension_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) {n : ℕ} {Q : MvPolynomial (connected_decomposition_group_action (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (lift_to_away_den 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (discrete_gaussian_lattice 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := theta_two_scaling_proportionality h a
  simpa [hc, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, c₀] using k ((2 : ℝ) • a)

theorem number_field_linear_equiv_exists {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0) (hM : bounding_constant_definition g ∣ M)
    (h : symmetric_positive_definite_imaginary Ω') {κ : ℂ} (k : evaluate_quadratic_form M z.Ω = κ • evaluate_quadratic_form M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ torsion_subgroup_M Ω' ↔ v ∈ torsion_subgroup_M z.Ω) ∧
      ∀ w, ∃ a : ℂ, discrete_gaussian_lattice 2 z.Ω w = a • discrete_gaussian_lattice 2 Ω' (T w) := by
  have sym_implies := z.symm_implies
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * tower_degree_bound_matrix_quadratic_forms g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have T_r_determine_point := scalar_multiple_divisor_eval sym_implies h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinite_place_coefficient_data : κ ≠ 0 := fun q => evaluation_nonzero_hensel_lift_main_2 sym_implies even_two two_ne_zero _ (by rw [T_r_determine_point 0, q, zero_smul])
  have pair_of_fin2 (l) : ∃ a, (2 : ℝ) • a = scaled_lattice_vector_matrix_quadratic_forms_2 M l ∧ ∃ c : ℂ, discrete_gaussian_lattice 2 z.Ω (affine_transform z.Ω a) = c • discrete_gaussian_lattice 2 Ω' (affine_transform Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := theta_two_scaling_proportionality sym_implies ((2 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_2 M l)
    obtain ⟨c', -, hc'⟩ := theta_two_scaling_proportionality h ((2 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_2 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry]⟩
    rw [mul_smul, mul_smul, ← hc', ← T_r_determine_point, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := final_conclusion_matrix_quadratic_forms_2 main_theorem_30 height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 g 2 M L z even_two
    (property_holds_matrix_quadratic_forms g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : connected_decomposition_group_action (Fin g) 2) : MvPolynomial (connected_decomposition_group_action (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := nonvanishing_at_lattice_point (n := d - 1) sym_implies even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := pair_of_fin2 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := pair_of_fin2 0
  have of_target := (theta_two_modular_property sym_implies).local_proportionality_of_maps (theta_two_modular_property h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, homogeneous_vanishing_extension_matrix_quadratic_forms sym_implies (hom b) (hρ b hb).1, homogeneous_vanishing_extension_matrix_quadratic_forms h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := homogeneous_vanishing_height.density_extension_from_special_points weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (scaled_lattice_vector_matrix_quadratic_forms_2 M l)
          rw [T_r_determine_point, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hom b), mul_eq_zero_iff_left (pow_ne_zero _ infinite_place_coefficient_data)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := theta_two_scaling_proportionality sym_implies a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (theta_two_modular_property sym_implies).lattice_linear_equiv (theta_two_modular_property h)
    ((theta_two_modular_property sym_implies).span_source_in_set (theta_two_modular_property h) of_target) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : affine_transform W 0 = 0 := by
        funext i
        simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem uniform_boundedness_lattice_result {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0) (hM : bounding_constant_definition g ∣ M)
    (h : symmetric_positive_definite_imaginary Ω') {κ : ℂ} (k : evaluate_quadratic_form M z.Ω = κ • evaluate_quadratic_form M Ω') : isomorphic_lattices (torsion_subgroup_M z.Ω) (torsion_subgroup_M Ω') :=
  (number_field_linear_equiv_exists z M₀ hM h k).imp fun _ hT => hT.1

end matrix_quadratic_forms

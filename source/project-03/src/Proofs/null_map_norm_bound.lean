import Proofs.quadratic_form_vanishing
import Proofs.matrix_quadratic_forms_3

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {g M : ℕ}

private theorem finite_card_bound (hM : M ≠ 0) (p : phase_map_structure_matrix_quadratic_forms_2 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.root_of_unity_inner_product b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| phase_map_structure_matrix_quadratic_forms_2.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem phase_and_c_unit_norm (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : connected_decomposition_group_action (Fin g) M) :
    ‖s.phase b * bilinear_form_evaluation_matrix_quadratic_forms (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms _) (by positivity), one_mul]

private theorem null_norm_identity_matrix_quadratic_forms (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω)
    (b : connected_decomposition_group_action (Fin g) M) : ‖s.null Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point (s.map b))‖ := by
  rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case h.1, ← mul_assoc, norm_mul, phase_and_c_unit_norm hM, one_mul]

private theorem null_norm_lower_bound_half (hM : M ≠ 0) (hL : def_factorial_power_bound g ≤ M) (s : phase_map_structure_matrix_quadratic_forms_2 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : witt_polynomial_data Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.exists_bounded_evaluation hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (null_norm_identity_matrix_quadratic_forms hM _ h.symm_implies a).symm).trans (norm_le_pi_norm _ a)

private theorem null_proportional_under_equiv_matrix_quadratic_forms_3 {s t : phase_map_structure_matrix_quadratic_forms_2 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.perm_preserves_agreement_sets Ω W)
    (ht : t.perm_preserves_agreement_sets Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem existence_system_sym2_domain (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) S (degree_bound_matrix_quadratic_forms g M)) (o : S), X.domain = {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} ∧
      X.domain.Nonempty ∧ X.span_set = special_point_set g M ∧ X.injectivity_condition id ∧ (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → X.system_compactness_condition χ) ∧
      (∀ ξ, X.value o ξ = theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : derivation_rank_kernel_structure g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_card_bound (g := g) hM phase_map_structure_matrix_quadratic_forms_2.twist_surjectivity
  let := Fintype.ofFinite {s : phase_map_structure_matrix_quadratic_forms_2 g M // s.twist_surjectivity}
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) {s : phase_map_structure_matrix_quadratic_forms_2 g M // s.twist_surjectivity} (degree_bound_matrix_quadratic_forms g M) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | witt_polynomial_data (scaled_symmetric_matrix M ξ)}
      value := fun s ξ => s.1.null (scaled_symmetric_matrix M ξ)
      pos := by unfold degree_bound_matrix_quadratic_forms; positivity
      sym2_card_le_succ_sq := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      finite_cardinality_bound_twist_data_group_structure := by
        rw [← Nat.card_eq_fintype_card, degree_bound_matrix_quadratic_forms]
        omega
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => witt_polynomial_data.symm_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      bounded_by_system_construction := fun s b => by
        refine ((((tangent_approximation_property_main g M (s.1.map b) none).bounded_mul_const (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, root_of_unity_order_bound_matrix_quadratic_forms (s.1.map b)⟩)).bounded_mul_const (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.root_of_unity_inner_product b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case hξ.1, theta_at_none_equals_base hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.1
        exact ⟨index_map_x, k₁, null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_scaling_with_height_bound h₁
        obtain ⟨t, k₃, k₄⟩ := refl_trans_gen_implies hM h₂ h₁ k₂
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.symm
        exact ⟨⟨t, k₃⟩, index_map_x, k₁, null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((matrix_set_nonempty g).imaginary_part_bound _ hξ).shift (by simpa using mv_poly_ring_weighted_homogeneity_frobenius_approximation) (B := degree_bound_matrix_quadratic_forms g M)
          (by rw [degree_bound_matrix_quadratic_forms]; omega) ht
        have k := imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [null_norm_identity_matrix_quadratic_forms hM _ k, ← theta_series_none_equals_base k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ degree_bound_matrix_quadratic_forms g M :=
          Nat.cast_le.2 (by rw [degree_bound_matrix_quadratic_forms]; omega)
        push_cast at e
        refine (theta_series_norm_bound_matrix_quadratic_forms mv_poly_ring_weighted_homogeneity_frobenius_approximation im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (null_norm_lower_bound_half hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := phase_map_structure_matrix_quadratic_forms_2.exists_special (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : symmetric_positive_definite_imaginary (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := sym2_to_matrix_surjective hM h.1
    exact ⟨ξ, show symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine sym2_to_matrix_injective hM (witt_polynomial_data.symmetric_perturbation_is_zero hξ hL (operator_symmetry v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, phase_and_c_unit_norm hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a))⁻¹
    simp only [X, id, phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case (operator_symmetry _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [operator_linearity_matrix_quadratic_forms] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 hM (symm_matrix_set_isCompact g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.symm_implies,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (null_norm_lower_bound_half hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (null_norm_lower_bound_half hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) _).trans_le (witt_polynomial_data.norm_bound_exponential_decay hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * trace_imaginary (scaled_symmetric_matrix M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using phase_and_c_unit_norm hM s.1 j

end matrix_quadratic_forms

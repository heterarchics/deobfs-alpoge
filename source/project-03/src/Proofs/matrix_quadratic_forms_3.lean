import Proofs.multilinear_expr_decay_bounds
import Proofs.theta_series_transformations
import Proofs.matrix_frame_lower_bound
import Proofs.quadratic_form_finite_order
import Proofs.sym2_matrix_quadratic_forms
import Proofs.factorial_pi_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_state_space_of_nonzero_M (hM : M ≠ 0) : Finite (phase_map_structure_matrix_quadratic_forms_2 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M) ×
    (connected_decomposition_group_action (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.root_of_unity_inner_product b)⟩)) fun s t e => ?_
  exact phase_map_structure_matrix_quadratic_forms_2.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

private theorem phase_and_c_unit_norm (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b c : connected_decomposition_group_action (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖bilinear_form_evaluation_matrix_quadratic_forms c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product b) (by positivity), norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms c) (by positivity)⟩

private theorem null_norm_identity_matrix_quadratic_forms (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) :
    ‖s.null Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point (s.map b))‖ := by
  rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case h.1, norm_mul, norm_mul, (phase_and_c_unit_norm hM s b b).1,
    (phase_and_c_unit_norm hM s b _).2, one_mul, one_mul]

private theorem frame_norm_fourth_power (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (h : symmetric_positive_definite_imaginary Ω) (f : Frame g M) :
    ‖s.eval_2 Ω f‖ = ‖determinant_of_option_matrix Ω fun i => scaled_base_point (s.map (f i))‖ ^ 4 := by
  rw [phase_map_structure_matrix_quadratic_forms_2.eval_2, frame_measure_product_factorization h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (phase_and_c_unit_norm hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (phase_and_c_unit_norm hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem null_proportional_under_equiv_matrix_quadratic_forms_3 {s t : phase_map_structure_matrix_quadratic_forms_2 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.perm_preserves_agreement_sets Ω W)
    (ht : t.perm_preserves_agreement_sets Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.eval_2 W = c ^ (4 * dimension_formula_g g) • n • t.eval_2 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem main_existence_theorem_matrix_quadratic_forms_2 (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : reduction_data_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (connected_decomposition_group_action (Fin g) M) (Frame g M) S (4 * dimension_formula_g g)),
      (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → X.coeff_bounded_by_q_pow χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.tree_data_validity (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ ξ ∈ X.domain, X.null s ξ = theta_series_zero_linear_term M Ω ∧
        X.form s ξ = fun f => n * extended_frame_determinant M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := frame_lower_bound_existence g (r := r / 4) (by positivity)
  refine ⟨N + def_factorial_power_bound g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : def_factorial_power_bound g ≤ M := by omega
  have := finite_state_space_of_nonzero_M (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (upper_triangle_indices g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, witt_polynomial_data Ω → imaginary_part_lower_bound_matrix_quadratic_forms (2 / R) Ω := hR ▸ (matrix_set_nonempty g).imaginary_part_bound
  let X : reduction_data_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (connected_decomposition_group_action (Fin g) M) (Frame g M) {s : phase_map_structure_matrix_quadratic_forms_2 g M // s.twist_surjectivity}
      (4 * dimension_formula_g g) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | witt_polynomial_data (scaled_symmetric_matrix M ξ)}
      null := fun s ξ => s.1.null (scaled_symmetric_matrix M ξ)
      form := fun s ξ => (n : ℂ) • s.1.eval_2 (scaled_symmetric_matrix M ξ)
      size := fun ξ => trace_imaginary (scaled_symmetric_matrix M ξ)
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => witt_polynomial_data.symm_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      null_bound_property := fun s b => s.1.null_bound_property hM b
      scaled_bounded := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.scaled_bounded hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.1
        exact ⟨index_map_x, k₁, null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_scaling_with_height_bound h₁
        obtain ⟨t, k₃, k₄⟩ := refl_trans_gen_implies hM h₂ h₁ k₂
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.symm
        exact ⟨⟨t, k₃⟩, index_map_x, k₁, null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (upper_triangle_indices g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (upper_triangle_indices g))) ^ 4), {ξ | imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) (scaled_symmetric_matrix M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ) := imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [null_norm_identity_matrix_quadratic_forms hM _ k, ← theta_series_none_equals_base k.1]
          exact theta_series_norm_bound_matrix_quadratic_forms mv_poly_ring_weighted_homogeneity_frobenius_approximation hξ _ _
        · rw [Pi.smul_apply, norm_smul, frame_norm_fourth_power hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => theta_series_norm_bound_matrix_quadratic_forms mv_poly_ring_weighted_homogeneity_frobenius_approximation hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := witt_polynomial_data.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) a).symm⟩
      compact := fun t => ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 hM (symm_matrix_set_isCompact g t), fun ξ hξ => hξ.1.symm_implies,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reduced_bound := fun s ξ hξ u v hd => by
        refine sym2_to_matrix_injective hM (witt_polynomial_data.symmetric_perturbation_is_zero hξ hL (operator_symmetry v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := phase_and_c_unit_norm hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a))⁻¹
        simp only [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case (operator_symmetry _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [operator_linearity_matrix_quadratic_forms] using k }
  obtain ⟨s, s₁, s₂⟩ := phase_map_structure_matrix_quadratic_forms_2.exists_special (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω sym_implies => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) _).trans_le (witt_polynomial_data.norm_bound_exponential_decay hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.eval_2 (scaled_symmetric_matrix M ξ) f‖
    rw [norm_smul, frame_norm_fourth_power hM _ (witt_polynomial_data.symm_implies hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective hM sym_implies.1
    exact ⟨ξ, sym_implies, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end matrix_quadratic_forms

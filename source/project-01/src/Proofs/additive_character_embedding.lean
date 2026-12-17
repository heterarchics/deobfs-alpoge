import Proofs.projective_ratio_height

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms Filter MonObj
open abelian_variety_computability (intermediate_field_Q_abelian_variety_classification proper_integral_group_scheme)
open abelian_variety_computability.proper_integral_group_scheme

namespace local_solutions_and_height_equality

variable {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ}

private def lift_coefficient_tuple (c : A.affine_cover_data_matrix_quadratic_forms m) : affine_cover_data_matrix_quadratic_forms A.alg_to_integral_structure.forget_to_base_structure.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def to_additive_character (P : A.number_field_p_adic_transfer) : valuation_ring_structure A.alg_to_integral_structure.forget_to_base_structure (RingHom.id K) := Additive.ofMul P

private theorem existence_of_embedding_data (A : proper_integral_group_scheme K) : ∃ (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (U : _) (t : Fin (dim A.alg_to_integral_structure.forget_to_base_structure) → _)
    (u : _ →+ valuation_ring_structure _ (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))), schematization_data (X := A.alg_to_integral_structure.forget_to_base_structure) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((abelian_variety_computability.feasible_set_def.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem le_abs_of_mul_le {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem fixed_point_scalar_mul (un : lattice_action_equivariance) (rules : lattice_scaling_hermitian_bounds) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : shimura_data_matrix_quadratic_forms g k Γ} {a : V (Fin g)} (fixed : Y.is_g_invariant_measurable a) (j : ℕ) : Y.is_g_invariant_measurable (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : replace_form (0 : pair_of_rational_vectors (Fin g)) = 0 := by ext <;> simp [replace_form]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem existence_of_witness_under_hypotheses (un : lattice_action_equivariance) (field : lattice_torsion_normal_core) (free : field_range_compositum) (compare : dual_height_comparison)
    (rules : lattice_scaling_hermitian_bounds) (lift : hermitian_kernel_lattice_decomposition) (law : surjectivity_of_witness_map) (decomposition_mono : witness_structure_properties) (point : polynomial_evaluation_injectivity)
    (limit : scaled_weighted_decomposition) (X : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) : ∃ q, X.asymptotic_quadratic_growth P q := by
  obtain ⟨ε, U, t, u, hu⟩ := existence_of_embedding_data A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (lift_coefficient_tuple X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨bounded_degree_polynomial_representation_height_integrality_etal, ne, -⟩ := decomposition_mono K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (to_additive_character P) hY
  have index := index_nonzero_and_bounded (K := K) (e := ε)
  have galois_elem_fixes_algebraic := fixed_point_scalar_mul un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, residue_pair_def (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) w (Z.quartic_form_product · (j • a)) ∧
      X.conductor_sum (P ^ j) + X.conductor_sum (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := local_solution_exists X (P ^ j)
    obtain ⟨x', hx'⟩ := local_solution_exists X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [height_equals_log_height_over_degree X hx, height_equals_log_height_over_degree X hx', e]
    field_simp
  choose w hw linear_map_diff using key
  obtain ⟨left_right_mul, main_implication_holds_degree_monotonicity_and_product_forms, torus_section⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := torus_section _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (galois_elem_fixes_algebraic j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.symm_implies (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [cone_eval_at_scaled_point]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.quartic_form_product (cone_eval_at_scaled_point 4 Y.Ω) index.1 bounded_degree_polynomial_representation_height_integrality_etal left_right_mul ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (cone_eval_at_scaled_point 4 Y.Ω) Z.quartic_form_product index.1 left_right_mul bounded_degree_polynomial_representation_height_integrality_etal main_implication_holds_degree_monotonicity_and_product_forms
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (galois_elem_fixes_algebraic j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (galois_elem_fixes_algebraic j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := le_abs_of_mul_le d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := le_abs_of_mul_le d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [linear_map_diff j, hD]
  ring

end local_solutions_and_height_equality

theorem feasible_set_def : lattice_action_equivariance → lattice_torsion_normal_core → field_range_compositum → dual_height_comparison → lattice_scaling_hermitian_bounds → hermitian_kernel_lattice_decomposition → surjectivity_of_witness_map → witness_structure_properties →
    polynomial_evaluation_injectivity → scaled_weighted_decomposition → abelian_variety_computability.local_solutions_and_height_equality :=
  fun un field free compare rules lift law decomposition_mono point limit =>
    ⟨fun _ _ A => ⟨local_solutions_and_height_equality.exists_nonempty_level A, fun P => ⟨local_solutions_and_height_equality.subset_relation_on_P P, fun _ X =>
      ⟨local_solutions_and_height_equality.local_solution_exists X P, fun _ hy => local_solutions_and_height_equality.height_equals_log_height_over_degree X hy,
        local_solutions_and_height_equality.existence_of_witness_under_hypotheses un field free compare rules lift law decomposition_mono point limit X P⟩⟩⟩,
      local_solutions_and_height_equality.dense_points_exist⟩

end matrix_quadratic_forms_2.height_approximation_main

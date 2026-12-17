import Proofs.growth_function_iteration
import Proofs.symplectic_rational_lift

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.algebraic_integer_matrix_iteration
open almost_complex_lattice_automorphic Matrix fast_growing_bounds_algebraic.tower_exp_and_integral_bounds almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U
open almost_complex_lattice_automorphic.LT.M (normal_basis_data structure_lt_m beta_entry_form_condition root_system_parameters rational_symplectic_lift posdef_symplectic_block_decomposition exists_real_form implies_delta_to_real_matrix_properties rho_linear_decomposition coefficient_map_commutes ad_single_entry_computation commutator_preserved_under_block_embedding fromBlocks_anti_commutator_with_J)
open almost_complex_lattice_automorphic.Lie (matrix_entrywise_bounded_analytic)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation (bounded_field_operations_property_holds)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : filtration_structure_filtration_weight_decomposition} {L : structure_alt_jac n}

theorem algebraic_integer_preserved_under_s (s : fixed_weight_structure) {x : ℂ} (h : vanishing_ideal_cone_geometry R x) : vanishing_ideal_cone_geometry R (s x) := algebraic_element_preserved_forward s.toRingHom h
theorem block_matrix_algebraic_integer [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : theta_function_properties_trace_identities_and_valuation_bounds R a) (q : theta_function_properties_trace_identities_and_valuation_bounds R b)
    (r : theta_function_properties_trace_identities_and_valuation_bounds R c) (s : theta_function_properties_trace_identities_and_valuation_bounds R d) : theta_function_properties_trace_identities_and_valuation_bounds R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem diagonal_matrix_algebraic_integer [CommRing K] (b : growth_param_conditions R) {d : ι → K} (h : vector_weight_support R d) : theta_function_properties_trace_identities_and_valuation_bounds R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)]
section
variable (g : fast_growing_structure F) (b : growth_param_conditions R)
include g b
theorem real_part_preserves_property {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry (F R) z.re := denominator_monotone ((bounded_field_operations_property_holds.2.2 R z b).1 h (0 : Fin 2)) (a_k_r_le_f_r_small_k g R)
theorem imaginary_part_preserves_property {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry (F R) z.im := denominator_monotone ((bounded_field_operations_property_holds.2.2 R z b).1 h (1 : Fin 2)) (a_k_r_le_f_r_small_k g R)
theorem matrix_inverse_preserves_property [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact height_mul_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) (property_preserved_under_inverse (det_algebraic_bound (F := F) g b c h)) (det_algebraic_bound (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [sup_norm_single_one b _ _, h p q])
theorem rational_matrix_property_transfer {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : theta_function_properties_trace_identities_and_valuation_bounds R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : neighborhood_structure (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine height_of_map_injective (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := denominator_monotone (h (.inr i) j) (r_le_f_r (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := height_neg_basis_existence_decomposition (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem six_fold_iteration_property (K : normal_basis_data E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : theta_function_properties_trace_identities_and_valuation_bounds R β)
    (q : vector_weight_support R d) (r : theta_function_properties_trace_identities_and_valuation_bounds R N) (e : root_system_parameters K β d N X) : neighborhood_structure (F^[6] R) X := by
  refine rational_matrix_property_transfer (F := F) g (iterate_preserves_bound g b 5) ?_
  rw [e]
  exact fun i j => real_part_preserves_property (F := F) g (iterate_preserves_bound g b 4) (sup_norm_finset_sum_matrix (F := F) g (iterate_preserves_bound g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    strong_pred_mul_left (F := F) g (iterate_preserves_bound g b 2) (c.trans (up g R 0 2)) (strong_pred_mul_left (F := F) g (iterate_preserves_bound g b 1) (c.trans (up g R 0 1))
      (fun i j => denominator_monotone (algebraic_element_preserved_forward (starRingEnd ℂ) (algebraic_integer_preserved_under_s (K.s t) (p j i))) (up g R 0 1))
      (strong_pred_mul_left (F := F) g b c (diagonal_matrix_algebraic_integer b fun i => algebraic_integer_preserved_under_s (K.s t) (q i)) fun i j => algebraic_integer_preserved_under_s (K.s t) (r i j)))
      fun i j => denominator_monotone (algebraic_integer_preserved_under_s (K.s t) (p i j)) (up g R 0 2)) i j)
theorem quotient_to_function_linear_map [Nonempty ι] {J : vec_2 n ℝ} (Q : structure_lt_m L J E ι) (cm : matrix_entrywise_bounded_analytic E) {E' : filtration_structure_filtration_weight_decomposition} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : normal_basis_data E')
    (matrix_right_inverse : K.d ≤ R) (matrix_left_inverse : vector_weight_support R K.a) (unit_shift_lemma : vector_weight_support R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (D4_vec_mul_injective : vanishing_ideal_cone_geometry R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', vanishing_ideal_cone_geometry R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (left_kernel_of_one_minus_eps : vector_weight_support R J) (s : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure L J g m,
      (∀ i, neighborhood_structure (F^[9] R) (c.ρ i)) ∧ (∀ i, neighborhood_structure (F^[9] R) (c.z i)) ∧ vector_weight_support (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, h_gamma_lt, β, h_beta_le_iterate, beta_plus_one_le_iter, eval_rename_sum_exists, u, w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩, a, b', c, d, e⟩ := rational_symplectic_lift K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.matrix_eq_entrywise
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.ad_L_anticommutes_with (Pi.single k 1)) fun σ => by
      simpa only [coefficient_map_commutes Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, unit_conjugate] using Q.eigenvalue_equation_for_P_e σ
  obtain ⟨τ, p, q⟩ := implies_delta_to_real_matrix_properties (e _ rfl).1 (e _ rfl).2
  have sd : vector_weight_support (F^[2] R) fun p => δ * γ * Q.h p := fun p => height_mul_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) (height_mul_basis_existence_decomposition (F := F) g b D4_vec_mul_injective h_gamma_lt) (denominator_monotone (s.2.1 p) (r_le_f_r (F := F) g R))
  have sβ : theta_function_properties_trace_identities_and_valuation_bounds (F^[3] R) β := fun p j => by
    rcases h_beta_le_iterate p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (iterate_preserves_bound g b 3))
    · exact denominator_monotone (matrix_left_inverse k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact height_mul_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 2) (denominator_monotone (height_neg_basis_existence_decomposition (F := F) g b (unit_shift_lemma k)) (up g R 1 2)) (property_preserved_under_inverse (sd q))
  have sz := fun N X (r : theta_function_properties_trace_identities_and_valuation_bounds (F^[1] R) N) => six_fold_iteration_property g (iterate_preserves_bound g b 3) K (matrix_right_inverse.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, matrix_right_inverse.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.rho_injective_on_rationals ((rho_linear_decomposition _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, rho_linear_decomposition]; simp only [ad_single_entry_computation, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (r_le_f_r (F := F) g R)) (beta_plus_one_le_iter i),
    fun i => sz _ _ (diagonal_matrix_algebraic_integer (f_preserves_bound (F := F) g b) fun _ => height_mul_basis_existence_decomposition (F := F) g b D4_vec_mul_injective (matrix_left_inverse i)) (eval_rename_sum_exists i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 matrix_right_inverse).trans (show _ ≤ nat_poly_bound_growth_bound_predicates R by nlinarith [sq_le_pow_three R])).trans ((iterate_le_f_r g b (k := 1)).trans (up g R 1 9))
  have trace_zero_sl2_subalgebra : vector_weight_support (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := w_of_WEx_identity v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : vanishing_ideal_cone_geometry (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := height_dot_product (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => algebraic_element_preserved_forward Complex.ofRealHom (left_kernel_of_one_minus_eps k))
        fun k => algebraic_integer_preserved_under_s (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact height_add_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g b) this this
    have o : vanishing_ideal_cone_geometry (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [limit_coordinate_one (iterate_preserves_bound g b 3), height_neg_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 2) (limit_coordinate_one (iterate_preserves_bound g b 2))]
    have := height_sub_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 3) (imaginary_part_preserves_property (F := F) g (iterate_preserves_bound g b 2) l) o
    rw [y'] at this
    simpa using this
  have swap_flag : vector_weight_support (F R) w := fun v => by
    have := imaginary_part_preserves_property (F := F) g b (algebraic_integer_preserved_under_s (K.s v) D4_vec_mul_injective)
    rw [w_of_EE_identity] at this
    simpa using this
  show vanishing_ideal_cone_geometry _ (t k)
  rw [W_cubed_zero]
  exact denominator_monotone (real_part_preserves_property (F := F) g (iterate_preserves_bound g b 7) (height_dot_product (F := F) g (iterate_preserves_bound g b 6) (((Finset.card_fin _).trans_le matrix_right_inverse).trans (up g R 0 6))
    (fun v => denominator_monotone (algebraic_integer_preserved_under_s (K.s v) (unit_shift_lemma k)) (up g R 0 6)) fun v => algebraic_element_preserved_forward Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      height_mul_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 5) (height_neg_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 4) (trace_zero_sl2_subalgebra v)) (property_preserved_under_inverse (denominator_monotone (swap_flag v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem annihilator_is_zero (l : bounded_by_s_class R L) (h : 0 ∈ special_mu_set L) : ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure L 0 n 1,
    (∀ i, neighborhood_structure (F^[7] R) (c.ρ i)) ∧ (∀ i, neighborhood_structure (F^[7] R) (c.z i)) ∧ vector_weight_support (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := posdef_symplectic_block_decomposition (Q := -transpose_relation L ℚ) (by
    have := h.2
    rw [ad_zero_simultaneous_diagonalization_lie, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [transpose_relation])
  have s : ∀ x : vec_2 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds]
  have o : theta_function_properties_trace_identities_and_valuation_bounds (F^[7] R) (0 : sq_matrix n ℚ) := fun _ _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (iterate_preserves_bound g l.1 7))
  have k : theta_function_properties_trace_identities_and_valuation_bounds (F^[4] R) (-transpose_relation L ℚ) := fun i j => height_neg_basis_existence_decomposition (F := F) g (iterate_preserves_bound g l.1 3) (D_L_K_is_FF g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (ad_trivial_kernel h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => commutator_preserved_under_block_embedding (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, s]; simp only [ad_single_entry_computation]), fun i => fromBlocks_anti_commutator_with_J _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_antisymmetry_simultaneous_diagonalization_lie, neg_zero]), fun _ => rfl⟩, c, by simpa [matrix_quadratic_form_bounds.is_eigenvalue_condition] using d⟩, fun i =>
    block_matrix_algebraic_integer ((adjoint_mult_preserves_integrality (F := F) g l (sup_norm_single_one l.1 i)).mono (up g R 1 7)) o o fun p q =>
      denominator_monotone (height_neg_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g l.1) (adjoint_mult_preserves_integrality (F := F) g l (sup_norm_single_one l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => limit_coordinate_one (iterate_preserves_bound g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show theta_function_properties_trace_identities_and_valuation_bounds _ z
    rw [e]
    exact block_matrix_algebraic_integer o (fun p q => height_neg_basis_existence_decomposition (F := F) g (iterate_preserves_bound g l.1 6) (matrix_inverse_preserves_property (F := F) g (iterate_preserves_bound g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem block_to_move_alt (h : separable_property F G) (normal_basis_exists : sc_algebraic_structure_property F) (ad_scaling_real_extended : abelian_range_decomposition F) : function_growth_property G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := property_iff.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ special_mu_set D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := annihilator_is_zero g l m
    exact ⟨_, l.2.1.trans (h.iterate_le_g_r R 0), _, (k_leq_R_bound b).trans (h.iterate_le_g_r R 0), c, fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 7) (p i), fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 7) (q i),
      s.mono (h.iterate_le_g_r R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := ad_scaling_real_extended D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := exists_real_form E
  obtain ⟨sF, ⟨α, h_alpha_le_one, h_max_image, mapping_property, h_full_closure⟩, -⟩ := (normal_basis_exists R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩, sg, -⟩ := normal_basis_exists (F R) E' (f_preserves_bound (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, double_poly_map, c, p1, p2, two_pow_le_ack_three⟩ := quotient_to_function_linear_map g (iterate_preserves_bound g b 2) Q cm hF K matrix_right_inverse matrix_left_inverse unit_shift_lemma h_alpha_le_one mapping_property (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (h_full_closure starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (denominator_monotone h_max_image u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.iterate_le_g_r R 11
  exact ⟨m, m1.trans v, k, double_poly_map.trans v, c, fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono v (p1 i), fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono v (p2 i), two_pow_le_ack_three.mono v⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.algebraic_integer_matrix_iteration

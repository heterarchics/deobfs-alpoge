import Proofs.holomorphic_limit_point

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.limit_integral_valuation
open Matrix Finset Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {m : T.main_structure_graded_algebra_evaluation_complex} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ)
local notation "matrix_M_is_positive" => algebraMap ℂ (main_structure_frame_derivation_lift.M μ)
include hm span_of_algebra_map_image

theorem matrix_compatibility_under_map (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) {u : T.R} (monic_polynomial_eval : u ∈ T.span_implies m.Γ) {j : ℕ} (du : T.cyclic_vector_property_cartan_subalgebra_spectral j u) {U : μ.M} (hu : morphism_data_spectral_diophantine_framework μ (eval_at_section o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.coprime_polynomial_existence (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ monic_weighted_homogeneous_structure μ) :
    ∃ Φ ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, l_sq_le_g⟩ := h
  have theta_specialization : D.symplectic_change_of_basis 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (measurable_bounded_measurable_bounded_integrability.set_member_has_divisor k)
    have gl_int_to_matrix_R : g ∈ m.Γ := (hm.tag_of g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (valuation_instance_unconditional_frame_derivation_lift T).2.1 g
    obtain ⟨π, p, -⟩ := span_of_algebra_map_image.pull g π₀ p₀
    obtain ⟨J, hj⟩ := morphism_data_spectral_diophantine_framework.ex μ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (le_pow_base_bound (o.mat g)))
    have pl : ∀ {f a}, morphism_data_spectral_diophantine_framework μ f a → morphism_data_spectral_diophantine_framework μ (fun y => f (map_to_real_x (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (mat_det_nonzero o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (trace_action_identity g du hy).symm.trans (by rw [monic_polynomial_eval g⁻¹ (inv_mem gl_int_to_matrix_R)])
    have v := (pl l_sq_le_g y hy).2
    rw [map_mul, e, fx g gl_int_to_matrix_R π p, mul_right_comm, (l_sq_le_g.mul (hj.pow _) y hy).2] at v
    have a1 : multiplicative_action_instance γ y = map_to_real_x (o.mat g) *ᵥ y := by rw [hg]; exact (measurable_bounded_measurable_bounded_integrability.hom_group_action_equiv γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = le_pow_base_bound (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.theta_specialization 3 j G three_pos).1 theta_specialization
  obtain ⟨j', A, B, dA, d_a_param, q⟩ := (T.range_characterization_of_embedding _).1 ⟨f, rfl⟩
  by_cases e_base_sequence : B = 0
  · exact ⟨0, fun _ _ => map_zero _, zero_frame_derivation_lift j, by rw [q, e_base_sequence, map_zero, div_zero, zero_mul]⟩
  have index_three : T.ι B ≠ 0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 e_base_sequence
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ index_three
  obtain ⟨A', hA⟩ := morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (j := j') dA)
  obtain ⟨B', hB⟩ := morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (j := j') d_a_param)
  have fr := uniform_ratio_holds span_of_algebra_map_image (j := j') dA d_a_param q' hA hB
  obtain ⟨r, hr⟩ := hensel_lemma_style T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := pr_maps_into_D_X_frame_derivation_lift o x
    obtain ⟨s, hs⟩ := eval_pr_scalar_power o x
    have v := (l_sq_le_g.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.relation_mul_limit_integral_valuation hA _ hy).2, hs (mul_frame_derivation_lift du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * eval_at_section o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (mul_frame_derivation_lift (hg i).1 (j' := j') d_a_param), eval_at_section_mul, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ index_three ?_⟩
  · obtain ⟨β, b, e⟩ := span_of_algebra_map_image.tag_of γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem row_at_label (product_height : group_action_analytic_solution.m_property) (matrix_conjugate : eigenvalue_proportionality_localization_algebraic_transfer) {n : ℕ} (a : local_chart_structure_nonvanishing_interpolation m n) (c : evaluation_subspace.derivation_basis_structure μ n) {x : T.X} (embed_single_coord : a.monotone_predicate_le x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ monic_weighted_homogeneous_structure μ, morphism_data_spectral_diophantine_framework μ (eval_at_section o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → product_dimension_structure (monic_weighted_homogeneous_structure μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (ackermann_dominating_class.K_N_equals_L_y0 K).symm)
  obtain ⟨t, -, ht⟩ := matrix_conjugate T D o C m hm K a.hn
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i : Fin (K.N + 1) => morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o (m.integer_matrix_one (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have corrected_q_module_map := derivations_valuations_frobenius.P.val_monomial_degree (m := m) a.I
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := morphism_data_spectral_diophantine_framework.ex μ (eval_at_section_vanishing o corrected_q_module_map)
  have matrix_int_cast : ∀ i, Z i ∈ monic_weighted_homogeneous_structure μ := fun i => ⟨_, eval_at_section_vanishing o (m.integer_matrix_one _), one_point_weighted_sum_probabilistic_independence_bounds i⟩
  have ideal_map_preservation : J ∈ monic_weighted_homogeneous_structure μ := ⟨_, eval_at_section_vanishing o corrected_q_module_map, left_kernel_of_one_minus_eps⟩
  have e : J = matrix_M_is_positive t * special_element_condition_special_element_closure_congruence Z ^ T.k := left_kernel_of_one_minus_eps.eq ((morphism_data_spectral_diophantine_framework.const t).mul ((morphism_data_spectral_diophantine_framework.taylor_determinant one_point_weighted_sum_probabilistic_independence_bounds).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => embed_single_coord (by rw [z, zero_mul, map_zero])
  have span_inclusion : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (uniform_ratio_holds span_of_algebra_map_image (m.integer_matrix_one (a.I (b.cast a.hn).succ)) (m.integer_matrix_one (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 z0)]) (one_point_weighted_sum_probabilistic_independence_bounds b.succ) (one_point_weighted_sum_probabilistic_independence_bounds 0)).symm
  have units_map_matrix := mul_mem (matrix_int_cast 0) ideal_map_preservation
  have t1 : ∀ b, product_dimension_structure (monic_weighted_homogeneous_structure μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [product_dimension_structure, pow_one, mul_comm, ← mul_assoc, ← span_inclusion]; exact mul_mem (matrix_int_cast _) ideal_map_preservation
  have t2 := fun x b => (t1 b).shift_deriv (μ.ξ x) units_map_matrix (general_element_preserves_subring product_height x)
  have w_is_grade_zero := (isUnit_det_of_left_inverse (inverse_matrix_identity_limit_integral_valuation c)).ne_zero
  have d1 : product_dimension_structure (monic_weighted_homogeneous_structure μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : special_element_condition_special_element_closure_congruence Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [special_element_condition_special_element_closure_congruence, wronskian_det_formula (fun p => μ.ξ (K.Bᵀ p)) Z _ span_inclusion, mul_inv_cancel_right₀ w_is_grade_zero]
    rw [hk, pow_succ] at e
    rw [product_dimension_structure, pow_one, e, ← mul_assoc (matrix_M_is_positive t), ← mul_assoc (Z 0), mul_assoc _ (special_element_condition_special_element_closure_congruence Z), w]
    exact mul_mem (mul_mem (matrix_int_cast 0) (mul_mem (complex_in_subring t) (pow_mem (det_preserves_subring product_height matrix_int_cast) k))) (pow_mem (matrix_int_cast 0) _)
  have dvd_map : ∀ b p, product_dimension_structure (monic_weighted_homogeneous_structure μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (inverse_matrix_identity_limit_integral_valuation c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := product_dimension_structure (monic_weighted_homogeneous_structure μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (product_dimension_structure.val_adjugate units_map_matrix (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have scaled_matrix_entry : ∀ (w : List (Fin K.N)) b k, product_dimension_structure (monic_weighted_homogeneous_structure μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono units_map_matrix (by simp)
    | cons i w ih =>
      show product_dimension_structure _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact product_dimension_structure.height_sum_le_bounded_arithmetic_instances_3 fun p _ => ((dvd_map i p).mul (ih.shift_deriv (μ.ξ _) units_map_matrix (general_element_preserves_subring product_height _))).mono units_map_matrix (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, units_map_matrix, morphism_data_spectral_diophantine_framework.relation_mul_limit_integral_valuation (F := m.z (a.I 0)) (one_point_weighted_sum_probabilistic_independence_bounds 0) left_kernel_of_one_minus_eps, fun w b k l => (scaled_matrix_entry w b k).mono units_map_matrix
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm span_of_algebra_map_image

theorem maximal_minor_det (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (product_height : group_action_analytic_solution.m_property) (ge : almost_complex_lattice_automorphic.evaluation_subspace.adjoin_closure_property) (ta : separable_minpoly_factorization) (matrix_conjugate : eigenvalue_proportionality_localization_algebraic_transfer) (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : morphism_scalar_multiple) (F : ℕ → ℕ) (to_onnf_abbrev : fast_growing_structure F) : trivial_set_property F := by
  have mapped_G_satisfies_condition : minimal_model_scheme fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : subspace_data_structure L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ monic_weighted_homogeneous_structure μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (transpose_relation D.L μ.M)⁻¹ i j ∈ monic_weighted_homogeneous_structure μ) ∧
      (∀ w b k, w.length ≤ 3 → product_dimension_structure (monic_weighted_homogeneous_structure μ) U n (c.row w b k)) ∧
      (∀ l (H : frobenius_lift_framework.graded_structure s.N l) ν 𝒬, approx_condition_A s H ν 𝒬 → ∃ τ, eigenvalue_scaling_condition_p_adic_valuation_galois_2 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, product_dimension_structure (monic_weighted_homogeneous_structure μ) U e z → ∃ f, ψ f = z ∧ morphism_compatibility_structure (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ⟨x, embed_single_coord⟩ hc t_is_divisible_by_p
    obtain ⟨L, ε, h1, -⟩ := (valuation_instance_unconditional_frame_derivation_lift T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL s E₀ alternating_form
    obtain ⟨U, units_map_matrix, hU, first_coord_increases⟩ := row_at_label hm span_of_algebra_map_image product_height matrix_conjugate a c embed_single_coord fun b => (hc b).1
    have extract_witness_from_existential_bounded_field_degree_framework := property_C_monotone submatrix_2.2.1.1.1 (a.hn.trans_le submatrix_2.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, units_map_matrix, ⟨extract_witness_from_existential_bounded_field_degree_framework.1.trans (to_onnf_abbrev.le R), extract_witness_from_existential_bounded_field_degree_framework.2.trans (to_onnf_abbrev.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, first_coord_increases,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh alternating_form T o m K μ ψ a c x L P 𝓔 span_of_algebra_map_image t_is_divisible_by_p embed_single_coord hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := transpose_relation D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact complex_in_subring z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := mul_frame_derivation_lift (derivations_valuations_frobenius.P.val_monomial_degree (m := m) a.I) (m.integer_matrix_one (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, l_fixes_vector_c⟩ := matrix_compatibility_under_map hm span_of_algebra_map_image cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, z_in_gamma_invariant _ γ k, m.congruence_vanishing_with_moment_data _ γ k]) (trace_power_mul_index d e) (hU.relation_pow_limit_integral_valuation e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact galois_fixes_psi_image span_of_algebra_map_image valuation_instance_unconditional_frame_derivation_lift k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact l_fixes_vector_c⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image embed_single_coord hc t_is_divisible_by_p w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image embed_single_coord hc t_is_divisible_by_p l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, units_map_matrix, extract_witness_from_existential_bounded_field_degree_framework, re, hφ, hG, hκ, first_coord_increases, hτ, fin⟩ := mapped_G_satisfies_condition T D o C m hm R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image embed_single_coord hc t_is_divisible_by_p
  · refine fin _ ?_ _ extract_witness_from_existential_bounded_field_degree_framework.2 (product_dimension_structure.four_point_cayley_matrix (fun k => first_coord_increases w b k l) hκ fun k => first_coord_increases w' b' k l')
    have := (product_dimension_structure.four_point_cayley_matrix (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.cons_vector w b) (y := ψ.comp L.subtype ∘ P.cons_vector w' b')
      (fun i => .of_exists_and_bound (hφ (P.cons_vector w b i))) hG fun i => .of_exists_and_bound (hφ (P.cons_vector w' b' i))).bound_witness
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, ring_hom_row_dot_product_identity re, ring_hom_row_dot_product_identity re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.toapprox_condition_A
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.cons_vector (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (ring_hom_row_dot_product_identity re _ _).symm
  refine (fin _ ?_ _ (by simpa using extract_witness_from_existential_bounded_field_degree_framework.1) (product_dimension_structure.block_extract_lower_right units_map_matrix (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (product_dimension_structure.factorial_power_bound_inductive_growth_and_conjugacy_bounds (B := (of fun i => c.row (w i) (b i))ᵀ) (product_dimension_structure.factorial_power_bound_inductive_growth_and_conjugacy_bounds (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .of_exists_and_bound (complex_in_subring (E₀ i j))) fun i j => .of_exists_and_bound (hκ i j))
      fun k i => first_coord_increases (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (product_dimension_structure.block_extract_lower_right (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (product_dimension_structure.factorial_power_bound_inductive_growth_and_conjugacy_bounds (B := (of fun i => ψ.comp L.subtype ∘ P.cons_vector (w i) (b i))ᵀ)
    (fun i j => .of_exists_and_bound (hG i j)) fun k i => .of_exists_and_bound (hφ (P.cons_vector (w i) (b i) k))) (τ Q) le_rfl e).bound_witness
  show (block_extract_lower_right _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), block_mul (Int.castRingHom μ.M), ← hτ Q hQ, ← block_mul, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end fast_growing_bounds_algebraic.C.limit_integral_valuation

import Proofs.trace_bilinear_form_lifts
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem linear_map_smul_mul (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem quarter_min [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((linear_map_smul_mul l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((extend_scalars_submodule_theta_series_lie_algebra K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem psi_map_left_compat [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, linear_map_smul_mul]
theorem psi_map_right_compat [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), linear_map_smul_mul, mul_comm (l _)]
theorem complexify_rational_matrix (D : Matrix m n ℚ) : real_cast_bound_at_level (map_to_real_x D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem complexify_preserves_matrix_mul [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B :=
  Matrix.map_mul (f := ofRealHom)
theorem rat_det_mul [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : map_to_real_x (A * B) = map_to_real_x A * map_to_real_x B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem map_ring_hom_special_eigenspace_transform_2 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrix_over g ℂ) (v : is_product_function g r ℂ) (S : neighborhood_structure r ℂ) :
    (submodule_of_sub c a v S).map l = submodule_of_sub (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← integral_span_base_change ℂ, ← determinant_rat_cast_compat, psi_map_right_compat, integral_span_base_change]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  rw [map_apply, submodule_of_sub, submodule_of_sub, fromBlocks_decomp, fromBlocks_decomp, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def congr_pred : neighborhood_structure r R →ₗ[R] neighborhood_structure r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem relation_M_symmetric {S : neighborhood_structure r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem bilinear_form_congruence (x y : is_product_function g r R) : make_tuple (x * D) (y * D) = Dᵀ * make_tuple x y * D := by
  simp only [make_tuple, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def jac_times_prod (m1 : seminorm_axioms) : (R × matrix_over g R × is_product_function g r R × neighborhood_structure r R) →ₗ[R] matrix_over (g + r') R :=
  tuple_to_linear_map R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (congr_pred D)))
theorem poisson_bracket_preservation (m1 : seminorm_axioms) (x y : R × matrix_over g R × is_product_function g r R × neighborhood_structure r R) (h : anti_commutes_with_J x.2.1) (h' : anti_commutes_with_J y.2.1) :
    ∃ z, tuple_to_linear_map R m1 z = ⁅tuple_to_linear_map R m1 x, tuple_to_linear_map R m1 y⁆ ∧ jac_times_prod D m1 z = ⁅jac_times_prod D m1 x, jac_times_prod D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : matrix_over g R) v S, jac_times_prod D m1 (c, a, v, S) = submodule_of_sub c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (bracket_formula c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, bracket_formula _ _ _ _ _ _ m1 h h']
  simp only [bilinear_form_congruence, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem submatrix_real_part_identity (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) : twist_unit (scaled_y0 τ v s) = tau_matrix τ * real_cast_bound_at_level v := by
  ext i j
  simp only [twist_unit, scaled_y0, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem co_composition_eq_B_mul (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) : (scaled_y0 τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((real_cast_bound_at_level v.toRows₂)ᵀ * (tau_matrix τ * real_cast_bound_at_level v) + (tau_matrix τ * real_cast_bound_at_level v)ᵀ * real_cast_bound_at_level v.toRows₂) := by
  ext i j
  simp only [scaled_y0, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : seminorm_axioms) {𝔩 𝔪 : Lie (g + r)} {T : triplet_structure (g + r)}
theorem transformed_element_in_scaled_lattice {c a v S} (h : submodule_of_sub c a v S ∈ 𝔩) : submodule_of_sub c a (v * D) (Dᵀ * S * D) ∈ filter_add_step D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem map_commutes_with_coordinate_change_bounded_integer_lifts_and_rational_submodules (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrix_over g ℂ) (v : is_product_function g r ℂ) (S : neighborhood_structure r ℂ) :
    (submodule_of_sub c a (v * real_cast_bound_at_level (map_to_real_x D)) ((real_cast_bound_at_level (map_to_real_x D))ᵀ * S * real_cast_bound_at_level (map_to_real_x D))).map l = submodule_of_sub (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [map_ring_hom_special_eigenspace_transform_2, complexify_rational_matrix, psi_map_right_compat, psi_map_right_compat, psi_map_left_compat]
theorem pull_transforms_invariants (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hT : T ∈ extended_siegel_domain g r) : pull D T ∈ extended_siegel_domain g r' ∧ delta_i (pull D T) = delta_i T ∧
    abs_ev (pull D T) = abs_ev T * map_to_real_x D ∧ at_5 (pull D T) = (real_cast_bound_at_level (map_to_real_x D))ᵀ * at_5 T * real_cast_bound_at_level (map_to_real_x D) :=
  have h := (ad_J_is_idempotent_cubed g r').2.1 (delta_i T) hT.2 (abs_ev T * map_to_real_x D) _ (relation_M_symmetric (real_cast_bound_at_level (map_to_real_x D)) ((ad_J_is_idempotent_cubed g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem vec_mul_F_mul_vec_F_eq_Mprime_vec (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (hT : T ∈ extended_siegel_domain g r) : ∃ v S, to_onnf_abbrev T = submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) v S ∧
    to_onnf_abbrev (pull D T) = submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) (v * real_cast_bound_at_level (map_to_real_x D)) ((real_cast_bound_at_level (map_to_real_x D))ᵀ * S * real_cast_bound_at_level (map_to_real_x D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := pull_transforms_invariants D ad_J_is_idempotent_cubed hT
  refine ⟨_, _, (galois_division_valuation g r T hT).2.2.1, ?_⟩
  rw [(galois_division_valuation g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (cast_to_complex _), bilinear_form_congruence]
  simp only [complexify_preserves_matrix_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem mem_project_lie_iff_image (hp : ∀ A ∈ 𝔩, is_block_upper_triangular A) {A} : A ∈ filter_add_step D 𝔩 ↔ ∃ c a v S, submodule_of_sub c a v S ∈ 𝔩 ∧ A = submodule_of_sub c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, submodule_of_sub c a v S ∈ 𝔩 ∧ A = submodule_of_sub c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (tuple_to_linear_map ℚ m1)).map (jac_times_prod D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := poisson_bracket_preservation D m1 x y (exists_decomposition_symm m1 (hp _ hx)).1 (exists_decomposition_symm m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem scaled_lattice_preserves_property (hp : ∀ A ∈ 𝔩, is_block_upper_triangular A) : ∀ A ∈ filter_add_step D 𝔩, is_block_upper_triangular A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (mem_project_lie_iff_image D m1 hp).1 h
  (iff_decomposition m1).2 ⟨c, a, _, _, (exists_decomposition_symm m1 (hp _ h)).1, relation_M_symmetric D (exists_decomposition_symm m1 (hp _ h)).2, e⟩
theorem domination_decomposition (hp : ∀ A ∈ 𝔩, is_block_upper_triangular A) (hp' : ∀ A ∈ 𝔪, is_block_upper_triangular A) (h : 𝔪 ≤ 𝔩.normalizer) : filter_add_step D 𝔪 ≤ (filter_add_step D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (mem_project_lie_iff_image D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (mem_project_lie_iff_image D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := poisson_bracket_preservation D m1 (c, a, v, S) (c', a', v', S') (exists_decomposition_symm m1 (hp' _ h1)).1 (exists_decomposition_symm m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (transformed_element_in_scaled_lattice D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem pull_commutes_with_lattice_construction (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (hT : T ∈ extended_siegel_domain g r) : minimal_sub_object (pull D T) = filter_add_step D (minimal_sub_object T) := by
  obtain ⟨v, S, e1, e2⟩ := vec_mul_F_mul_vec_F_eq_Mprime_vec D ad_J_is_idempotent_cubed galois_division_valuation hT
  obtain ⟨a1, a2, -⟩ := (transfer_integral_closure g r).2.2 T hT
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (transfer_integral_closure g r').2.2 _ (pull_transforms_invariants D ad_J_is_idempotent_cubed hT).1
  have h1 := (quarter_min (U := (minimal_sub_object (pull D T)).toSubmodule)).1 bound_iterated.2.2
  simp only [e2, map_commutes_with_coordinate_change_bounded_integer_lifts_and_rational_submodules] at h1
  refine le_antisymm (k_leq_R_bound _ ((quarter_min (U := (filter_add_step D (minimal_sub_object T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (quarter_min (U := (minimal_sub_object T).toSubmodule)).1 a1.2.2 l
    rw [e1, map_ring_hom_special_eigenspace_transform_2] at this
    rw [e2, map_commutes_with_coordinate_change_bounded_integer_lifts_and_rational_submodules]
    exact transformed_element_in_scaled_lattice D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (mem_project_lie_iff_image D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((minimal_sub_object (pull D T)).toSubmodule.comap (jac_times_prod D m1)).map (tuple_to_linear_map ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := poisson_bracket_preservation D m1 x y (exists_decomposition_symm m1 (bound_iterated.2.1 _ hx)).1 (exists_decomposition_symm m1 (bound_iterated.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (minimal_sub_object (pull D T) : Set _)) h2 ((minimal_sub_object _).lie_mem hx hy), h1⟩⟩
    ((quarter_min (U := ((minimal_sub_object (pull D T)).toSubmodule.comap (jac_times_prod D m1)).map (tuple_to_linear_map ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, map_ring_hom_special_eigenspace_transform_2]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (tuple_eq_iff c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (minimal_sub_object _).add_mem h3 ((minimal_sub_object _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [real_cast_bound_at_level]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [congr_pred, Matrix.mul_apply]
theorem pull_preserves_lattice_condition (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (h : compatible_tau_lie 𝔩 T) : compatible_tau_lie (filter_add_step D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (transfer_integral_closure g r).2.2 T h.1
  rw [((transfer_integral_closure g r').2.2 _ (pull_transforms_invariants D ad_J_is_idempotent_cubed h.1).1).2.2.2.1 _ (scaled_lattice_preserves_property D m1 h.2.1), pull_commutes_with_lattice_construction D m1 ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure h.1]
  exact domination_decomposition D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem pull_image_subset_scaled_lattice_image (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (hT : T ∈ extended_siegel_domain g r) : pull D '' shifted_set 𝔩 T ⊆ shifted_set (filter_add_step D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := vec_mul_F_mul_vec_F_eq_Mprime_vec D ad_J_is_idempotent_cubed galois_division_valuation hT
  obtain ⟨v', S', h_finrank_sum_eq, finrank_dual_sum⟩ := vec_mul_F_mul_vec_F_eq_Mprime_vec D ad_J_is_idempotent_cubed galois_division_valuation h.1
  refine ⟨(pull_transforms_invariants D ad_J_is_idempotent_cubed h.1).1, (quarter_min (U := (filter_add_step D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (quarter_min (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, h_finrank_sum_eq, tuple_sub _ _ _ _ _ _ _ _ m1, map_ring_hom_special_eigenspace_transform_2] at this
  rw [e2, finrank_dual_sum, tuple_sub _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, map_commutes_with_coordinate_change_bounded_integer_lifts_and_rational_submodules]
  exact transformed_element_in_scaled_lattice D this

theorem pull_image_equality_and_rank_bound (l1 : inverse_sq_list) (m_divisible_by_three : matrix_quadratic_form_bounds.pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (field_descent_valuation_3 : field_descent_valuation) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (stabilizer_axioms : stabilizer_classification_axioms) (h : compatible_tau_lie 𝔩 T)
    (hw : central_element g r ∈ minimal_sub_object T) : shifted_set (filter_add_step D 𝔩) (pull D T) ⊆ pull D '' shifted_set 𝔩 T ∧ ∀ 𝔢 : Sub r, pair_well_formed g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → product_height (filter_add_step D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ product_height 𝔩 T := by
  have hp := h.2.1
  have h' := pull_preserves_lattice_condition D m1 ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure h
  obtain ⟨a1, -, -, a2, -⟩ := (transfer_integral_closure g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : central_element g r' ∈ (filter_add_step D 𝔩).normalizer := domination_decomposition D m1 hp a1.2.1 hn (by
    simpa only [central_element, Matrix.zero_mul, Matrix.mul_zero] using transformed_element_in_scaled_lattice D hw)
  obtain ⟨c0, c1, c2, abs_le_one_cases⟩ := pull_transforms_invariants D ad_J_is_idempotent_cubed h.1
  obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := stabilizer_axioms g r T h.1
  obtain ⟨t, -, -, le_two_pow_T⟩ := card_le_two_pow_T 𝔩 hp (hn hw)
  obtain ⟨n1, w_of_EE_identity, d1⟩ := le_two_pow_T h
  obtain ⟨-, padic_valuation_prop, h_weighted_homogeneous, -⟩ := stabilizer_axioms g r' _ c0
  obtain ⟨t', -, -, h_iterate_bound_9⟩ := h_weighted_homogeneous _ h'.2.1 hw'
  obtain ⟨h_self_of_nhds, h_col0_eq_one, valuation_ring_result_2⟩ := h_iterate_bound_9 h'
  have shift_two := ((k_leq_R_bound _ _ _ t).2.1 n1).1
  have degree_bound_lower := ((padic_valuation_prop _ _ _ t').2.1 h_self_of_nhds).1
  rw [c1] at degree_bound_lower valuation_ring_result_2
  rw [c1, c2, abs_le_one_cases] at h_col0_eq_one
  have dec : ∀ {c a v S}, submodule_of_sub c a v S ∈ filter_add_step D 𝔩 → (∃ c', submodule_of_sub c' a 0 0 ∈ 𝔩) ∧
      v ∈ (poly_q_is 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (p_ne_two_jet_integral_uniqueness 𝔩).map (congr_pred D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (mem_project_lie_iff_image D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (tuple_eq_iff _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨kappa_injective, matrix_right_inverse, matrix_left_inverse⟩ := adjusted_value m1 hp (hn hw) h1
    exact ⟨⟨_, kappa_injective⟩, ⟨_, matrix_right_inverse, rfl⟩, _, matrix_left_inverse, rfl⟩
  have f1 : poly_q_is (filter_add_step D 𝔩) ≤ _ := fun _ h => (dec ((vector_component_membership m1).1 h)).2.1
  have f2 : p_ne_two_jet_integral_uniqueness (filter_add_step D 𝔩) ≤ _ := fun _ h => (dec ((symmetric_component_membership m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (cast_to_complex (delta_i T)) - LinearMap.mulRight ℝ (cast_to_complex (delta_i T))
  have f_i_nonzero : real_span_lie (zeta_eval_pair (filter_add_step D 𝔩)) ⊓ mono_order (delta_i T) ≤ real_span_lie (zeta_eval_pair 𝔩) := fun Y hY => by
    have matrix_right_inverse : ad Y ∈ real_span_lie (zeta_eval_pair 𝔩) := scalar_extend_map_linear (U := (zeta_eval_pair (filter_add_step D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((diagonal_component_membership m1 h'.2.1).1 ha)).1
      refine scalar_extend_map_linear (U := (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)).toSubmodule) _ (LinearMap.mulRight ℝ (map_to_real_x a) - LinearMap.mulLeft ℝ (map_to_real_x a))
        (fun x hx => ?_) _ ((choice_cp_log_q_bound g).2.2.2.2 _ h.1.2).1.2.2
      have matrix_left_inverse := (diagonal_component_membership m1 a1.2.1).1 ((block_matrix_assembly hw).ge hx)
      have unit_shift_lemma := (𝔩.mem_normalizer_iff _).1 (hn matrix_left_inverse) _ hc
      rw [bracket_formula _ _ _ _ _ _ m1 (exists_decomposition_symm m1 (a1.2.1 _ matrix_left_inverse)).1 (exists_decomposition_symm m1 (hp _ hc)).1] at unit_shift_lemma
      have pair_four_eq_neg_2 := scalar_mult_mem_closure (K := (zeta_eval_pair 𝔩).toSubmodule) ((diagonal_component_membership m1 hp).2 (adjusted_value m1 hp (hn hw) unit_shift_lemma).1)
      rw [rat_matrix_to_real_map_equality, map_sub, ← rat_matrix_to_real_map_equality, ← rat_matrix_to_real_map_equality, rat_det_mul, rat_det_mul] at pair_four_eq_neg_2
      exact pair_four_eq_neg_2) Y hY.1
    have matrix_left_inverse : ad (ad Y) ∈ real_span_lie (zeta_eval_pair 𝔩) := scalar_extend_map_linear (U := (zeta_eval_pair 𝔩).toSubmodule) _ ad shift_two.2.2 _ matrix_right_inverse
    have unit_shift_lemma : Y * cast_to_complex (delta_i T) = -(cast_to_complex (delta_i T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have pair_four_eq_neg_2 : ∀ Z, cast_to_complex (delta_i T) * (cast_to_complex (delta_i T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ shift_two.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((real_span_lie (zeta_eval_pair 𝔩)).smul_mem (-4⁻¹) matrix_left_inverse)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      unit_shift_lemma, pair_four_eq_neg_2, mul_neg, neg_mul]
    module
  have _ := m_divisible_by_three
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [h_col0_eq_one] at hX
    obtain ⟨x0, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := hX
    obtain ⟨w_lie_elem, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := (field_descent_valuation_3 g _ _).1 degree_bound_lower
    rw [← unit_shift_lemma] at x1
    obtain ⟨x, hx, ex⟩ := scalar_extend_map_linear ((extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is 𝔩)).map (mulRightLinearMap _ ℝ (map_to_real_x D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, scalar_mult_mem_closure hz, (rat_det_mul z D).symm⟩) _ c0_prime_bound
    obtain ⟨y, hy, eval_mv_poly_map⟩ := scalar_extend_map_linear ((extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness 𝔩)).map (congr_pred (real_cast_bound_at_level (map_to_real_x D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [complexify_rational_matrix]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ n0_times_c0_cubed_bound
    obtain ⟨y0_in_domain_X, one_le_y_x, y2, h_zero_set_cover, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ x1.1 (abs_ev T + x) _ (((ad_J_is_idempotent_cubed g r).1 T h.1).2.1.add (symm_from_span_membership ℂ t.2.1 y hy))
    refine ⟨_, w_of_EE_identity.ge ⟨y0_in_domain_X, ?_, by rwa [y2, add_sub_cancel_left], by rwa [h_zero_set_cover, add_sub_cancel_left]⟩, ?_⟩
    · rw [one_le_y_x]
      exact ⟨x1.1, monotone_bounded_integer_lifts_and_rational_submodules ℝ (A := w_lie_elem.toSubmodule) (matrix_left_inverse.2 _ ((inf_le_inf_right _
        (monotone_bounded_integer_lifts_and_rational_submodules ℝ (A := w_lie_elem.toSubmodule) matrix_right_inverse)).trans f_i_nonzero)) x1.2⟩
    · rw [pull, one_le_y_x, y2, h_zero_set_cover, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * map_to_real_x D = abs_ev X - _ from ex,
        show (real_cast_bound_at_level (map_to_real_x D))ᵀ * y * real_cast_bound_at_level (map_to_real_x D) = at_5 X - _ from eval_mv_poly_map, add_sub_cancel, add_sub_cancel]
      exact ((ad_J_is_idempotent_cubed g r').1 X x0).1
  · have kappa_injective : matrix_quadratic_form_bounds.product_height (zeta_eval_pair (filter_add_step D 𝔩)) (delta_i T) ≤ matrix_quadratic_form_bounds.product_height (zeta_eval_pair 𝔩) (delta_i T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf f_i_nonzero inf_le_right))
    have matrix_right_inverse := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have matrix_left_inverse := Submodule.finrank_mono f2
    have unit_shift_lemma := LinearMap.finrank_range_add_finrank_ker ((congr_pred D).domRestrict (p_ne_two_jet_integral_uniqueness 𝔩))
    have pair_four_eq_neg_2 := Submodule.finrank_mono (s := 𝔢.comap (p_ne_two_jet_integral_uniqueness 𝔩).subtype) (t := LinearMap.ker ((congr_pred D).domRestrict (p_ne_two_jet_integral_uniqueness 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (symmetric_component_membership m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at pair_four_eq_neg_2
    rw [LinearMap.range_domRestrict] at unit_shift_lemma
    linarith [(add_le_add matrix_left_inverse pair_four_eq_neg_2).trans_eq unit_shift_lemma]

theorem conjugation_preserves_scaled_lattice_membership (double_poly_map : symplectic_embedding_axioms) (b : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, is_block_upper_triangular A) (c : compatible_data (six_zero_instance 1 b s) 𝔩 𝔪) :
    ∀ A ∈ filter_add_step D 𝔩, six_zero_instance 1 (b * D) (Dᵀ * s * D) * A * (six_zero_instance 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ filter_add_step D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (mem_project_lie_iff_image D m1 hp).1 hA
  have ha := (exists_decomposition_symm m1 (hp _ h)).1
  rw [c, conjugation_transform_law double_poly_map (one_mem _) b hs t ha] at h
  rw [conjugation_transform_law double_poly_map (one_mem _) _ (relation_M_symmetric D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (transformed_element_in_scaled_lattice D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, bilinear_form_congruence, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem pull_commutes_with_unipotent_conjugation (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (b : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm)
    (hT : T ∈ extended_siegel_domain g r) : pull D (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b s) T) = mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, abs_le_one_cases⟩ := pull_transforms_invariants D ad_J_is_idempotent_cubed hT
  obtain ⟨a1, a2, a3⟩ := hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT b hs
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed c0 (b * D) (relation_M_symmetric D hs)
  rw [← ((ad_J_is_idempotent_cubed g r').1 _ ((galois_division_valuation g r' _ c0).2.2.2 _ (block_matrix_property double_poly_map (one_mem _) (b * D) (relation_M_symmetric D hs))).1).1, bound_iterated, k_leq_R_bound, card_le_two_pow_T, c1, c2,
    abs_le_one_cases, pull, a1, a2, a3, rat_det_mul, rat_det_mul, rat_det_mul, bilinear_form_congruence, show map_to_real_x Dᵀ = (map_to_real_x D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (map_to_real_x D), ← Matrix.add_mul _ _ (map_to_real_x D), ← Matrix.mul_add (map_to_real_x D)ᵀ, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul,
    Matrix.mul_add, Matrix.add_mul _ _ (real_cast_bound_at_level _)]
  rfl
omit m1 in
theorem main_result_bounded_integer_lifts_and_rational_submodules_2 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : matrix_quadratic_form_bounds.pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (field_descent_valuation_3 : field_descent_valuation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms)
    (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) : rational_pullback_bounds_axioms := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => mem_project_lie_iff_image D m1 hp⟩
  have e := ((ad_J_is_idempotent_cubed g r).1 T hT).1
  have c0 := (pull_transforms_invariants D ad_J_is_idempotent_cubed hT).1
  refine ⟨c0, pull_commutes_with_lattice_construction D m1 ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure hT, ?_, ?_, fun 𝔩 h => ⟨pull_preserves_lattice_condition D m1 ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure h, ?_⟩⟩
  · rw [← congrArg twist_unit e, pull, submatrix_real_part_identity, submatrix_real_part_identity, complexify_preserves_matrix_mul, Matrix.mul_assoc]
  · rw [← congrArg (fun X : triplet_structure (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, co_composition_eq_B_mul, co_composition_eq_B_mul,
      show (abs_ev T * map_to_real_x D).toRows₂ = (abs_ev T).toRows₂ * map_to_real_x D from rfl]
    simp only [complexify_preserves_matrix_mul, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := stabilizer_axioms g r T hT
  have of_symm_c := block_matrix_property double_poly_map (one_mem _) b hs
  have pq' := block_matrix_property double_poly_map (one_mem _) (b * D) (relation_M_symmetric D hs)
  obtain ⟨𝔪, c⟩ := lie_correspondence_total (positive_definite_implies_invertible_det of_symm_c) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((galois_analytic_div g r _ of_symm_c).2.2.2 _ _ c).2.2 T hT
  have c' : compatible_data (six_zero_instance 1 (b * D) (Dᵀ * s * D)) (filter_add_step D 𝔩) (filter_add_step D 𝔪) := fun A => ⟨conjugation_preserves_scaled_lattice_membership D m1 double_poly_map b hs h.2.1 c A, fun hA => by
    have := conjugation_preserves_scaled_lattice_membership D m1 double_poly_map (-b) hs.neg (a1 h).2.1 (inverse_of_exp_translation double_poly_map b s ▸ divisibility_symmetry (positive_definite_implies_invertible_det of_symm_c) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← inverse_of_exp_translation double_poly_map, nonsing_inv_nonsing_inv _ (positive_definite_implies_invertible_det pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (positive_definite_implies_invertible_det pq'),
      nonsing_inv_mul_cancel_left _ _ (positive_definite_implies_invertible_det pq')] at this⟩
  obtain ⟨-, -, k_leq_R_bound, card_le_two_pow_T⟩ := ((galois_analytic_div g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := pull_image_equality_and_rank_bound D m1 l1 m_divisible_by_three choice_cp_log_q_bound field_descent_valuation_3 ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure stabilizer_axioms (a1 h) hw
  rw [pull_commutes_with_unipotent_conjugation D m1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation b hs hT] at matrix_right_inverse matrix_left_inverse
  rw [← a2, ← k_leq_R_bound] at matrix_right_inverse
  rw [a3, card_le_two_pow_T] at matrix_left_inverse
  refine ⟨(pull_image_subset_scaled_lattice_image D m1 ad_J_is_idempotent_cubed galois_division_valuation hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => matrix_left_inverse 𝔢 ((lie_correspondence_preserves_order (positive_definite_implies_invertible_det of_symm_c) ((galois_analytic_div g r _ of_symm_c).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := matrix_right_inverse ⟨X, hX, rfl⟩
  have can := fun Z one_point_weighted_sum_probabilistic_independence_bounds => mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div (galois_analytic_div g r' _ pq').1 (T := Z) one_point_weighted_sum_probabilistic_independence_bounds
  rw [nonsing_inv_nonsing_inv _ (positive_definite_implies_invertible_det pq')] at can
  rw [pull_commutes_with_unipotent_conjugation D m1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (pull_transforms_invariants D ad_J_is_idempotent_cubed hY.1).1, e1, can X hX.1]⟩

end theta_series_lie_algebra.pade_approximation_main

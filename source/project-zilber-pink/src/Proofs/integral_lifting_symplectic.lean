import Proofs.block_tensor_integrality

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good multiplicative_submultiplicative chain_threshold_structure)
open theta_series_lie_algebra (submodule_of_sub make_tuple fromBlocks_2 six_zero_instance g_inverse_lipschitz is_product_function neighborhood_structure delta_i real_cast_bound_at_level fixes_low_vectors stabilizes_low_vectors)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

theorem inj_on_powers_of_nonroot {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem unit_rational_lifts_to_integral {u u' : sq_matrix n ℚ} (h : monotone_predicate_le 1 u) (h' : monotone_predicate_le 1 u') (i : u * u' = 1) : ∃ γ : gl_int n, int_vec_to_rat γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := inj_on_powers_of_nonroot (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem unit_rational_lifts_extended {β : matrix_over (g + r) ℚ} (h : monotone_predicate_le 1 β) (p : stabilizes_low_vectors β) : ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ omega_is_good γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (inj_on_powers_of_nonroot ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [theta_series_lie_algebra.low, Pi.single_apply] using congrFun (p.2 k) i
theorem unit_norm_lift {E : data_bundle_almost_complex_lattice_automorphic} {δ : gl_int E.n} (h : parabolic_automorphism_structure E.L (int_vec_to_rat δ)) {y} (m : y ∈ E.X) (m' : multiplicative_action_instance δ y ∈ E.X) : almost_complex_lattice_automorphic.preserves_structure E.L E.y₀ δ := by
  have sub : ∀ {δ : gl_int E.n}, parabolic_automorphism_structure E.L (int_vec_to_rat δ) → ∀ y ∈ E.X, multiplicative_action_instance δ y ∈ E.X → multiplicative_action_instance δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact parabolic_automorphism_structure.special_mu_set (by rw [gl_int_to_matrix_R, ← ring_hom_maps_integer_cast]; exact integrality_iff_real_cast.1 h) (gl_int_to_matrix_R_inv δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => inj_on_powers_of_nonroot ?_, (sub h y m m').antisymm fun z o => ⟨multiplicative_action_instance δ⁻¹ z, sub (h.action_preserves_membership (is_unit_inverse δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [multiplicative_action_instance, multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv δ).2, one_mulVec]
  · rw [multiplicative_action_instance, multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv δ).1, one_mulVec]
theorem sum_congruence_posdef {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, pos_def_symmetric p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem coeff_is_integral {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (map_int_poly_to_rat ℝ K * θ).PosDef)
    (p' : (map_int_poly_to_rat ℝ K' * θ).PosDef) : map_int_poly_to_rat ℝ (K⁻¹ * K') * θ = θ * map_int_poly_to_rat ℝ (K⁻¹ * K') := by
  have k : map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K = 1 := by rw [← matrix_map_rat_cast_mul, inverse_det_in_subring p, matrix_map_rat_cast_one]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (map_int_poly_to_rat ℝ K * θ).PosDef → map_int_poly_to_rat ℝ K * θ = -(θᵀ * map_int_poly_to_rat ℝ K) := fun s p => by
    rw [← pos_def_symmetric p, transpose_mul, ← pseudo_inverse_transpose, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [matrix_map_rat_cast_mul]
  linear_combination (norm := noncomm_ring) map_int_poly_to_rat ℝ K⁻¹ * t s' p' - map_int_poly_to_rat ℝ K⁻¹ * t s p * map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K' + k * θ * map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K' +
    map_int_poly_to_rat ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * map_int_poly_to_rat ℝ K'
theorem digit_weighted_with_piecewise_gamma (j : Fin r) (x y : vec_2 n ℚ) : (definable_x e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ definable_x e j *ᵥ y = 2⁻¹ * make_tuple (predicate_from_base_condition e x) (predicate_from_base_condition e y) j j := by
  rw [make_tuple, Matrix.sub_apply, ← transpose_apply ((predicate_from_base_condition e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, col_extract_matvec, col_extract_matvec, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure integral_fixed_point_structure (u : sq_matrix n ℚ) : Prop where
  hm : parabolic_automorphism_structure D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, poly_p D ℚ *ᵥ y = 0 → poly_p D ℚ *ᵥ u *ᵥ y = 0
  w : poly_p D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : map_int_poly_to_rat ℂ u *ᵥ μ₀ ∈ affine_set D μ₀
theorem nat_poly_bound_growth_bound_predicates : poly_p D ℚ *ᵥ D.w = D.w := (e_operators_on_grade_zero w_is_grade_zero).1
theorem w_is (x : vec_2 n ℚ) : ad D.L ℚ D.w *ᵥ x = poly_q D ℚ *ᵥ x + (2 : ℚ) • lie_adjoint_and_bilinear_forms D ℚ *ᵥ x := by
  conv_lhs => rw [← c_vertex_element (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from zero_ring_subsingleton x, show ad D.L ℚ D.w *ᵥ _ = _ from identity_map_ofReal x,
    show ad D.L ℚ D.w *ᵥ _ = _ from double_poly_map x]
  simp
def parameterized_level_map (F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ) (u : sq_matrix n ℚ) : matrix_over g ℚ := ∑ j, definable_x e j * u * F j
variable {u u' : sq_matrix n ℚ}
theorem integral_fixed_point_structure.iterated_power_tower_bounded_height_finiteness (q : integral_fixed_point_structure D μ₀ u) (i : u * u' = 1) (x : vec_2 n ℚ) : iterated_power_tower_bounded_height_finiteness D ℚ (u *ᵥ x) = iterated_power_tower_bounded_height_finiteness D ℚ x := by
  have : transpose_relation D.L ℚ *ᵥ D.w = transpose_relation D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (poly_q D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • lie_adjoint_and_bilinear_forms D ℚ *ᵥ u *ᵥ D.w)) (mul_W_is_zero (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), group_G_membership.1 (identity_map_ofReal _), group_G_membership.1 (double_poly_map _), smul_smul, zero_mulVec] at this
    rw [← c_vertex_element (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [unfolding_x, unfolding_x, vec_map_rat_cast_rat, show (u *ᵥ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.transpose_relation i]]
theorem integral_fixed_point_structure.property_z_monotone_in_R (q : integral_fixed_point_structure D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  eigenvector_separation fun v => by
    have := (alpha_kernel_eq_projection_kernel e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, alpha_kernel_eq_projection_kernel, q.hm.ad_linear_expansion i]
    exact eigenvector_separation fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (h₀ : μ₀ ∈ special_mu_set D)
include a h₀
include e in
theorem semiconj_map {γ : gl_int n} (h : preserves_structure D μ₀ (γ.1.map Int.cast)) : integral_fixed_point_structure D μ₀ (int_vec_to_rat γ) := by
  rw [← ring_hom_maps_integer_cast] at h
  generalize int_vec_to_rat γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : map_int_poly_to_rat ℂ u *ᵥ μ₀ ∈ affine_set D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (rational_matrix_map_compat ofRealHom u)⟩
  have hm : parabolic_automorphism_structure D.L u := integrality_iff_real_cast.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((map_rational_matrix_mulVec u s).symm.trans (h.2.2.1 _ (G_map_ring_hom (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := reduction_type_nonempty e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, map_mulVec_rational_matrix])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, poly_p D ℚ *ᵥ x = -D.w → poly_p D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(commutator_span x z).1, p, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from zero_ring_subsingleton z]; simp
  have hi : ∀ y, poly_p D ℚ *ᵥ y = 0 → poly_p D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := c_vertex_element (D := D) (ad D.L ℚ x *ᵥ poly_q D ℚ *ᵥ y)
    rw [k _ _ p, (commutator_span x _).2.1, p, (e_operators_on_grade_one (identity_map_ofReal y)).1, (e_operators_on_grade_one (identity_map_ofReal y)).2.1, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from identity_map_ofReal y, mulVec_zero] at d
    have s := add_mem (double_poly_map (D := D) (ad D.L ℚ x *ᵥ poly_q D ℚ *ᵥ y)) (double_poly_map y)
    rw [show y = lie_adjoint_and_bilinear_forms D ℚ *ᵥ ad D.L ℚ x *ᵥ poly_q D ℚ *ᵥ y + lie_adjoint_and_bilinear_forms D ℚ *ᵥ y - ad D.L ℚ x *ᵥ poly_q D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - c_vertex_element (D := D) y, mulVec_sub, fix _ s, hm.commutator_x, mulVec_sub, k _ _ p', (e_operators_on_grade_two s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, nat_poly_bound_growth_bound_predicates, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ} (hF : matrix_inverse_pair e F)
include hF
omit a h₀ in
theorem matrix_inverse_pair.ext {A A' : matrix_over g ℚ} (h : ∀ y, poly_p D ℚ *ᵥ y = 0 → A * predicate_from_base_condition e y = A' * predicate_from_base_condition e y) : A = A' := eigenvector_separation fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, col_extract_matvec]
  exact funext fun i => congrFun (congrFun (h _ (e_operators_on_grade_one (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem matrix_inverse_pair.from_matrix_block_congruence (j) : parameterized_level_map e F u * definable_x e j = definable_x e j * (u * poly_q D ℚ) := by
  rw [parameterized_level_map, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : integral_fixed_point_structure D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem matrix_inverse_pair.e2_product_positive (y) : parameterized_level_map e F u * predicate_from_base_condition e y = predicate_from_base_condition e (u *ᵥ poly_q D ℚ *ᵥ y) ∧ (poly_p D ℚ *ᵥ y = 0 → parameterized_level_map e F u * predicate_from_base_condition e y = predicate_from_base_condition e (u *ᵥ y)) := by
  have := (separation_iff_pointwise e (A := parameterized_level_map e F u) (x := y) (y := u *ᵥ poly_q D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.from_matrix_block_congruence]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← c_vertex_element (D := D) y, o, zero_add, mulVec_add, q.fix _ (double_poly_map y), map_add, (rho_decomposition_unique e a (pair_with_shift e a (double_poly_map y))).2.1, add_zero, ← this]
theorem matrix_inverse_pair.unit_inverse_in_group : (parameterized_level_map e F u)ᵀ * (∑ j, (definable_x e j * F j)ᵀ * -J (Fin g) ℚ * (definable_x e j * F j)) * parameterized_level_map e F u =
    ∑ j, (definable_x e j * F j)ᵀ * -J (Fin g) ℚ * (definable_x e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => matrix_bilinear_form_injective fun x y => ?_
  have o := fun x => (e_operators_on_grade_one (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (parameterized_level_map e F u), ← (hF.ad_double_root_element a).1 ⟨_, hF.from_matrix_block_congruence⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (separation_iff_pointwise e).1 ((hF.e2_product_positive a q _).2 (o _)), digit_weighted_with_piecewise_gamma]
  rw [eval_theta e a h₀ (o _) (o _), eval_theta e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.commutator_x, q.fix _ (ad_preserves_grading (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem matrix_inverse_pair.commutation_with (x) : parameterized_level_map e F u * prime_in_base_ring e x = prime_in_base_ring e (u *ᵥ x) * parameterized_level_map e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, volume_bound_measure e a h₀ x o, (hF.e2_product_positive a q y).2 o, volume_bound_measure e a h₀ _ (q.hi _ o), q.iterated_power_tower_bounded_height_finiteness i, ← q.hm.commutator_x, ← mulVec_smul, ← mulVec_sub,
    (hF.e2_product_positive a q _).2 (by rw [mulVec_sub, mulVec_smul, (commutator_span x y).1, o]; simp)]
theorem matrix_inverse_pair.rel (s : parameterized_level_map e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * six_zero_instance (parameterized_level_map e F u) (-predicate_from_base_condition e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • embed_to_r_vector e (u *ᵥ D.w)) =
    six_zero_instance (parameterized_level_map e F u) (-predicate_from_base_condition e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • embed_to_r_vector e (u *ᵥ D.w)) * e.ρ x := by
  have w := (four_point_cayley_matrix e a h₀ (u *ᵥ D.w)).trans (((a.l.seminorm_axioms_2 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.iterated_power_tower_bounded_height_finiteness i]; exact (((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((four_point_cayley_matrix e a h₀ _).symm.trans (rho_of_Dw e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (rho_decomposition_unique e a (rho_of_ad_product e a w (four_point_cayley_matrix e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.commutator_x, q.iterated_power_tower_bounded_height_finiteness i, show prime_in_base_ring e (u *ᵥ D.w) = 0 by rw [← (restrict_first_coords e a _).1, q.w, (rho_decomposition_unique e a (rho_of_Dw e a)).1], w_is, mulVec_add, mulVec_smul,
    q.fix _ (double_poly_map _), map_add, map_smul, (restrict_first_coords e a _).2.2, (rho_decomposition_unique e a (pair_with_shift e a (double_poly_map _))).2.1, ← (hF.e2_product_positive a q _).1] at k
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := k x
  have unit_shift_lemma := (k (poly_q D ℚ *ᵥ x)).2
  rw [(e_operators_on_grade_one (identity_map_ofReal x)).2.1, (rho_decomposition_unique e a (submatrix_is_type_A e a (identity_map_ofReal x))).2.2, vanishes_on_G_succ (k := 0) (identity_map_ofReal x), ← (hF.e2_product_positive a q _).1] at unit_shift_lemma
  rw [four_point_cayley_matrix e a h₀ x, matrix_conjugate a s _ _ _ _ _ (rho_decomposition_exists e a x).2.1, four_point_cayley_matrix e a h₀ (u *ᵥ x), q.iterated_power_tower_bounded_height_finiteness i, hF.commutation_with a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace matrix_right_inverse : predicate_from_base_condition e (u *ᵥ x) = parameterized_level_map e F u * predicate_from_base_condition e x - prime_in_base_ring e (u *ᵥ x) * -predicate_from_base_condition e (u *ᵥ D.w) + -iterated_power_tower_bounded_height_finiteness D ℚ x • -predicate_from_base_condition e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at matrix_right_inverse; linear_combination (norm := module) -matrix_right_inverse
  rw [matrix_right_inverse] at matrix_left_inverse ⊢
  congr 2
  simp only [make_tuple, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at matrix_left_inverse unit_shift_lemma ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • matrix_left_inverse - (2 : ℚ)⁻¹ • unit_shift_lemma
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : gl_int n, preserves_structure D μ₀ (γ.1.map Int.cast) → preserves_structure D μ₀ (γ⁻¹.1.map Int.cast) → congruent_mod_n N γ.1 1 →
    ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧ projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ) := by
  obtain ⟨F, hF⟩ := mul_inv_cancel_2 e a
  obtain ⟨s, hs⟩ := main_result e
  generalize hK : ∑ j, (definable_x e j * F j)ᵀ * -J (Fin g) ℚ * (definable_x e j * F j) = K
  have pd : ∀ μ ∈ affine_set D μ₀, (map_int_poly_to_rat ℝ K * cast_to_complex (delta_i (e.σ μ).1)).PosDef := fun μ m => by
    convert sum_congruence_posdef (neg_j_times_operator_posdef e a m) (E := fun j => map_int_poly_to_rat ℝ (definable_x e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show map_int_poly_to_rat ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change map_int_poly_to_rat ℝ _ * _ = _
    rw [matrix_map_rat_cast_mul _ (definable_x e j * F j), matrix_map_rat_cast_mul _ (-J _ ℚ), pseudo_inverse_transpose, mul_assoc, hF.realification_commutation_with_basis a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ affine_set D μ₀) => coeff_is_integral (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : matrix_over g ℚ)])
    (by simp) (pd μ m) (neg_j_times_operator_posdef e a m)
  obtain ⟨M, hM, h⟩ := infinitely_many_nonempty (commutant_commutation K (K⁻¹ * -J (Fin g) ℚ))
  have scalar_mul_preserves_valuation : IsLinearMap ℚ (parameterized_level_map e F) := ⟨by simp [parameterized_level_map, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [parameterized_level_map, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := infinitely_many_nonempty (and_of_null_sets (and_of_null_sets (linear_map_preserves_rationality scalar_mul_preserves_valuation hM) (linear_map_preserves_rationality (f := fun X : sq_matrix n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (and_of_null_sets
    (linear_map_preserves_rationality (f := fun X : sq_matrix n ℚ => predicate_from_base_condition e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (linear_map_preserves_rationality (f := fun X : sq_matrix n ℚ => embed_to_r_vector e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := semiconj_map e a h₀ A
  have q' := semiconj_map e a h₀ A'
  obtain ⟨i, i'⟩ := is_unit_inverse γ
  have c : monotone_predicate_le N (int_vec_to_rat γ - 1) := is_rational_divisible_int_matrix_minus_one c
  have c' : monotone_predicate_le N (int_vec_to_rat γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.over_morphism_component_properties (B := int_vec_to_rat γ⁻¹) (is_rational_int_matrix_cast _)).neg_2
  generalize int_vec_to_rat γ = u, int_vec_to_rat γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, monotone_predicate_le N (X - 1) → monotone_predicate_le M (parameterized_level_map e F X - 1) ∧ monotone_predicate_le 1 (parameterized_level_map e F X) ∧ monotone_predicate_le 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [scalar_mul_preserves_valuation.map_sub, show parameterized_level_map e F 1 = 1 by simpa [parameterized_level_map] using hF.1] at this
    exact ⟨this, by simpa using this.one_2.add is_rational_identity, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).one_2.add is_rational_identity⟩
  have pair_element : real_part_of_2i_mu (map_int_poly_to_rat ℂ u *ᵥ μ₀) = map_int_poly_to_rat ℝ u *ᵥ real_part_of_2i_mu μ₀ := functions_equal_if_all_rationals_agree fun φ => by
    rw [map_mulVec_rational_matrix]
    exact .trans (by rw [mulVec_smul]; rfl) (map_mulVec_rational_matrix (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : parameterized_level_map e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.unit_inverse_in_group a h₀ q
    have k' := mul_eq_one_comm.1 (inverse_det_in_subring (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.e2_product_positive a q' y).2 o, (hF.e2_product_positive a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, real_linear_map_moment_identity e a m, real_linear_map_moment_identity e a q.mem, pair_element, map_mulVec_rational_matrix, hF.commutation_with a h₀ q i])
    linear_combination (norm := noncomm_ring) (parameterized_level_map e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (parameterized_level_map e F u)ᵀ * k' * J (Fin g) ℚ * parameterized_level_map e F u)
  have b := (h3 _ c).neg_2
  have d := (h4 _ c).submatrix_2 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(rho_decomposition_unique e a (rho_of_Dw e a)).2.1, sub_zero] at b
  rw [(rho_decomposition_unique e a (rho_of_Dw e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := unit_rational_lifts_extended (by simpa using monotone_predicate_le.add (q_divisibility_of_construction (h1 _ c).1.one_2 b.one_2 ((b.one_2.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).sub_2 ((((b.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties b.one_2).submatrix_2 _).mono 1 (by simp)))) is_rational_identity)
    ((((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).2 ⟨_, sp, -predicate_from_base_condition e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • embed_to_r_vector e (u *ᵥ D.w), (rho_decomposition_exists e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := unit_rational_lifts_to_integral (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.property_z_monotone_in_R e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) u := ⟨e2 ▸ q.property_z_monotone_in_R e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, unit_norm_lift (fun x => eigenvector_separation fun y => ?_) (sigma_mu_in_BX e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← operator_factorization, ← R.property_z_monotone_in_R, q.hm.commutator_x]
  · convert (sigma_mu_in_BX e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [multiplicative_action_instance, ← ring_hom_maps_integer_cast, ← mulVec_smul, ← gram_matrix_analysis_matrix_tools e m, ← gram_matrix_analysis_matrix_tools e q.mem, pair_element, mulVec_mulVec, ← matrix_map_rat_cast_mul, R.1]
end automorphic_transfer_framework.ideal_saturation_main_theorems

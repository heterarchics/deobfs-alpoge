import Proofs.direct_sum_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.jordan_homomorphism_decomposition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function structured_decomposition_partition
open W (irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom real_part_of_2i_mu)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset bool_flag_fin4)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (map_ofReal_preserves map_ofReal_preserves_action exists_inverse_pair_acting_on_y0 congruence_element_maps_to_group map_ofReal_inverse)
section
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : vec_2 D.n ℝ} {x y : vec_2 H.n ℝ}
structure structure_jordan_hom_data (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : vec_2 D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  cast_vec_int_to_rat : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace structure_jordan_hom_data
variable (h : structure_jordan_hom_data H D φ z)
include h
theorem pm (y : vec_2 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.embed_right_real (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.embed_right_real y := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ad_complex_lifts_real, ← mapMatrix_mul, ← mapMatrix_mul, ad_additive_adjoint_structure_constants, Matrix.add_mul, h.hom, h.cast_vec_int_to_rat, add_zero]
  intertwine_smul _ (intertwine_sub (intertwine_smul I a) (intertwine_pow_two a))
theorem intertwining_annihilates_z (y : vec_2 H.n ℝ) : D.embed_right_real (φ *ᵥ y + z) *ᵥ unit_conjugate z = (0 : ℂ) • unit_conjugate z := by
  rw [matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (φ *ᵥ y), mulVec_mulVec, h.cast_vec_int_to_rat, zero_mulVec, neg_zero, ad_self_zero, add_zero, eq_real_to_complex, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := intertwine_inverse (intertwine_add (intertwine_mul (h.pm x) (h.pm y)) (intertwine_mul (intertwine_sub intertwine_one (h.pm x)) (intertwine_sub intertwine_one (h.pm y))))
    (((arc_relation_property_instance D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((arc_relation_property_instance H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, intertwining_data_cone_pullback_descent.intertwining_affine, mulVec_add, (eigenvector_decomposition_complex (h.intertwining_annihilates_z x)).1, intertwine_mat_vec (h.pm x), mulVec_smul, ← intertwine_mat_vec k]
  simp
theorem tempered_analytic_functions (k : domain_regular_axiom) {f : vec_2 D.n ℝ → ℂ} (a : f ∈ D.tempered_analytic_functions) : (fun y => f (φ *ᵥ y + z)) ∈ H.tempered_analytic_functions := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ zero_mem_V)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co zero_mem_V hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co zero_mem_V hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem opaque_decomposition_existence : structure_jordan_hom_data H (bool_flag_fin4 (h.mem _ zero_mem_V)) φ z := ⟨h.hom, h.cast_vec_int_to_rat, fun y hy => (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X _).ge (h.mem y hy)⟩
end structure_jordan_hom_data

theorem jordan_hom_nonvanishing_function_existence (cn : image_density_property) (hz : z ∈ D.X) : ∃ u ∈ D.tempered_analytic_functions, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, uniformly_expressible_family D g →
    u (g *ᵥ y) * real_part_of_2i_mu D g y = real_part_of_2i_mu (bool_flag_fin4 hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_inverse_pair_acting_on_y0 hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.b_matrix_equality_from_gamma]
  have j : ∀ M y, (bool_flag_fin4 hz).twisted_determinant M y = D.twisted_determinant (i.matrix_conjugate M) (G' *ᵥ y) := fun M y => (i.twisted_determinant (m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (bool_flag_fin4 hz).twisted_determinant M y * real_part_of_2i_mu D G' y = D.twisted_determinant (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← bilinear_form_group_action_transform r' m, i.conjugation_map_apply, mul_assoc, map_ofReal_inverse e, mul_one]
  exact ⟨real_part_of_2i_mu D G', matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (map_ofReal_preserves r'.1) _ m _ (map_ofReal_preserves_action r' m)).1, fun g p =>
    (bilinear_form_group_action_transform p m _).symm.trans (o y m _).symm⟩⟩

theorem jordan_hom_identity_action_trivial (cn : image_density_property) (hz : z ∈ D.X) : real_part_of_2i_mu D 1 z = 1 := by
  rw [real_part_of_2i_mu, Matrix.map_one _ ofReal_zero ofReal_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn hz]
theorem co_diag_zero : D.co z z = 0 := by
  rw [data_bundle_almost_complex_lattice_automorphic.co, (eigenvector_decomposition_complex (s := 0) (by rw [matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, ad_self_zero, eq_real_to_complex, map_zero, zero_smul])).1]; simp

theorem of_card_le_r (cn : image_density_property) {t₀ t u v : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = unit_conjugate u + I • unit_conjugate v) (wronskian_growth_bound : ad D.L ℝ u * φ = 0) (matrix_map_subtype : ad D.L ℝ v * φ = 0) (a : is_good_transform D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : real_part_of_2i_mu D g (φ *ᵥ x + t) = real_part_of_2i_mu D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, shift_two, degree_triple⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound arc_relation_property_instance eventual_algebraicity_holds m
  have w_of_EE_identity : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, Matrix.add_mul, Matrix.smul_mul, ad_complex_lifts_real, ad_complex_lifts_real, ← mapMatrix_mul, ← mapMatrix_mul, wronskian_growth_bound, matrix_map_subtype, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have w_of_WEx_identity : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(map_ofReal_preserves a).2, w, mulVec_add, mulVec_smul, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, f u wronskian_growth_bound, f v matrix_map_subtype]
  have e1 : matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E, data_bundle_almost_complex_lattice_automorphic.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, w_of_EE_identity]; simp
  have e2 : matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (φ *ᵥ y + t) :=
    intertwine_add (intertwine_add intertwine_one w_of_WEx_identity) (intertwine_smul _ (intertwine_pow_two w_of_WEx_identity))
  generalize matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D (φ *ᵥ y + t) = N at n1 shift_two degree_triple e1 e2
  have k : ∀ M y, D.twisted_determinant (N * M) y = D.twisted_determinant M y := fun M y => by rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, ← mul_assoc _ N, degree_triple]
  have d : ∀ y, unit_conjugate (φ *ᵥ y + t) - N *ᵥ unit_conjugate (φ *ᵥ y + t₀) = unit_conjugate t - N *ᵥ unit_conjugate t₀ := fun y => by
    rw [intertwining_data_cone_pullback_descent.intertwining_affine, intertwining_data_cone_pullback_descent.intertwining_affine, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (unit_conjugate (φ *ᵥ y)) *ᵥ unit_conjugate s = 0 := fun e y => by
    rw [ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, e, zero_mulVec, neg_zero, eq_real_to_complex, map_zero]
  have r : ∀ y, D.embed_right_real (φ *ᵥ y + t) *ᵥ (unit_conjugate t - N *ᵥ unit_conjugate t₀) = D.embed_right_real t *ᵥ (unit_conjugate t - N *ᵥ unit_conjugate t₀) := fun y => by
    have := n1.2 (unit_conjugate (φ *ᵥ y))
    rw [show N *ᵥ unit_conjugate (φ *ᵥ y) = unit_conjugate (φ *ᵥ y) by rw [mat_vec_mul_commutes_real_embedding, mulVec_mulVec, e1]] at this
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, intertwining_data_cone_pullback_descent.intertwining_affine, ← mat_vec_mul_commutes_real_embedding, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_sub, o c, intertwine_mat_vec this.symm, o c₀, mulVec_zero, sub_zero, zero_add, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
  have p := shift_two.2
  rw [b, d] at p
  have q : D.embed_right_real (φ *ᵥ y + t) *ᵥ (unit_conjugate t - N *ᵥ unit_conjugate t₀) = I • (unit_conjugate t - N *ᵥ unit_conjugate t₀) := by
    rw [← p, mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_eq_I_smul_galois_analytic_approximation_2 m, smul_mulVec]
  have := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.cocycle_multiplicativity arc_relation_property_instance eventual_algebraicity_holds m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (eigenvector_decomposition_complex ((r x).trans ((r y).symm.trans q))).2, ← (eigenvector_decomposition_complex q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn m₀, mul_one] at this
  exact this.symm

theorem negative_definiteness_on_X (hz : z ∈ D.X) {v : vec_2 D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v < 0 := by
  have := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem jordan_hom_positive_scalar {q : ℝ} (h : intertwining_data_cone_pullback_descent H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := negative_definiteness_on_X (h.mem _ zero_mem_V) (v := φ *ᵥ H.y₀) (by rw [intertwine_mat_vec (h.intertwining_ad_shifted _), ad_self_zero, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.transpose_relation, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (negative_definiteness_on_X zero_mem_V (ad_self_zero _) n).le
end

section
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : gl_int D.n}
theorem fixed_point_in_eq_locus (f : ∀ t, ad D.L ℚ t * φ = 0 → int_vec_to_rat γ *ᵥ t = t) (t : vec_2 D.n ℝ) (c : ad D.L ℝ t * map_to_real_x φ = 0) : gl_int_to_matrix_R ℝ γ *ᵥ t = t :=
  (real_span_le_iff (U := LinearMap.eqLocus (map_int_to_rat γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (gl_int_to_matrix_R ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : map_int_to_rat γ *ᵥ x = x) => show gl_int_to_matrix_R ℝ γ *ᵥ int_to_rat_coe x = int_to_rat_coe x by rw [← zeta_first_n_coords, coe_matrix_vecMul_commute, e]) (toR_mem_span_toR.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (ad_map_linear_eq (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← coe_matrix_vecMul_commute, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem eval_shifted_matrix_function (s : irreducibility_and_nonzero H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← intertwine_mat_vec (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem q_vanishes_beyond_n (s : irreducibility_and_nonzero H) {q : ℚ} (n : φ = 0) (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => M_nonsingular (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {E : Fin m → data_bundle_almost_complex_lattice_automorphic} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : vec_2 D'.n ℝ} {y : vec_2 D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def trace_sequence (y : vec_2 D.n ℝ) : vec_2 D'.n ℝ := map_to_real_x α *ᵥ (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y) + z
theorem Q_a_le_J (y x) : map_to_real_x α *ᵥ (map_to_real_x (ι j) *ᵥ x + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)) + z = map_to_real_x (α * ι j) *ᵥ x + trace_sequence π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, rat_det_mul, add_assoc, trace_sequence]
variable (π ι j) in
theorem bound_qa_le_j_negation_vector_bounds_3 (y) : map_to_real_x α *ᵥ y + z = map_to_real_x (α * ι j) *ᵥ map_to_real_x (π j) *ᵥ y + trace_sequence π ι α z j y := by rw [← Q_a_le_J, add_sub_cancel]
variable (c : direct_sum_decomposition D E π ι)
include c
theorem projection_recovery (x y) : map_to_real_x (π j) *ᵥ (map_to_real_x (ι j) *ᵥ x + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (map_to_real_x (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem cross_projection_vanishes {i} (n : i ≠ j) (x y) : map_to_real_x (π i) *ᵥ (map_to_real_x (ι j) *ᵥ x + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)) = map_to_real_x (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (map_to_real_x (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem p_adic_span_submodule (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.matrix_left_inverse, mulVec_mulVec, c.o, one_mulVec]
variable (h : structure_jordan_hom_data D D' (map_to_real_x α) z)
include h
theorem main_result_step_two {u} (e : map_to_real_x (π j) *ᵥ u = 0) : ad D'.L ℝ (map_to_real_x α *ᵥ u) * map_to_real_x (α * ι j) = 0 := by
  rw [rat_det_mul, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.action_intertwines_real, e, ad_zero_simultaneous_diagonalization_lie, Matrix.mul_zero, Matrix.mul_zero]
theorem c_k_in_T (j y) : ad D'.L ℝ (trace_sequence π ι α z j y) * map_to_real_x (α * ι j) = 0 := by
  rw [trace_sequence, ad_additive_adjoint_structure_constants, Matrix.add_mul, main_result_step_two c h (by simpa using projection_recovery c (j := j) 0 y), rat_det_mul, ← Matrix.mul_assoc, h.cast_vec_int_to_rat, Matrix.zero_mul, add_zero]
theorem image_in_domain (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : map_to_real_x (α * ι j) *ᵥ x + trace_sequence π ι α z j y ∈ D'.X := by
  rw [← Q_a_le_J]; exact h.mem _ ((c.embed_single_slice hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * transpose_relation D'.L ℚ * (α * ι j) = q • transpose_relation (E j).L ℚ)
include l k
theorem structural_property_of_decomposition (n : α * ι j ≠ 0) : intertwining_data_cone_pullback_descent (E j) D' (map_to_real_x (α * ι j)) (trace_sequence π ι α z j D.y₀) q :=
  homomorphism_existence (eval_shifted_matrix_function (c.s j) (p_adic_span_submodule c l j) n) (p_adic_span_submodule c l j) (fun x => by rw [← coe_matrix_vecMul_commute, mulVec_mulVec, c_k_in_T c h, zero_mulVec]) (image_in_domain c h zero_mem_V) k
theorem twisted_form_nonneg : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (q_vanishes_beyond_n (c.s j) n k).ge
  · exact_mod_cast (jordan_hom_positive_scalar (structural_property_of_decomposition c h l k n) (c.s j).1).le
theorem one_2 (cn : image_density_property) (property_downward : descent_approximation_framework.joint_property_prop) (bs : D'.y₀ = map_to_real_x α *ᵥ D.y₀ + z) {γ : gl_int D'.n} {δ : gl_int (E j).n} {a b n : ℕ} (ad_orthogonality : (b : ℝ) * q = a)
    (bounded_of_succ : D'.n ≤ n) (g : γ ∈ D'.tag_of 3) (d : δ ∈ (E j).tag_of 3) (e : int_vec_to_rat γ * (α * ι j) = α * ι j * int_vec_to_rat δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → int_vec_to_rat γ *ᵥ t = t) (hy : y ∈ D.X) :
    gl_int_to_matrix_R ℝ γ *ᵥ (map_to_real_x α *ᵥ y + z) = map_to_real_x α *ᵥ (map_to_real_x (ι j) *ᵥ multiplicative_action_instance δ (map_to_real_x (π j) *ᵥ y) + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)) + z ∧
      real_part_of_2i_mu D' (gl_int_to_matrix_R ℝ γ) (map_to_real_x α *ᵥ y + z) ^ (b * n.factorial) = real_part_of_2i_mu (E j) (gl_int_to_matrix_R ℝ δ) (map_to_real_x (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := commutant_lifts_to_real (D := E j) (D' := D') e
  refine ⟨by rw [Q_a_le_J, bound_qa_le_j_negation_vector_bounds_3 π ι j]; exact lift_vector_action ⟨e', fixed_point_in_eq_locus f _ (c_k_in_T c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [q_vanishes_beyond_n (c.s j) n0 k, Rat.cast_zero, mul_zero] at ad_orthogonality
    rw [show gl_int_to_matrix_R ℝ γ = 1 from max_bound_bounded_arithmetic_instances_3_2 fun v => (fixed_point_in_eq_locus f v (by
      rw [show map_to_real_x (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, jordan_hom_identity_action_trivial cn (h.mem y hy), Nat.cast_eq_zero.1 ad_orthogonality.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = map_to_real_x (α * ι j) *ᵥ (E j).y₀ + trace_sequence π ι α z j D.y₀ := by rw [bs, bound_qa_le_j_negation_vector_bounds_3 π ι j, c.b j]
  have hx := ad_mul_vec_swap_right (c.h j) hy
  have one_le_y_x := (c.embed_single_slice hy j).mem _ zero_mem_V
  obtain ⟨u, v, w⟩ := M_of (D.co D.y₀ (map_to_real_x (ι j) *ᵥ (E j).y₀ + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)))
  have o := co_intertwining (c.h j) zero_mem_V one_le_y_x
  rw [projection_recovery c, ← c.b j, co_diag_zero, w, mulVec_add, mulVec_smul, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding] at o
  rw [bound_qa_le_j_negation_vector_bounds_3 π ι j, of_card_le_r cn (c_k_in_T c h j _) (c_k_in_T c h j y) b' (image_in_domain c h hy _ zero_mem_V) (image_in_domain c h zero_mem_V _ hx) (image_in_domain c h hy _ hx)
    (u := map_to_real_x α *ᵥ u) (v := map_to_real_x α *ᵥ v) (by rw [bs, ← Q_a_le_J, h.co zero_mem_V one_le_y_x, w, mulVec_add, mulVec_smul, mat_vec_mul_commutes_real_embedding, mat_vec_mul_commutes_real_embedding])
    (main_result_step_two c h (funext fun i => by simpa [unit_conjugate] using congrArg re (congrFun o.symm i)))
    (main_result_step_two c h (funext fun i => by simpa [unit_conjugate] using congrArg im (congrFun o.symm i))) (congruence_element_maps_to_group (la g)).1 (fixed_point_in_eq_locus f)]
  exact weighted_trace (structural_property_of_decomposition c h l k n0) cn b' ad_orthogonality g (teichmuller_downward property_downward (c.s j) (eval_shifted_matrix_function (c.s j) (p_adic_span_submodule c l j) n0) (p_adic_span_submodule c l j) g e fun y t => group_action_preserves_subset (la d) t)
    ⟨e', fixed_point_in_eq_locus f _ (c_k_in_T c h j _)⟩ bounded_of_succ hx
omit l k in
theorem all (cn : image_density_property) {K : Subgroup (gl_int D'.n)} (submonoid_element_is_nonsingular : ∀ β ∈ K, uniformly_expressible_family D' (gl_int_to_matrix_R ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → gl_int D'.n}
    {δ : ∀ j, gl_int (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).tag_of 3) (o : ∀ j, ∀ y ∈ D.X, gl_int_to_matrix_R ℝ (γ j) *ᵥ (map_to_real_x α *ᵥ y + z) =
      map_to_real_x α *ᵥ (map_to_real_x (ι j) *ᵥ multiplicative_action_instance (δ j) (map_to_real_x (π j) *ᵥ y) + (y - map_to_real_x (ι j) *ᵥ map_to_real_x (π j) *ᵥ y)) + z ∧
      real_part_of_2i_mu D' (gl_int_to_matrix_R ℝ (γ j)) (map_to_real_x α *ᵥ y + z) ^ b = real_part_of_2i_mu (E j) (gl_int_to_matrix_R ℝ (δ j)) (map_to_real_x (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, map_to_real_x (π j) *ᵥ x = if j ∈ s then multiplicative_action_instance (δ j) (map_to_real_x (π j) *ᵥ y) else map_to_real_x (π j) *ᵥ y) ∧
      gl_int_to_matrix_R ℝ β *ᵥ (map_to_real_x α *ᵥ y + z) = map_to_real_x α *ᵥ x + z ∧
      real_part_of_2i_mu D' (gl_int_to_matrix_R ℝ β) (map_to_real_x α *ᵥ y + z) ^ b = ∏ j ∈ s, real_part_of_2i_mu (E j) (gl_int_to_matrix_R ℝ (δ j)) (map_to_real_x (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [gl_int_to_matrix_R_one, one_mulVec], by rw [gl_int_to_matrix_R_one, jordan_hom_identity_action_trivial cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, bound_iterated, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) bound_iterated, _, (c.embed_single_slice hx j).mem _ (group_action_preserves_subset (la (d j)) (ad_mul_vec_swap_right (c.h j) hx)), fun i => ?_,
      by rw [gl_int_to_matrix_R_mul, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [projection_recovery c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [cross_projection_vanishes c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, real_part_of_2i_mu, gl_int_to_matrix_R_mul, mapMatrix_mul, bilinear_form_group_action_transform (submonoid_element_is_nonsingular β bound_iterated) (h.mem y hy)]
      rfl
omit k in
theorem index_type_constructor (cn : image_density_property) (proj_second_component : domain_regular_axiom) (property_downward : descent_approximation_framework.joint_property_prop) {M b n T W : ℕ} (block_matrix_type : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (real_inner_product_compatibility : ∀ j, (α * ι j)ᵀ * transpose_relation D'.L ℚ * (α * ι j) = q j • transpose_relation (E j).L ℚ) (ad_orthogonality : ∀ j, (b : ℝ) * q j = a j) (bounded_of_succ : D'.n ≤ n)
    (sum_selected_in_T : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (gl_int D.n)} (t : ∀ β ∈ Γ, preserves_structure D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).tag_of 3,
      map_int_to_rat δ * π j = π j * map_int_to_rat β ∧ ∃ γ ∈ D'.tag_of M, int_vec_to_rat γ * (α * ι j) = α * ι j * int_vec_to_rat δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → int_vec_to_rat γ *ᵥ t = t)
    {Ξ : Set (vec_2 D.n ℝ)} (s : Ξ ⊆ D.X) (theta_specialization : ∀ j, ∃ g ∈ integral_dependence_pred (E j) ((E j).tag_of 3) W, ∀ y ∈ Ξ, g (map_to_real_x (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.smooth_decay_condition G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.symplectic_change_of_basis M (b * n.factorial * W * w) f →
      poly_degree_bound_structure D Γ 1 (T * W * w) fun y => G y ^ w * f (map_to_real_x α *ᵥ y + z) := by
  choose g g1 g2 using theta_specialization
  obtain ⟨u, u1, double_submodule_via_product⟩ := jordan_hom_nonvanishing_function_existence cn (h.mem _ zero_mem_V)
  have G : ((fun y => u (map_to_real_x α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (map_to_real_x (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D := mul_mem (pow_mem (h.tempered_analytic_functions proj_second_component u1) _) (prod_mem fun j _ => pow_mem (function_space_pullback (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => swap_flag.2 ⟨mul_mem (s := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D) (pow_mem G w) (h.tempered_analytic_functions proj_second_component p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (double_submodule_via_product _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose using (t β i).2
  obtain ⟨β', bound_iterated, x, hx, e1, e2, g_inverse_lipschitz⟩ := all c h.opaque_decomposition_existence cn (K := D'.tag_of M) (fun β i => congruence_element_maps_to_group (la (gamma_membership_preserved _ i))) i_two_ge_one d (fun j y hy =>
    one_2 c h.opaque_decomposition_existence l (real_inner_product_compatibility j) cn property_downward rfl (ad_orthogonality j) bounded_of_succ (gamma_membership_preserved _ (set_antitone_in_M block_matrix_type (i_two_ge_one j))) (d j) (inv_gamma_mul_eq_one j) (iterate_three_eq_compose j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = multiplicative_action_instance β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.eval_gamma_decomposition (t β i).1 r hy).symm)
  replace e2 : gl_int_to_matrix_R ℝ β' *ᵥ (map_to_real_x α *ᵥ y + z) = map_to_real_x α *ᵥ multiplicative_action_instance β y + z := e2
  have f1 : f (gl_int_to_matrix_R ℝ β' *ᵥ (map_to_real_x α *ᵥ y + z)) = D'.twisted_determinant (integer_cast_bound_at_level D' β') _ ^ _ * _ := p.2 β' bound_iterated _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((double_submodule_via_product _ (h.mem y hy)).2 _ (congruence_element_maps_to_group (la bound_iterated)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) g_inverse_lipschitz)
  have l_fixes_vector_c := fun j => (g1 j).2 _ (d j) _ (ad_mul_vec_swap_right (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, l_fixes_vector_c, c.norm_gamma_product_formula r hy, ← e2, f1]
  simp only [eq_map_of_real, real_part_of_2i_mu] at f2 ⊢
  generalize D'.twisted_determinant _ (map_to_real_x α *ᵥ y + z) = J at f2 ⊢
  have bracket_mul_vec_commute_phi : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (sum_selected_in_T j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← bracket_mul_vec_commute_phi]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end fast_growing_bounds_algebraic.irreducible_triple_structure.jordan_homomorphism_decomposition

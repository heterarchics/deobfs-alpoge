import Proofs.symplectic_block_embedding
import Proofs.intertwining_eigenspace
import Proofs.descent_approximation
import Proofs.polynomial_growth_subring
import Proofs.lie_algebra_ad_stability
import Proofs.lie_commutator_heights

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open Filter Topology
section
variable {g : ℕ} {τ σ : triplet_structure g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem J_real_equals_complex : real_cast_bound_at_level (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem symm_tau_J_relations (h : τ.IsSymm) : (extract_row_from_torus τ)ᴴ * J (Fin g) ℂ = tau_matrix (conjugate_tau τ) ∧ (extract_row_from_torus τ)ᵀ * J (Fin g) ℂ = tau_matrix τ := by
  have : τᴴ = conjugate_tau τ := by rw [conjTranspose, h.eq]; rfl
  rw [extract_row_from_torus, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [tau_matrix]
theorem dual_map_difference (σ τ : triplet_structure g) : tau_matrix σ * extract_row_from_torus τ = τ - σ := by rw [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem span_covers_top (h : τ ∈ symm_implies g) : real_cast_bound_at_level (cast_to_complex τ) * real_cast_bound_at_level (cast_to_complex τ) = -1 ∧ real_cast_bound_at_level (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ ∧ tau_matrix τ * real_cast_bound_at_level (cast_to_complex τ) = -I • tau_matrix τ ∧
    tau_matrix (conjugate_tau τ) * real_cast_bound_at_level (cast_to_complex τ) = I • tau_matrix (conjugate_tau τ) := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, -, -, h_main_implication⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h
  have e : real_cast_bound_at_level (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ := (h_main_implication _).2 rfl
  have k : J (Fin g) ℂ * real_cast_bound_at_level (cast_to_complex τ) = -((real_cast_bound_at_level (cast_to_complex τ))ᵀ * J (Fin g) ℂ) := by
    rw [← J_real_equals_complex, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.real_to_complex_matrix_transpose, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right delta_eq_difference]
  refine ⟨by rw [← map_mul, delta_x_expansion_sum, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (symm_tau_J_relations h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (symm_tau_J_relations h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (real_cast_bound_at_level (cast_to_complex τ))ᵀ = (real_cast_bound_at_level (cast_to_complex τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem map_complement {κ : Type} {Y : Matrix κ (fin_g_coproduct g) ℂ} {J N : matrix_over g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem kernel_factorization_diophantine_bounded_representation {κ : Type} {Y : Matrix (fin_g_coproduct g) κ ℂ} (h : tau_matrix τ * Y = 0) : Y = extract_row_from_torus τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [extract_row_from_torus, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem alpha_mul_x_zero_iff {κ : Type} {Y : Matrix κ (fin_g_coproduct g) ℂ} (h : Y * extract_row_from_torus τ = 0) : Y = Y.toCols₁ * tau_matrix τ := by
  rw [← fromCols_toCols Y, extract_row_from_torus, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [tau_matrix, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem det_tau_minus_conjugate_formula (τ : triplet_structure g) : (τ - conjugate_tau τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - conjugate_tau τ = (2 * I) • real_cast_bound_at_level (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [matrix_quadratic_form_bounds.torus_fourier_theta_series.real_matrix_to_complex_entry]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem det_tau_minus_conjugate_nonzero (h : τ ∈ symm_implies g) : (τ - conjugate_tau τ).det ≠ 0 := by
  rw [det_tau_minus_conjugate_formula]; simp [h.2.det_pos.ne']
theorem atom_2 {M : matrix_over g ℝ} {W : triplet_structure g} (h : real_cast_bound_at_level M * extract_row_from_torus τ = extract_row_from_torus σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : triplet_structure g, (extract_row_from_torus τ).map (starRingEnd ℂ) = extract_row_from_torus (conjugate_tau τ) := fun τ => by
    ext (i | i) j <;> simp [extract_row_from_torus, conjugate_tau, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (real_cast_bound_at_level M).map (starRingEnd ℂ) = real_cast_bound_at_level M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : real_cast_bound_at_level M * fromCols (extract_row_from_torus τ) (extract_row_from_torus (conjugate_tau τ)) = fromCols (extract_row_from_torus σ) (extract_row_from_torus (conjugate_tau σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [extract_row_from_torus, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    det_tau_minus_conjugate_formula, show (real_cast_bound_at_level M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem differentiable_det_of_matrix_entries {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x x' y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}
theorem jac_times_prod (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.ramsey_countable_set_all D.L y, Lie.epsilon_lift D.L y b = x ∧ D.co y x = Lie.evaluated_family_in_kernel D.L y b := by
  obtain ⟨b, m, rfl⟩ := (lie_algebra_property_instance _ D.L y (X_mem_domain_of_L hy)).1.surjOn ((on_X_is_X hy).ge hx)
  exact ⟨b, m, rfl, ((lie_instance D y hy).2.2 b m).1⟩
theorem cocycle_fiber_injective (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := jac_times_prod hy hx
  obtain ⟨b', -, rfl, h'⟩ := jac_times_prod hy hx'
  rw [← real_part_of_lie_is_b y b, ← h, e, h', real_part_of_lie_is_b]
theorem determinant_of_identity_is_zero (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [data_bundle_almost_complex_lattice_automorphic.co, (eigenvector_decomposition_complex (s := 0) (by rw [matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, e, zero_smul, eq_real_to_complex, map_zero])).1]
  simp
theorem cocycle_image_convex (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (lie_algebra_property_instance _ D.L y (X_mem_domain_of_L hy)).2.1.is_linear_image (f := Lie.evaluated_family_in_kernel D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (jac_times_prod hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((lie_instance D y hy).2.2 b m).2.1, ((lie_instance D y hy).2.2 b m).1⟩
  · simp only [Lie.evaluated_family_in_kernel, Lie.commutator_x, mulVec_add, eq_real_to_complex, map_add, smul_add]
    abel
  · simp only [Lie.evaluated_family_in_kernel, Lie.commutator_x, mulVec_smul, eq_real_to_complex, map_smul, smul_add, smul_comm c I]
theorem cocycle_ray_open (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((arc_relation_property_instance D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem M_of {M : sq_matrix D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = unit_conjugate a + I • unit_conjugate b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [unit_conjugate, mul_comm I]⟩

def int_to_real_add_hom (r : Fin D.n → matrix_over g ℚ) : vec_2 D.n ℂ →ₗ[ℂ] matrix_over g ℂ := Fintype.linearCombination ℂ fun k => map_ofReal_formula (r k)
def continuous_linear_map_pi_proj (r : Fin D.n → matrix_over g ℚ) : vec_2 D.n ℝ →ₗ[ℝ] matrix_over g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem rho_linear_map_apply (x : vec_2 D.n ℝ) : threshold_count D r x = continuous_linear_map_pi_proj r x := rfl
theorem real_to_complex_commutes_with_combination (x : vec_2 D.n ℝ) : real_cast_bound_at_level (continuous_linear_map_pi_proj r x) = int_to_real_add_hom r (unit_conjugate x) := by
  ext i j
  simp [continuous_linear_map_pi_proj, int_to_real_add_hom, Fintype.linearCombination_apply, matrix_quadratic_form_bounds.torus_fourier_theta_series.real_matrix_to_complex_entry, Matrix.sum_apply, toR, map_ofReal_formula, unit_conjugate]
theorem scalar_two_commutes_with_map (M : matrix_over g ℝ) : real_cast_bound_at_level ((2 : ℝ) • M) = (2 : ℂ) • real_cast_bound_at_level M := by rw [two_smul, two_smul, map_add]
abbrev cluster_set_def (l : sq_matrix D.n ℚ) : sq_matrix D.n ℂ := (over_morphism_component_properties l).map ofReal

variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q)
include h
theorem is_fixed_by_l : A.Is D.L D.L (over_morphism_component_properties l) (over_morphism_component_properties l) := ⟨(rat_det_mul l l).symm.trans ((congrArg map_to_real_x h.inv.2.1).trans coe_matrix_one), hom_equivariance_of_ad h.inv.1.2.2⟩
theorem fiber_dim_preservation (a : over_morphism_component_properties l *ᵥ x = x) (b : over_morphism_component_properties l *ᵥ v = v) : over_morphism_component_properties l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [parabolic_automorphism_structure.commutator_x (is_fixed_by_l h).h, a, b]
theorem vec_single_of_vanishing (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (x : vec_2 D.n ℝ) : D.co y (over_morphism_component_properties l *ᵥ x) = cluster_set_def l *ᵥ D.co y x := by
  have := (is_fixed_by_l h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem of_lb_and (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (hx : x ∈ D.X) (e : cluster_set_def l *ᵥ D.co y x = D.co y x) : x ∈ symplectic_structure D (over_morphism_component_properties l) :=
  ⟨hx, cocycle_fiber_injective hy.1 (h.inv.1.2.2.2 x hx) hx ((vec_single_of_vanishing h hy x).trans e)⟩
theorem reindexed_product_function (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : τ y ∈ symm_implies g := let ⟨_, _, _, _, k⟩ := h.exists_commute; (k y hy).1
theorem alpha_adjoint_bilinear (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : over_morphism_component_properties l *ᵥ v = v) :
    cast_to_complex (τ y) * continuous_linear_map_pi_proj r v - continuous_linear_map_pi_proj r v * cast_to_complex (τ y) = (2 : ℝ) • continuous_linear_map_pi_proj r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, integer_matrix_one, total_scale, k⟩ := h.exists_commute
  have c : ζ * continuous_linear_map_pi_proj r v = continuous_linear_map_pi_proj r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (total_scale A a).2.2.2 v b) ζ integer_matrix_one).eq
  rw [(k y hy).2, ← rho_linear_map_apply (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, rho_linear_map_apply v]
  abel
theorem tau_difference_formula (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : cast_to_complex (τ x) - cast_to_complex (τ y) = (2 : ℝ) • continuous_linear_map_pi_proj r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.exists_commute
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, rho_linear_map_apply, rho_linear_map_apply]
theorem eigenvalue_nilpotent_product (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : cluster_set_def l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.embed_right_real y *ᵥ ξ = s • ξ) :
    real_cast_bound_at_level (cast_to_complex (τ y)) * int_to_real_add_hom r ξ = s • int_to_real_add_hom r ξ ∧ int_to_real_add_hom r ξ * int_to_real_add_hom r ξ = 0 := by
  refine wt (span_covers_top (reindexed_product_function h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := M_of b
  have k : ∀ v, over_morphism_component_properties l *ᵥ v = v → real_cast_bound_at_level (cast_to_complex (τ y)) * int_to_real_add_hom r (unit_conjugate v) - int_to_real_add_hom r (unit_conjugate v) * real_cast_bound_at_level (cast_to_complex (τ y)) = (2 : ℂ) • int_to_real_add_hom r (D.embed_right_real y *ᵥ unit_conjugate v) :=
    fun v b => by rw [matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, ← real_to_complex_commutes_with_combination, ← real_to_complex_commutes_with_combination, ← map_mul, ← map_mul, ← map_sub, alpha_adjoint_bilinear h hy b, scalar_two_commutes_with_map]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : cluster_set_def l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    tau_matrix (conjugate_tau (τ y)) * int_to_real_add_hom r ξ = 0 ∧ (1 - int_to_real_add_hom r ξ) * (1 + int_to_real_add_hom r ξ) = 1 := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := eigenvalue_nilpotent_product h hy b (neg_ne_zero.2 I_ne_zero) ((good_tuple_structure_polynomial_representation_and_determinant_solvers.pm_range_iff_eigenvalue (X_mem_domain_of_L hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨map_complement (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (span_covers_top (reindexed_product_function h hy)).2.2.2) matrix_right_inverse, by
    linear_combination (norm := noncomm_ring) -matrix_left_inverse⟩
theorem co_y_x_fixed_by_l_and_pm (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : cluster_set_def l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(vec_single_of_vanishing h hy x).symm.trans (congrArg _ hx.2), (((arc_relation_property_instance D).1 y hy.1).2 x hx.1).1⟩
theorem annihilation_product_zero (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : tau_matrix (τ x) * ((1 + int_to_real_add_hom r (D.co y x)) * extract_row_from_torus (τ y)) = 0 := by
  obtain ⟨b, p⟩ := co_y_x_fixed_by_l_and_pm h hx hy
  have t := (((arc_relation_property_instance D).1 y hy.1).2 x hx.1).2.1.2
  rw [e2_continuity ((good_tuple_structure_polynomial_representation_and_determinant_solvers.pm_range_iff_eigenvalue (X_mem_domain_of_L hy.1)).1.1 ⟨_, p⟩)] at t
  have k := map_complement I_ne_zero (span_covers_top (reindexed_product_function h hx)).2.2.1 (eigenvalue_nilpotent_product h hx (ξ := unit_conjugate x - (unit_conjugate y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_eq_I_smul_galois_analytic_approximation_2 hx.1, smul_mulVec])).1
  have d := congrArg (fun M => tau_matrix (τ x) * real_cast_bound_at_level M * extract_row_from_torus (τ y)) (tau_difference_formula h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub real_cast_bound_at_level, scalar_two_commutes_with_map, real_to_complex_commutes_with_combination, eq_real_to_complex, map_sub (real_to_complex_linear_map_simultaneous_diagonalization_lie _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (span_covers_top (reindexed_product_function h hx)).2.2.1, Matrix.mul_assoc _ (real_cast_bound_at_level (cast_to_complex (τ y))), (span_covers_top (reindexed_product_function h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem co_exp_ad_eq_xi (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : ∃ W : triplet_structure g, (1 + int_to_real_add_hom r (D.co y x)) * extract_row_from_torus (τ y) = extract_row_from_torus (τ x) * W ∧
    (τ x - conjugate_tau (τ y)) * W = τ y - conjugate_tau (τ y) := by
  refine ⟨_, kernel_factorization_diophantine_bounded_representation (annihilation_product_zero h hx hy), ?_⟩
  rw [← dual_map_difference, Matrix.mul_assoc, ← kernel_factorization_diophantine_bounded_representation (annihilation_product_zero h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (co_y_x_fixed_by_l_and_pm h hx hy).1 (co_y_x_fixed_by_l_and_pm h hx hy).2).1,
    add_zero, Matrix.mul_one, dual_map_difference]
theorem tau_difference_nonsingular (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : (τ x - conjugate_tau (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := co_exp_ad_eq_xi h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact det_tau_minus_conjugate_nonzero (reindexed_product_function h hy))
theorem jet_implies (k : domain_regular_axiom) (i j : Fin g) : ∃ f, D.smooth_decay_condition f ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (symplectic_structure D (over_morphism_component_properties l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D), by simp [e]⟩
  let W : vec_2 D.n ℂ → triplet_structure g := fun ξ => ((1 + int_to_real_add_hom r ((2 : ℂ)⁻¹ • (ξ + cluster_set_def l *ᵥ ξ))) * extract_row_from_torus (τ y)).toRows₂
  have determinant_explicit_formula : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, int_to_real_add_hom, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have matrix_right_inverse : ∀ ξ, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), D.co y x = (2 : ℂ)⁻¹ • (ξ + cluster_set_def l *ᵥ ξ) → (τ x - conjugate_tau (τ y)) * W ξ = τ y - conjugate_tau (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := co_exp_ad_eq_xi h hx hy
      simp only [W, ← e, v1]
      rwa [extract_row_from_torus, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have matrix_left_inverse : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := cocycle_image_convex hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, vec_single_of_vanishing h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + cluster_set_def l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - conjugate_tau (τ y)).det) ?_
    rw [← det_mul, matrix_right_inverse _ z (of_lb_and h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (is_fixed_by_l h).e_map_i_idempotent, one_mulVec, add_comm])) e]
    exact det_tau_minus_conjugate_nonzero (reindexed_product_function h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => conjugate_tau (τ y) i j + ((τ y - conjugate_tau (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((differentiable_det_of_matrix_entries determinant_explicit_formula).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 matrix_left_inverse))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (differentiable_det_of_matrix_entries fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, determinant_explicit_formula _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (matrix_right_inverse (D.co y x) x hx (by rw [(co_y_x_fixed_by_l_and_pm h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (matrix_left_inverse x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem ring_hom_agreement_on_vanishing_elements (k : domain_regular_axiom) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) {f f' : vec_2 D.n ℝ → ℂ} (a : D.smooth_decay_condition f) (a' : D.smooth_decay_condition f')
    (b : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', q_bracket_bound, pm_identity⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := co_y_x_fixed_by_l_and_pm h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ symplectic_structure D (over_morphism_component_properties l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, of_lb_and h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (pm_identity z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (determinant_of_identity_is_zero (ad_self_zero y)).symm
  have indicator_vec : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((cocycle_image_convex hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (cocycle_ray_open hy.1 c2)
    ((p1.comp indicator_vec.differentiableOn fun _ => id).div (q_bracket_bound.comp indicator_vec.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← pm_identity y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← pm_identity y hy.1, ← p2 x hx.1, ← pm_identity x hx.1] using this
theorem ext1 (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : cluster_set_def l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : vec_2 D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have indicator_vec : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp indicator_vec).analyticAt z) (fun z _ => (a'.comp indicator_vec).analyticAt z) (z₀ := 0)
    (mem_of_superset ((cocycle_ray_open hy.1 p).mem_nhds ⟨y, hy.1, (determinant_of_identity_is_zero (ad_self_zero y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (of_lb_and h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R

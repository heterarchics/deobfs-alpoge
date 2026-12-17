import Proofs.complex_lie_induction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.linear_map_determinant_properties
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S augmented_filter_structure
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms g_inverse_lipschitz real_cast_bound_at_level)
variable {n g r k : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ x y s s' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def vec_single_of_vanishing : (Fin q → vec_2 n ℂ) →ₗ[ℂ] fin_g_coproduct g → ℂ where
  toFun x i := ∑ j, complex_matrix_linear_combination e (x (ε j)) (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem matrix_vector_product_identity {x : Fin q → vec_2 n ℂ} {v : Fin q → is_product_function g r ℂ} {S : Fin q → neighborhood_structure r ℂ}
    (h : ∀ t, complex_matrix_linear_combination e (x t) = submodule_of_sub 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (fin_g_coproduct g) ℂ) (i : κ) :
    (A *ᵥ vec_single_of_vanishing e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [vec_single_of_vanishing, LinearMap.coe_mk, AddHom.coe_mk, h, inl_inr_extraction, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem injective_lift_with_group_constraint (h : Function.Injective ε) : ∃ main_structure_valuation_subgroup_factorization : vec_2 g ℂ →ₗ[ℂ] Fin q → vec_2 n ℂ, ∀ b, (∀ t, main_structure_valuation_subgroup_factorization b t ∈ G D ℂ 1) ∧
    vec_single_of_vanishing e ε (main_structure_valuation_subgroup_factorization b) = fromRows (1 : triplet_structure g) (0 : triplet_structure g) *ᵥ b := by
  choose v boolean_component_weight ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => bounded_of_le ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact G_map_ring_hom (Rat.castHom ℂ) (boolean_component_weight i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, vec_single_of_vanishing e ε (Function.extend ε (fun j => bounded_of_le ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [vec_single_of_vanishing, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, linear_map_on_rational_vectors, map_int_poly_to_rat, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem left_inverse_of_evaluation_map (M : seminorm_axioms) : ∃ lam : triplet_structure (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let block_extract_lower_right : triplet_structure (g + r) →ₗ[ℂ] neighborhood_structure r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, complex_matrix_linear_combination e s = submodule_of_sub 0 0 0 S ∧ ∀ T, block_extract_lower_right (Y e T s) = S := fun s => (pair_with_shift e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← block_matrix_lower_right_entry S T, Y_apply, h]; rfl⟩
  obtain ⟨l, h⟩ := (block_extract_lower_right ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (B'_matvec_ker_trivial e (by rw [a, ← b 0, show block_extract_lower_right (Y e 0 s) = 0 from z, zero_is_zero_linear_map_determinant_properties]) (kernel_membership_annihilated e s.2)))
  refine ⟨l ∘ₗ block_extract_lower_right, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev has_rational_scaling (D : theta_structure_torus_fourier_theta_series n) (g q d : ℕ) := (Fin q → vec_2 d ℂ) × vec_2 g ℂ × (Fin q → G D ℂ 2)
def topologically_generates (lam : triplet_structure (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : triplet_structure (g + r)) : (Fin q → vec_2 n ℂ) →ₗ[ℂ] has_rational_scaling D g q d where
  toFun x := (prod_X_sub_C q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def C_complex (C₁ : Matrix (Fin n) (Fin d) ℂ) (main_structure_valuation_subgroup_factorization : vec_2 g ℂ →ₗ[ℂ] Fin q → vec_2 n ℂ) : has_rational_scaling D g q d →ₗ[ℂ] Fin q → vec_2 n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (main_structure_valuation_subgroup_factorization p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : seminorm_axioms) {lam : triplet_structure (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem det_composition_formula {main_structure_valuation_subgroup_factorization : vec_2 g ℂ →ₗ[ℂ] Fin q → vec_2 n ℂ} (hm : ∀ b, (∀ t, main_structure_valuation_subgroup_factorization b t ∈ G D ℂ 1) ∧
      vec_single_of_vanishing e ε (main_structure_valuation_subgroup_factorization b) = fromRows (1 : triplet_structure g) (0 : triplet_structure g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : triplet_structure (g + r)) {Γ : sq_matrix n ℂ} {δ : sq_matrix B.D.n ℂ} {γ : matrix_over g ℂ} {b₀ : is_product_function g r ℂ} (ha : map_int_poly_to_rat ℂ e.α * Γ = δ * map_int_poly_to_rat ℂ e.α)
    (hr : ∀ x v S, complex_matrix_linear_combination e x = submodule_of_sub 0 0 v S → complex_matrix_linear_combination e (Γ *ᵥ x) = submodule_of_sub 0 0 (γ * v) (S + make_tuple b₀ (γ * v))) :
    LinearMap.det (topologically_generates e ε lam (K * map_int_poly_to_rat ℂ e.α) T ∘ₗ prod_X_sub_C q Γ ∘ₗ C_complex C₁ main_structure_valuation_subgroup_factorization) =
      (K * δ * (map_int_poly_to_rat ℂ e.α * C₁)).det ^ q * (tau_matrix (theta_series_lie_algebra.delta_i T) * γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g)).det := by
  rw [triangular_matrix_det_equals_product _ (prod_X_sub_C q (K * δ * (map_int_poly_to_rat ℂ e.α * C₁))), det_block_diagonal_map, triangular_matrix_det_equals_product _ (toLin' (tau_matrix (theta_series_lie_algebra.delta_i T) * γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (vec_2 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (main_structure_valuation_subgroup_factorization 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := pair_with_shift e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, Y_apply, hr _ _ _ h, ← hl T (c t), Y_apply, h]
    simp [make_tuple]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (main_structure_valuation_subgroup_factorization b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S boolean_component_weight using fun t => submatrix_is_type_A e M ((hm b).1 t)
    choose S' hS using fun t => pair_with_shift e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, matrix_vector_product_identity e ε boolean_component_weight]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, Y_apply, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, boolean_component_weight, hS, add_compat_linear_map_determinant_properties _ _ _ _ M]; simp), block_matrix_upper_left_entry,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * map_int_poly_to_rat ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (main_structure_valuation_subgroup_factorization y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, kernel_membership_annihilated e ((hm _).1 _), kernel_membership_annihilated e (y.2 t).2, mulVec_zero, add_zero]
theorem kernel_equivalence (valuation_integral_closure_convergence : complex_conjugation_axioms) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (hc : Lie.main_structural_properties) (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : period_domain_seminorm_axiom_bundle D μ₀} (f : matrix_factorization_of_submodule D μ₀ μ F) {is_eisenstein_conjugate : almost_complex_lattice_automorphic.period_domain_seminorm_axiom_bundle B.D.L B.D.y₀} (f' : almost_complex_lattice_automorphic.matrix_factorization_of_submodule B.D.L B.D.y₀ (e.σ μ).2 is_eisenstein_conjugate) (x : Fin q → vec_2 n ℂ) :
    topologically_generates e ε lam ((of is_eisenstein_conjugate)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) (e.σ μ).1 x = 0 ↔ prod_X_sub_C q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → vec_2 n ℂ, topologically_generates e ε lam ((of is_eisenstein_conjugate)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [topologically_generates, LinearMap.coe_mk, AddHom.coe_mk, Y_kills_image e valuation_integral_closure_convergence h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [block_diagonal_map_eval, mulVec_mulVec, composition_operator_annihilates_eigenspace e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (orthogonal_complement_image_characterization (x := x t) property_N h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (orthogonal_complement_image_characterization (x := x t) property_N h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e valuation_integral_closure_convergence h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = poly_q D ℂ *ᵥ x' t + lie_adjoint_and_bilinear_forms D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← c_vertex_element (D := D) (x' t), zeta_eval_pair e (a t) (eigenvalue_zero_from_two_conditions e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S boolean_component_weight using fun t => submatrix_is_type_A e M (identity_map_ofReal (x' t))
  choose S' hS using fun t => pair_with_shift e M (double_poly_map (x' t))
  have hx : ∀ t, complex_matrix_linear_combination e (x' t) = submodule_of_sub 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, boolean_component_weight, hS, add_compat_linear_map_determinant_properties _ _ _ _ M]; simp
  have matrix_map_subtype : ∀ t, real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := T_imaginary_real_commutator e h (x' t)
    rw [(valuation_integral_closure_convergence g r _ (sigma_mu_properties_linear_map_determinant_properties e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (sigma_mu_first_component_property e l1 h) zero_is_symplectic] at this
    replace this := congrFun (congrFun this (g_inverse_lipschitz g r (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))
    rw [inl_inr_extraction, Matrix.smul_apply, Matrix.neg_apply, inl_inr_extraction] at this
    simp at this ⊢
    linear_combination this
  have c0 : vec_single_of_vanishing e ε (fun t => poly_q D ℂ *ᵥ x' t) = 0 := by
    refine eigenvector_triviality (X := real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i (e.σ μ).1))) (T := theta_series_lie_algebra.delta_i (e.σ μ).1) ((((l1 g).1 _ (sigma_mu_properties_linear_map_determinant_properties e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [matrix_vector_product_identity e ε boolean_component_weight, ← one_mulVec (vec_single_of_vanishing _ _ _), Pi.smul_apply, matrix_vector_product_identity e ε boolean_component_weight]
      simp [matrix_map_subtype, Finset.mul_sum]
    · rw [matrix_vector_product_identity e ε boolean_component_weight]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [Y_apply, hx, block_matrix_upper_left_entry]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : poly_q D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine vec_eq_of_map_linear_eq_zero fun φ => congrFun (@o (fun j => φ ∘ (poly_q D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← base_change_from_Q_special_eigenspace_transform_3, map_mulVec_rational_matrix]; exact identity_map_ofReal _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← linear_map_commutes_with_q_linear, map_apply, ← map_sum]
      simpa [vec_single_of_vanishing] using this
    · exact B'_matvec_ker_trivial e (by rw [boolean_component_weight, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, zero_is_zero_linear_map_determinant_properties]) (kernel_membership_annihilated e (identity_map_ofReal _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact double_poly_map _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem map_int_to_rat {a b : Type} (A : Matrix a b ℤ) : map_int_poly_to_rat ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem proj_left_inverse (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) : theta_series_lie_algebra.delta_i (theta_series_lie_algebra.scaled_y0 τ v s) = τ := by ext; simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.scaled_y0]
theorem real_to_complex_commute {m : ℕ} (δ : gl_int m) (y : vec_2 m ℝ) : unit_conjugate (multiplicative_action_instance δ y) = gl_int_to_matrix_R ℂ δ *ᵥ unit_conjugate y :=
  (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg (· *ᵥ unit_conjugate y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem co_exp_ad_eq_xi (M2 : symplectic_embedding_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) {γ : gl_int n} {β : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} {δ : gl_int B.D.n} (fin_sum_inclusion : theta_series_lie_algebra.fixes_low_vectors β)
    (hδ : almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ) (ha : e.α * gl_int_to_matrix_R ℚ γ = gl_int_to_matrix_R ℚ δ * e.α)
    (hr : ∀ x, e.ρ (gl_int_to_matrix_R ℚ γ *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x) (h : μ ∈ affine_set D μ₀) :
    e.σ (gl_int_to_matrix_R ℂ γ *ᵥ μ) = map_submodule_by_linear β δ (e.σ μ) ∧ map_int_poly_to_rat ℂ e.α * gl_int_to_matrix_R ℂ γ = gl_int_to_matrix_R ℂ δ * map_int_poly_to_rat ℂ e.α ∧ ∃ (γ₀ : matrix_over g ℂ) (b₀ : is_product_function g r ℂ),
      (∀ x v S, complex_matrix_linear_combination e x = submodule_of_sub 0 0 v S → complex_matrix_linear_combination e (gl_int_to_matrix_R ℂ γ *ᵥ x) = submodule_of_sub 0 0 (γ₀ * v) (S + make_tuple b₀ (γ₀ * v))) ∧
      (tau_matrix (theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : triplet_structure g) (0 : triplet_structure g)).det * (matrix_quadratic_form_bounds.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : map_int_poly_to_rat ℂ e.α * gl_int_to_matrix_R ℂ γ = gl_int_to_matrix_R ℂ δ * map_int_poly_to_rat ℂ e.α := by rw [gl_int_to_matrix_R, gl_int_to_matrix_R, ← map_int_to_rat, ← map_int_to_rat δ.1, ← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul]; exact congrArg _ ha
  replace hr : ∀ x, complex_matrix_linear_combination e (gl_int_to_matrix_R ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * complex_matrix_linear_combination e x := fun x => matrix_eq_of_map_linear_eq fun φ => by
    rw [gl_int_to_matrix_R, ← map_int_to_rat, ← map_int_to_rat β.1, right_mul_map_phi_commutes, map_mul_coe_commute, linear_map_commutes_with_q_linear, linear_map_commutes_with_q_linear, map_mulVec_rational_matrix]; exact hr _
  obtain ⟨max_bound_bounded_arithmetic_instances_3_2, my, -, seq_q_param_toM⟩ := sigma_mu_properties_linear_map_determinant_properties e h
  obtain ⟨of_symm_c, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β fin_sum_inclusion
  have u := SymplecticGroup.symplectic_det (integral_symplectic_maps_to_symplectic_group β)
  obtain ⟨m1, double_poly_map, -⟩ := (valuation_integral_closure_convergence g r _ max_bound_bounded_arithmetic_instances_3_2).2.2.2 _ of_symm_c
  rw [← (choice_q_H_pi_bound _).1] at m1 double_poly_map
  refine ⟨((e.pt _ (map_submodule_by_linear β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, double_poly_map.trans ?_⟩).2.symm, ha, ?_⟩
  · change unit_conjugate (multiplicative_action_instance δ _) = I • map_int_poly_to_rat ℂ e.α *ᵥ _
    rw [real_to_complex_commute, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show theta_series_lie_algebra.toC (matrix_quadratic_form_bounds.omega_is_good β.1) = _ from map_int_to_rat β.1, seq_q_param_toM, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨integral_symplectic_maps_to_symplectic_group β, fun j => funext fun i => by
    have := congrFun (fin_sum_inclusion j) i
    simp [theta_series_lie_algebra.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨gamma_component_2, sq, trace_of_triple_product, int_to_rat_coe, witt_trunc_lift, eq⟩ := (((M2 g r).1 ℚ).1 _).1 of_symm_c
  obtain rfl : matrix_quadratic_form_bounds.omega_is_good γ₀.1 = gamma_component_2 := by rw [← (((M2 g r).1 ℚ).2.2 gamma_component_2 sq trace_of_triple_product int_to_rat_coe).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1) = matrix_quadratic_form_bounds.multiplicative_action_instance γ₀.1 (theta_series_lie_algebra.delta_i (e.σ μ).1) := by
    conv_lhs => rw [(choice_q_H_pi_bound _).1, eq, ← ((block_matrix_type g r).1 _ max_bound_bounded_arithmetic_instances_3_2).1,
      ((block_matrix_type g r).2.1 (theta_series_lie_algebra.delta_i _) max_bound_bounded_arithmetic_instances_3_2.2 _ _ ((block_matrix_type g r).1 _ max_bound_bounded_arithmetic_instances_3_2).2.1).2.2.2.2 _ sq trace_of_triple_product int_to_rat_coe witt_trunc_lift, proj_left_inverse, ← (choice_q_H_pi_bound _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S zero_is_symplectic]; simp [make_tuple]
  · rw [(block_matrix_type g r).2.2.1 β fin_sum_inclusion, ← pu, ta]
    exact integral_gamma_relation γ₀ (((choice_q_H_pi_bound g).2.1 γ₀).2 _ max_bound_bounded_arithmetic_instances_3_2.2).1 max_bound_bounded_arithmetic_instances_3_2.2.1 (ta ▸ m1.2.1)
def smul_linear_map {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem main_lie_theorem (good_point_struct : seminorm_axioms) (M2 : symplectic_embedding_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (hc : Lie.main_structural_properties) (congruence_lift_step : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (property_N : structural_axioms)
    (h₀ : μ₀ ∈ special_mu_set D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (good_dim D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : sq_matrix (good_dim D μ₀) ℂ), smul_linear_map s (F * u) = u.det ^ q * smul_linear_map s F) ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → smul_linear_map s (of F) ≠ 0 ∧
        ∀ (γ : gl_int n) (β : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), theta_series_lie_algebra.fixes_low_vectors β → almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ → e.α * gl_int_to_matrix_R ℚ γ = gl_int_to_matrix_R ℚ δ * e.α →
          (∀ x, e.ρ (gl_int_to_matrix_R ℚ γ *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x) → ∀ μ' ∈ affine_set D μ₀, μ = gl_int_to_matrix_R ℂ γ *ᵥ μ' →
            e.σ μ = map_submodule_by_linear β δ (e.σ μ') ∧ smul_linear_map s ((gl_int_to_matrix_R ℂ γ)ᵀ * of F) * (matrix_quadratic_form_bounds.den β.1 (e.σ μ').1).det *
              B.D.twisted_determinant (gl_int_to_matrix_R ℂ δ) (e.σ μ').2 ^ q = smul_linear_map s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := congruence_lift_step B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := alpha_star_has_right_inverse e
  obtain ⟨main_structure_valuation_subgroup_factorization, hm⟩ := injective_lift_with_group_constraint e ε hε
  obtain ⟨lam, hl⟩ := left_inverse_of_evaluation_map e good_point_struct
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (almost_complex_lattice_automorphic.good_dim B.D.L B.D.y₀)) ℂ) (δ δ' : sq_matrix B.D.n ℂ), δᵀ * transpose_relation B.D.L ℂ * δ = transpose_relation B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * transpose_relation B.D.L ℂ * δ * (map_int_poly_to_rat ℂ e.α * (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : transpose_relation B.D.L ℂ * δ = δ'ᵀ * transpose_relation B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (map_int_poly_to_rat ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (M_nonsingular B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y = good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ affine_set D μ₀, LinearMap.det (topologically_generates e ε lam ((good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ).2)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) (e.σ μ).1 ∘ₗ
      C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (C_complex _ _), show LinearMap.id = prod_X_sub_C q (1 : sq_matrix n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_composition_formula e ε good_point_struct hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, make_tuple]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (sigma_mu_properties_linear_map_determinant_properties e h).2.1, tau_matrix]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : matrix_factorization_of_submodule D μ₀ μ F) => det_ratio_via_linear_equivalence (prod_X_sub_C q (of F)ᵀ) _ _ (fun p =>
    (height_inv_le (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨prod_X_sub_C q R p, funext fun t => by rw [block_diagonal_map_eval, block_diagonal_map_eval, mulVec_mulVec, a, one_mulVec]⟩)
    (kernel_equivalence e ε good_point_struct hl valuation_integral_closure_convergence l1 hc property_N h₀ hs f (fr _ (sigma_mu_properties_linear_map_determinant_properties e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → vec_2 (good_dim D μ₀) ℂ) ≃ₗ[ℂ] has_rational_scaling D g q (almost_complex_lattice_automorphic.good_dim B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [smul_linear_map], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := to_mvpolynomial (κ := Fin n × Fin (good_dim D μ₀))
    { toFun c := prod_X_sub_C q (of fun i j => c (i, j))ᵀ ∘ₗ C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, smul_linear_map s F = LinearMap.det (prod_X_sub_C q Fᵀ ∘ₗ C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, block_diagonal_map_mul, LinearMap.comp_assoc, LinearMap.det_comp, det_block_diagonal_map, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * smul_linear_map s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ fin_sum_inclusion hδ ha hr μ' h' rfl
  obtain ⟨monomial_to_poly, ha, γ₀, b₀, hr, h4⟩ := co_exp_ad_eq_xi e M2 block_matrix_type valuation_integral_closure_convergence choice_q_H_pi_bound fin_sum_inclusion hδ ha hr h'
  have h2 := (det_composition_formula e ε good_point_struct hl hm _ _ _ ha hr).symm.trans (k (prod_X_sub_C q (gl_int_to_matrix_R ℂ γ)))
  rw [← LinearMap.comp_assoc, ← block_diagonal_map_mul, ← transpose_transpose (gl_int_to_matrix_R ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (M_invariant_under_int_symplectic hδ) (gl_int_to_matrix_R_inv δ).1, monomial_to_poly] at h2
  have my := (sigma_mu_properties_linear_map_determinant_properties e h').2.1
  have measurable_p_y : multiplicative_action_instance δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ measurable_p_y).2.2.2.2.2 (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 :) ⟨measurable_p_y, by
    change (ad B.D.L ℝ (multiplicative_action_instance δ (e.σ μ').2)).map ofReal * (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2) = I • (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2)
    rw [← ad_complex_lifts_real, real_to_complex_commute, ← Matrix.mul_assoc, ← ad_int_equivariance hδ, Matrix.mul_assoc, ad_complex_lifts_real, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv δ).1)).trans (fr _ my).1.2.2⟩
  replace b : gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 = good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (multiplicative_action_instance δ (e.σ μ').2) * u := b
  have h3 : (C * (gl_int_to_matrix_R ℂ δ⁻¹ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (multiplicative_action_instance δ (e.σ μ').2))).det * B.D.twisted_determinant (gl_int_to_matrix_R ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (gl_int_to_matrix_R ℂ δ⁻¹), (gl_int_to_matrix_R_inv δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨monomial_to_poly, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end automorphic_transfer_framework.linear_map_determinant_properties

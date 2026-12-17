import Proofs.carlson_transfer_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def element_family_pullback_morphism (A : real_matrix g R) : fin_g_coproduct g × fin_g_coproduct g → R := fun p => A p.1 p.2
def unit_is_type_fn (x : fin_g_coproduct g × fin_g_coproduct g → R) : real_matrix g R := Matrix.of fun i j => x (i, j)
theorem lin_map_matrix_mul_vec (v : indexed_function g R) (A : real_matrix g R) : element_family_pullback_morphism (primrec_fst_of_tuple v A) = v *ᵥ element_family_pullback_morphism A := rfl
theorem lin_map_mul_composition (v w : indexed_function g R) (Y : real_matrix g R) : primrec_fst_of_tuple (v * w) Y = primrec_fst_of_tuple v (primrec_fst_of_tuple w Y) :=
  congrArg unit_is_type_fn (Matrix.mulVec_mulVec (element_family_pullback_morphism Y) v w).symm
theorem lin_map_one_id (Y : real_matrix g R) : primrec_fst_of_tuple (1 : indexed_function g R) Y = Y := congrArg unit_is_type_fn (Matrix.one_mulVec (element_family_pullback_morphism Y))
theorem lin_map_sub (v w : indexed_function g R) (Y : real_matrix g R) : primrec_fst_of_tuple (v - w) Y = primrec_fst_of_tuple v Y - primrec_fst_of_tuple w Y :=
  congrArg unit_is_type_fn (Matrix.sub_mulVec v w (element_family_pullback_morphism Y))
theorem list_append_stream_beyond_length (v w : indexed_function g R) (Y : real_matrix g R) : primrec_fst_of_tuple (v + w) Y = primrec_fst_of_tuple v Y + primrec_fst_of_tuple w Y :=
  congrArg unit_is_type_fn (Matrix.add_mulVec v w (element_family_pullback_morphism Y))
theorem lin_map_smul (a : R) (v : indexed_function g R) (Y : real_matrix g R) : primrec_fst_of_tuple (a • v) Y = a • primrec_fst_of_tuple v Y :=
  congrArg unit_is_type_fn (Matrix.smul_mulVec a v (element_family_pullback_morphism Y))
theorem lin_map_zero (Y : real_matrix g R) : primrec_fst_of_tuple (0 : indexed_function g R) Y = 0 := congrArg unit_is_type_fn (Matrix.zero_mulVec (element_family_pullback_morphism Y))
theorem lin_map_injective {v w : indexed_function g R} (h : ∀ Y, primrec_fst_of_tuple v Y = primrec_fst_of_tuple w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg element_family_pullback_morphism (h (unit_is_type_fn x))
theorem action_tensor_product (a b Y : real_matrix g R) : primrec_fst_of_tuple (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem lin_map_commutator (x A : real_matrix g R) : primrec_fst_of_tuple (commutator_kronecker x) A = x * A - A * x := by
  rw [commutator_kronecker, lin_map_sub, action_tensor_product, action_tensor_product]; simp
theorem graded_component_homomorphism_compat {S : Type} [CommRing S] (f : R →+* S) (v : indexed_function g R) (Y : real_matrix g R) :
    (primrec_fst_of_tuple v Y).map f = primrec_fst_of_tuple (v.map f) (Y.map f) := by
  ext i j; simp [primrec_fst_of_tuple]
theorem polar_map_commutes {S : Type} [CommRing S] (f : R →+* S) (x : real_matrix g R) : (commutator_kronecker x).map f = commutator_kronecker (x.map f) := by
  ext p q
  simp [commutator_kronecker, kroneckerMap_apply, one_apply, apply_ite f]
def polar_linear_map (R : Type) [CommRing R] : real_matrix g R →ₗ[R] indexed_function g R where
  toFun := commutator_kronecker
  map_add' x y := lin_map_injective fun A => by simp only [list_append_stream_beyond_length, lin_map_commutator]; noncomm_ring
  map_smul' a x := lin_map_injective fun A => by simp [lin_map_smul, lin_map_commutator, smul_sub]
theorem polar_sub (x y : real_matrix g R) : commutator_kronecker (x - y) = commutator_kronecker x - commutator_kronecker y := (polar_linear_map R).map_sub x y
theorem polar_add_x (x y : real_matrix g R) : commutator_kronecker (x + y) = commutator_kronecker x + commutator_kronecker y := (polar_linear_map R).map_add x y
theorem polar_smul_x (a : R) (x : real_matrix g R) : commutator_kronecker (a • x) = a • commutator_kronecker x := (polar_linear_map R).map_smul a x
theorem polar_comm_x (x y : real_matrix g R) : commutator_kronecker (x * y - y * x) = commutator_kronecker x * commutator_kronecker y - commutator_kronecker y * commutator_kronecker x :=
  lin_map_injective fun A => by simp only [lin_map_sub, lin_map_mul_composition, lin_map_commutator]; noncomm_ring
theorem bracket_expand (a b : real_matrix g R) (y : indexed_function g R) : left_minus_right_mul a b y = commutator_kronecker a * y - y * commutator_kronecker b := rfl
theorem bracket_sub_bilinear (a b a' b' : real_matrix g R) : left_minus_right_mul (a - a') (b - b') = left_minus_right_mul a b - left_minus_right_mul a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, bracket_expand, polar_sub]; noncomm_ring
theorem polar_cubic_identity (a : real_matrix g R) (h : a * a = -1) : commutator_kronecker a * commutator_kronecker a * commutator_kronecker a + 4 • commutator_kronecker a = 0 :=
  lin_map_injective fun A => by
    have : (4 • commutator_kronecker a : indexed_function g R) = commutator_kronecker a + commutator_kronecker a + commutator_kronecker a + commutator_kronecker a := by abel
    simp only [this, list_append_stream_beyond_length, lin_map_mul_composition, lin_map_commutator, lin_map_zero]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem bracket_aa_polynomial_annihilator (a : real_matrix g R) (h : a * a = -1) : left_minus_right_mul a a * (left_minus_right_mul a a ^ 2 + 4) * (left_minus_right_mul a a ^ 2 + 16) = 0 := by
  have k := polar_cubic_identity a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, bracket_expand, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize commutator_kronecker a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem norm_mul_group_action_estimates (γ δ : multiplicative_submultiplicative g) : gamma_matrix_over_ring R (γ * δ) = gamma_matrix_over_ring R γ * gamma_matrix_over_ring R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem norm_one_group_action_estimates : gamma_matrix_over_ring R (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem gamma_matrix_norm_inverse_right (γ : multiplicative_submultiplicative g) : gamma_matrix_over_ring R γ * gamma_matrix_over_ring R γ⁻¹ = 1 := by rw [← norm_mul_group_action_estimates, mul_inv_cancel, norm_one_group_action_estimates]
theorem gamma_matrix_norm_inverse_left (γ : multiplicative_submultiplicative g) : gamma_matrix_over_ring R γ⁻¹ * gamma_matrix_over_ring R γ = 1 := by rw [← norm_mul_group_action_estimates, inv_mul_cancel, norm_one_group_action_estimates]
theorem norm_inv_eq_inv_norm (γ : multiplicative_submultiplicative g) : (gamma_matrix_over_ring R γ)⁻¹ = gamma_matrix_over_ring R γ⁻¹ := Matrix.inv_eq_right_inv (gamma_matrix_norm_inverse_right γ)
theorem group_action_mul_group_action_estimates (γ δ : multiplicative_submultiplicative g) (x : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R (γ * δ) x = conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R δ x) := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, _root_.mul_inv_rev, norm_mul_group_action_estimates, mul_assoc]
theorem group_action_one_group_action_estimates (x : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R (1 : multiplicative_submultiplicative g) x = x := by simp [conjugate_by_gamma_group_action_analytic_solution, norm_one_group_action_estimates]
theorem group_action_mul_linear (γ : multiplicative_submultiplicative g) (x y : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R γ (x * y) = conjugate_by_gamma_group_action_analytic_solution R γ x * conjugate_by_gamma_group_action_analytic_solution R γ y := by
  have := gamma_matrix_norm_inverse_left (R := R) γ
  simp only [conjugate_by_gamma_group_action_analytic_solution]
  linear_combination (norm := noncomm_ring) -(gamma_matrix_over_ring R γ * x * this * y * gamma_matrix_over_ring R γ⁻¹)
theorem group_action_sub (γ : multiplicative_submultiplicative g) (x y : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R γ (x - y) = conjugate_by_gamma_group_action_analytic_solution R γ x - conjugate_by_gamma_group_action_analytic_solution R γ y := by
  simp only [conjugate_by_gamma_group_action_analytic_solution]; noncomm_ring
theorem group_action_inv_left_group_action_estimates (γ : multiplicative_submultiplicative g) (x : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R γ⁻¹ x) = x := by rw [← group_action_mul_group_action_estimates, mul_inv_cancel, group_action_one_group_action_estimates]
theorem group_action_inv_right (γ : multiplicative_submultiplicative g) (x : real_matrix g R) : conjugate_by_gamma_group_action_analytic_solution R γ⁻¹ (conjugate_by_gamma_group_action_analytic_solution R γ x) = x := by rw [← group_action_mul_group_action_estimates, inv_mul_cancel, group_action_one_group_action_estimates]
theorem action_eq_conjugation (γ : multiplicative_submultiplicative g) (A : real_matrix g R) : primrec_fst_of_tuple ((kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R)) A = conjugate_by_gamma_group_action_analytic_solution R γ A := by
  have : (kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R) = gamma_matrix_over_ring R γ ⊗ₖ (gamma_matrix_over_ring R γ⁻¹)ᵀ := by
    ext p q; simp [kronecker_conjugation_matrix, gamma_matrix_over_ring, kroneckerMap_apply]
  rw [this, action_tensor_product, transpose_transpose]; rfl
theorem action_intertwines_embedding (γ : multiplicative_submultiplicative g) (A : real_matrix g R) :
    (kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R) * commutator_kronecker A = commutator_kronecker (conjugate_by_gamma_group_action_analytic_solution R γ A) * (kronecker_conjugation_matrix γ).map (Int.cast : ℤ → R) :=
  lin_map_injective fun Y => by simp only [lin_map_mul_composition, lin_map_commutator, action_eq_conjugation, group_action_sub, group_action_mul_linear]
theorem gamma_preserves_j_form (γ : multiplicative_submultiplicative g) : (gamma_matrix_over_ring R γ)ᵀ * J (Fin g) R * gamma_matrix_over_ring R γ = J (Fin g) R := by
  have h := congrArg (fun M : real_matrix g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [left_kernel_of_one_minus_eps] at h; exact h
theorem action_preserves_isotropic (γ : multiplicative_submultiplicative g) (x : real_matrix g R) (h : subring_second_projection_condition x) : subring_second_projection_condition (conjugate_by_gamma_group_action_analytic_solution R γ x) := by
  have h1 := gamma_preserves_j_form (R := R) γ
  have h2 := gamma_matrix_norm_inverse_right (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [subring_second_projection_condition, conjugate_by_gamma_group_action_analytic_solution, transpose_mul] at h ⊢
  generalize gamma_matrix_over_ring R γ⁻¹ = b at *
  generalize gamma_matrix_over_ring R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem sub_preserves_isotropic {x y : real_matrix g R} (h : subring_second_projection_condition x) (k : subring_second_projection_condition y) : subring_second_projection_condition (x - y) := by
  simp only [subring_second_projection_condition, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem matrix_rep_mul_group_action_estimates (γ δ : multiplicative_submultiplicative g) : kronecker_conjugation_matrix (γ * δ) = kronecker_conjugation_matrix γ * kronecker_conjugation_matrix δ := by
  simp only [kronecker_conjugation_matrix, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem matrix_rep_one_group_action_estimates : kronecker_conjugation_matrix (1 : multiplicative_submultiplicative g) = 1 := by simp [kronecker_conjugation_matrix]
theorem matrix_rep_inv_right (γ : multiplicative_submultiplicative g) : kronecker_conjugation_matrix γ * kronecker_conjugation_matrix γ⁻¹ = 1 := by rw [← matrix_rep_mul_group_action_estimates, mul_inv_cancel, matrix_rep_one_group_action_estimates]
theorem matrix_rep_inv_left (γ : multiplicative_submultiplicative g) : kronecker_conjugation_matrix γ⁻¹ * kronecker_conjugation_matrix γ = 1 := by rw [← matrix_rep_mul_group_action_estimates, inv_mul_cancel, matrix_rep_one_group_action_estimates]
theorem conjugation_over_int (γ : multiplicative_submultiplicative g) (A : real_matrix g ℤ) : primrec_fst_of_tuple (kronecker_conjugation_matrix γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [kronecker_conjugation_matrix, action_tensor_product, transpose_transpose]
theorem inv_mul_cancel_left_2 (γ : multiplicative_submultiplicative g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem mul_inv_cancel_left_2 (γ : multiplicative_submultiplicative g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem conjugation_commutes_with_embedding (γ : multiplicative_submultiplicative g) (x : real_matrix g ℤ) : kronecker_conjugation_matrix γ * commutator_kronecker x * kronecker_conjugation_matrix γ⁻¹ = commutator_kronecker (γ.1 * x * (γ⁻¹).1) :=
  lin_map_injective fun A => by
    have h := inv_mul_cancel_left_2 γ
    simp only [lin_map_mul_composition, lin_map_commutator, conjugation_over_int, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section adjugate_times_eval
variable {m n k : Type} {l : ℕ}
theorem det_divisible_right_mul [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : derivation_structure_standard_etale_charts l y) : derivation_structure_standard_etale_charts l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem det_divisible_left_mul [Fintype n] {x : Matrix m n ℤ} (h : derivation_structure_standard_etale_charts l x) (y : Matrix n k ℤ) : derivation_structure_standard_etale_charts l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem det_divisible_add {x y : Matrix m n ℤ} (h : derivation_structure_standard_etale_charts l x) (h' : derivation_structure_standard_etale_charts l y) : derivation_structure_standard_etale_charts l (x + y) := fun a b => (h a b).add (h' a b)
theorem det_divisible_sub {x y : Matrix m n ℤ} (h : derivation_structure_standard_etale_charts l x) (h' : derivation_structure_standard_etale_charts l y) : derivation_structure_standard_etale_charts l (x - y) := fun a b => (h a b).sub (h' a b)
theorem det_divisible_neg {x : Matrix m n ℤ} (h : derivation_structure_standard_etale_charts l x) : derivation_structure_standard_etale_charts l (-x) := fun a b => (h a b).neg_right
end adjugate_times_eval
theorem congruent_inv_preserved {N : ℕ} (γ : multiplicative_submultiplicative g) (h : approx_mod_integer N γ.1 1) : approx_mod_integer N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, mul_inv_cancel_left_2]; simp
  have h2 : derivation_structure_standard_etale_charts N ((γ⁻¹).1 - 1) := this ▸ det_divisible_neg (det_divisible_right_mul _ h)
  exact h2
theorem congruent4_implies_det_divisible (γ : multiplicative_submultiplicative g) (h : approx_mod_integer 4 γ.1 1) : derivation_structure_standard_etale_charts 4 (kronecker_conjugation_matrix γ - 1) := by
  intro p q
  have e : (kronecker_conjugation_matrix γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : real_matrix g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [kronecker_conjugation_matrix, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((congruent_inv_preserved γ h _ _).mul_left _)
theorem det_mul_homomorphism_group_action_estimates (x y : indexed_function g ℤ) : int_to_real_matrix (x * y) = int_to_real_matrix x * int_to_real_matrix y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem det_sub_homomorphism (x y : indexed_function g ℤ) : int_to_real_matrix (x - y) = int_to_real_matrix x - int_to_real_matrix y := by ext; simp [int_to_real_matrix]
theorem det_one_group_action_estimates : int_to_real_matrix (1 : indexed_function g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem toR_jacobian_eq (x : real_matrix g ℤ) : toR (int_to_rat_matrix x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, int_to_rat_matrix]
theorem det_commutes_with_real_cast (x : real_matrix g ℤ) : int_to_real_matrix (commutator_kronecker x) = commutator_kronecker (x.map (Int.cast : ℤ → ℝ)) := polar_map_commutes (Int.castRingHom ℝ) x
theorem det_conjugation_exchange (γ : multiplicative_submultiplicative g) (A : real_matrix g ℝ) : int_to_real_matrix (kronecker_conjugation_matrix γ) * commutator_kronecker A = commutator_kronecker (conjugate_by_gamma_group_action_analytic_solution ℝ γ A) * int_to_real_matrix (kronecker_conjugation_matrix γ) := action_intertwines_embedding γ A
theorem norm_mul_inv_eq_one (γ : multiplicative_submultiplicative g) : int_to_real_matrix (kronecker_conjugation_matrix γ) * int_to_real_matrix (kronecker_conjugation_matrix γ⁻¹) = 1 := by rw [← det_mul_homomorphism_group_action_estimates, matrix_rep_inv_right, det_one_group_action_estimates]
theorem norm_inv_mul_eq_one (γ : multiplicative_submultiplicative g) : int_to_real_matrix (kronecker_conjugation_matrix γ⁻¹) * int_to_real_matrix (kronecker_conjugation_matrix γ) = 1 := by rw [← det_mul_homomorphism_group_action_estimates, matrix_rep_inv_left, det_one_group_action_estimates]
theorem norm_equivariance_of_mul (γ δ : multiplicative_submultiplicative g) (a b : real_matrix g ℝ) (y : indexed_function g ℝ) : left_minus_right_mul (conjugate_by_gamma_group_action_analytic_solution ℝ γ a) (conjugate_by_gamma_group_action_analytic_solution ℝ δ b) (int_to_real_matrix (kronecker_conjugation_matrix γ) * y * int_to_real_matrix (kronecker_conjugation_matrix δ⁻¹)) =
    int_to_real_matrix (kronecker_conjugation_matrix γ) * left_minus_right_mul a b y * int_to_real_matrix (kronecker_conjugation_matrix δ⁻¹) := by
  have h1 := det_conjugation_exchange γ a
  have h2 := det_conjugation_exchange δ⁻¹ (conjugate_by_gamma_group_action_analytic_solution ℝ δ b)
  rw [group_action_inv_right] at h2
  simp only [bracket_expand]
  linear_combination (norm := noncomm_ring) -(h1 * y * int_to_real_matrix (kronecker_conjugation_matrix δ⁻¹)) - int_to_real_matrix (kronecker_conjugation_matrix γ) * y * h2
theorem equivariance_of_embedding (sum_type_cardinality_bound : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g ∧ cast_to_complex (H_det_one γ.1 τ) = conjugate_by_gamma_group_action_analytic_solution ℝ γ (cast_to_complex τ) := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := sum_type_cardinality_bound g
  obtain ⟨box_power, box_scalar_multiple, -⟩ := (a_le_t_minus_invR_times_J_with_Q _ (a2 γ).1).2 τ h
  rw [a1, box_scalar_multiple, toR_jacobian_eq]
  exact ⟨box_power, congrArg (fun z => gamma_matrix_over_ring ℝ γ * cast_to_complex τ * z) (norm_inv_eq_inv_norm γ)⟩

theorem ring_homomorphism_properties_holds : ring_homomorphism_properties := fun _ => ⟨matrix_rep_mul_group_action_estimates, matrix_rep_one_group_action_estimates, congruent4_implies_det_divisible, fun x => by rw [det_commutes_with_real_cast, toR_jacobian_eq],
  fun x => polar_map_commutes ofRealHom x, fun R _ => ⟨lin_map_mul_composition, fun _ _ => lin_map_injective, lin_map_commutator,
    fun γ A => ⟨action_eq_conjugation γ A, action_intertwines_embedding γ A⟩, ⟨polar_linear_map R, fun _ => rfl⟩, polar_comm_x, bracket_aa_polynomial_annihilator⟩⟩

section mollified_bound
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem bound_mono_real {x : Matrix m n R} (h : bounded_by_m a x) (hab : a ≤ b) : bounded_by_m b x := fun i j => (h i j).trans hab
theorem entrywise_bound_mul [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : bounded_by_m a x) (h' : bounded_by_m b y) :
    bounded_by_m (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem entrywise_bound_add_group_action_estimates {x y : Matrix m n R} (h : bounded_by_m a x) (h' : bounded_by_m b y) : bounded_by_m (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem entrywise_bound_sub_group_action_estimates {x y : Matrix m n R} (h : bounded_by_m a x) (h' : bounded_by_m b y) : bounded_by_m (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem entrywise_bound_neg_group_action_estimates {x : Matrix m n R} (h : bounded_by_m a x) : bounded_by_m a (-x) := fun i j => by simpa using h i j
theorem entrywise_bound_transpose_group_action_estimates {x : Matrix m n R} (h : bounded_by_m a x) : bounded_by_m a xᵀ := fun i j => h j i
theorem entrywise_bound_one [DecidableEq n] [NormOneClass R] : bounded_by_m 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem entrywise_bound_kronecker {x : Matrix m m R} {y : Matrix n n R} (h : bounded_by_m a x) (h' : bounded_by_m b y) : bounded_by_m (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem entrywise_bound_int_cast_iff {x : Matrix m n ℤ} : bounded_by_m a (x.map (Int.cast : ℤ → ℝ)) ↔ bounded_by_m a x := by
  simp only [bounded_by_m, map_apply, Int.norm_cast_real]
theorem entrywise_bound_ofReal_iff {x : Matrix m n ℝ} : bounded_by_m a (x.map ofReal) ↔ bounded_by_m a x := by
  simp only [bounded_by_m, map_apply, Complex.norm_real]
end mollified_bound
theorem entrywise_bound_triangle_ineq {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : real_matrix g R} (h : bounded_by_m a x) :
    bounded_by_m (2 * a) (commutator_kronecker x) := bound_mono_real (entrywise_bound_sub_group_action_estimates (entrywise_bound_kronecker h entrywise_bound_one) (entrywise_bound_kronecker entrywise_bound_one (entrywise_bound_transpose_group_action_estimates h))) (by linarith)
theorem exists_nat_ceil_dominates_power (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end matrix_quadratic_form_bounds.number_theoretic_transfer.G

import Proofs.diophantine_approximation_3
import Proofs.quadratic_form_separation
import Proofs.ultrafilter_limit_existence
import Proofs.orbit_lie_algebra
import Proofs.equivariant_homomorphism
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
scoped notation:max "𝐐[" D ", " y "]" => N.A.quasi_parallelogram_law (N.special_point_condition.iterate_f_bound D) (N.special_point_condition.witt_vector_twist D y)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x y u v h : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ} {P : gl_int D.n} {T : ℝ}

theorem quadratic_form_equals_bilinear (y v : vec_2 D.n ℝ) : evaluation_norm_bound D y v = 𝐐[D, y] v v := (twisted_bilinear_form_eval y v v).symm
theorem D_satisfies_property_2 (D : data_bundle_almost_complex_lattice_automorphic) : matrix_entrywise_differentiable_analytic_growth_bounds_2 D := N.special_point_condition.good_dim lemma_n rational_basis_decomposition_theorem trivial_prop_assertion N.matrix_exponential_convergence.matrix_exp_properties_hold
  (N.exp_derivative_projection.lt_of_lt_x arc_relation_property_instance eventual_algebraicity_holds (N.conjugate_transpose_eigenvalue.jet_universe_contains_special_set arc_relation_property_instance eventual_algebraicity_holds) N.matrix_exponential_convergence.matrix_exp_properties_hold)
theorem matrix_entry_bound_conjTranspose (h : y ∈ D.X) : cartan_involution_structure (iterate_f_bound D) (witt_vector_twist D y) := ad_kernel_isotropic_subspace (X_mem_domain_of_L h)

theorem nat_le_pow_T {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem nat_le_pow_main_reduction_assembly {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [nat_le_pow_T l t]
theorem computable_pred_nat_le_computable_function_closure_5 (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem sum_le_pow_succ (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem product_le_pow_sum (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem det_bound_by_entry_bound_main_reduction_assembly {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : sq_matrix m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (product_le_pow_sum t ?_ (computable_pred_nat_le_computable_function_closure_5 t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (nat_le_pow_main_reduction_assembly l t) m).trans ((pow_mul T n m).ge.trans (computable_pred_nat_le_computable_function_closure_5 t (by gcongr))))
theorem for_rationals {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem coe_vec_apply_eq (v : vec_2 n ℤ) (i : Fin n) : int_to_real_matrix_map v i = v i := Rat.cast_intCast _
theorem matrix_mul_cast_commutes {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : vec_2 n ℤ) : int_to_real_matrix_map (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ int_to_real_matrix_map v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem int_cast_injective_main_reduction_assembly : Function.Injective (int_to_real_matrix_map (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem lattice_real_eq_lattice_int_cast : transpose_relation D.L ℝ = (transpose_relation D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem bracket_cast_eq_ad_mulVec (a b : vec_2 D.n ℤ) : ⁅int_to_real_matrix_map a, int_to_real_matrix_map b⁆ = int_to_real_matrix_map (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ int_to_real_matrix_map b) (N.special_point_condition.ad_compat_cast a)).trans (matrix_mul_cast_commutes _ b).symm
theorem dot_product_cast_compat (a b : vec_2 D.n ℤ) : iterate_f_bound D (int_to_real_matrix_map a) (int_to_real_matrix_map b) = (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ b : ℤ) := by
  show int_to_real_matrix_map a ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map b = _
  rw [lattice_real_eq_lattice_int_cast, ← matrix_mul_cast_commutes]
  simp [dotProduct]
def int_to_real_addMonoidHom (n : ℕ) : vec_2 n ℤ →+ vec_2 n ℝ := .mk' int_to_real_matrix_map fun _ _ => funext fun _ => by simp
def int_lattice_subgroup (n : ℕ) : AddSubgroup (vec_2 n ℝ) := (int_to_real_addMonoidHom n).range
theorem int_cast_mem_lattice (a : vec_2 n ℤ) : int_to_real_matrix_map a ∈ int_lattice_subgroup n := ⟨a, rfl⟩
theorem lattice_closed_under_bracket : u ∈ int_lattice_subgroup D.n → v ∈ int_lattice_subgroup D.n → ⁅u, v⁆ ∈ int_lattice_subgroup D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (bracket_cast_eq_ad_mulVec a b).symm⟩
theorem bilinear_form_on_lattice_is_integer : u ∈ int_lattice_subgroup D.n → v ∈ int_lattice_subgroup D.n → ∃ m : ℤ, iterate_f_bound D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, dot_product_cast_compat a b⟩
theorem int_matrix_maps_lattice_into_lattice (A : sq_matrix n ℤ) {u : vec_2 n ℝ} : u ∈ int_lattice_subgroup n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ int_lattice_subgroup n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, matrix_mul_cast_commutes A a⟩
theorem int_scalar_maps_lattice_into_lattice {c : ℝ} (k : ∃ m : ℤ, c = m) {u : vec_2 n ℝ} (a : u ∈ int_lattice_subgroup n) : c • u ∈ int_lattice_subgroup n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem bounded_scalar_multiple_iff {t : sq_matrix n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : sq_matrix n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • over_morphism_component_properties t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem scaled_rational_matrix_maps_lattice_into_lattice {t : sq_matrix n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : vec_2 n ℝ} (a : u ∈ int_lattice_subgroup n) : (q : ℝ) • over_morphism_component_properties t *ᵥ u ∈ int_lattice_subgroup n := by
  obtain ⟨A, e⟩ := bounded_scalar_multiple_iff k
  rw [← smul_mulVec, ← e]
  exact int_matrix_maps_lattice_into_lattice A a

def fin2_to_int_embedding (P : gl_int D.n) : Module.Basis (Fin D.n) ℝ (vec_2 D.n ℝ) := .ofEquivFun (toLin'OfInv (gl_int_to_matrix_R_inv P).1 (gl_int_to_matrix_R_inv P).2)
theorem lattice_basis_repr_eq_inv_mulVec (x : vec_2 D.n ℝ) (i : Fin D.n) : (fin2_to_int_embedding P).repr x i = (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i := rfl
theorem basis_vector_as_matrix_times_standard_basis (i : Fin D.n) : fin2_to_int_embedding P i = gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem basis_vector_as_transpose_row (i : Fin D.n) : fin2_to_int_embedding P i = int_to_real_matrix_map (P.1ᵀ i) := (basis_vector_as_matrix_times_standard_basis i).trans (funext fun j => by simp)
theorem basis_vector_in_lattice (i : Fin D.n) : fin2_to_int_embedding P i ∈ int_lattice_subgroup D.n := ⟨_, (basis_vector_as_transpose_row i).symm⟩
theorem basis_repr_is_integer (a : u ∈ int_lattice_subgroup D.n) (i : Fin D.n) : ∃ m : ℤ, (fin2_to_int_embedding P).repr u i = m :=
  let ⟨b, e⟩ := int_matrix_maps_lattice_into_lattice P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (coe_vec_apply_eq b i)⟩
theorem divisibility_mul_matrix_product (γ : gl_int D.n) (i : Fin D.n) : fin2_to_int_embedding (γ * P) i = gl_int_to_matrix_R ℝ γ *ᵥ fin2_to_int_embedding P i := by rw [basis_vector_as_matrix_times_standard_basis, basis_vector_as_matrix_times_standard_basis, mulVec_mulVec, gl_int_to_matrix_R_mul]
theorem matrix_times_vector_as_linear_combination (c : vec_2 D.n ℝ) : gl_int_to_matrix_R ℝ P *ᵥ c = ∑ i, c i • fin2_to_int_embedding P i := by
  rw [← (fin2_to_int_embedding P).sum_repr (gl_int_to_matrix_R ℝ P *ᵥ c)]
  simp only [lattice_basis_repr_eq_inv_mulVec, mulVec_mulVec, (gl_int_to_matrix_R_inv P).2, one_mulVec]
def mk_derivative_from_leibniz (P : gl_int D.n) (i : Fin D.n) : vec_2 D.n ℝ := int_to_real_matrix_map ((transpose_relation D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def evaluate_group_homomorphism_at_point (D : data_bundle_almost_complex_lattice_automorphic) : ℝ := ((transpose_relation D.L ℤ).det : ℤ)
theorem det_D_as_real_eq_real_det : evaluate_group_homomorphism_at_point D = (transpose_relation D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem det_D_nonzero : evaluate_group_homomorphism_at_point D ≠ 0 := det_D_as_real_eq_real_det.trans_ne (M_nonsingular D.mem)
theorem dual_basis_pairing_formula (x : vec_2 D.n ℝ) (i : Fin D.n) : iterate_f_bound D x (mk_derivative_from_leibniz P i) = evaluate_group_homomorphism_at_point D * (fin2_to_int_embedding P).repr x i := by
  rw [lattice_basis_repr_eq_inv_mulVec]
  show x ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map _ = _
  rw [lattice_real_eq_lattice_int_cast, ← matrix_mul_cast_commutes, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, evaluate_group_homomorphism_at_point, Finset.mul_sum, coe_vec_apply_eq, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem group_action_preserves_bracket (a : N.is_good_transform D g) (u v : vec_2 D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := parabolic_automorphism_structure.commutator_x a.2 u v
theorem group_action_preserves_bilinear_form (a : N.is_good_transform D g) (u v : vec_2 D.n ℝ) : iterate_f_bound D (g *ᵥ u) (g *ᵥ v) = iterate_f_bound D u v := by
  show (g *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, parabolic_automorphism_structure.transpose_relation a.2 (mul_nonsing_inv _ a.1)]
theorem group_action_commutes_with_cross_product (a : N.is_good_transform D g) (y v : vec_2 D.n ℝ) : witt_vector_twist D (g *ᵥ y) (g *ᵥ v) = g *ᵥ witt_vector_twist D y v := by
  rw [(D_satisfies_property_2 D).coefficient_true_branch, (D_satisfies_property_2 D).coefficient_true_branch, mulVec_add, mulVec_smul, group_action_preserves_bracket a, group_action_preserves_bracket a]
theorem quadratic_form_invariance_under_group (a : N.is_good_transform D g) (y u v : vec_2 D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [cartan_involution_structure.twisted_bilinear_form_eval, cartan_involution_structure.twisted_bilinear_form_eval, group_action_commutes_with_cross_product a, group_action_preserves_bilinear_form a]
theorem group_action_surjective (a : N.is_good_transform D g) (v : vec_2 D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem rational_point_implies_lattice_condition {l : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D l) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment a).1.1), hom_equivariance_of_ad a.2.2⟩, a.2.2.2⟩
theorem membership_implies_lattice_condition {M : ℕ} {γ : gl_int D.n} (a : γ ∈ D.tag_of M) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ) :=
  have b := ((field_property_instance D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance b.1⟩, fun _ => bounded_lattice_approximation.action_preserves_parabolic b.1⟩

theorem quadratic_form_bound_on_lattice (h : y ∈ special_mu_set D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [cartan_involution_structure.twisted_bilinear_form_eval, show witt_vector_twist D y y = y from left_inverse_on_vector, show iterate_f_bound D y y = _ from ad_trace_bilinear_form y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem swap_sum_components {θ : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ} (C : cartan_involution_structure (iterate_f_bound D) θ) (x v : vec_2 D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * quasi_parallelogram_law (iterate_f_bound D) θ x x) * quasi_parallelogram_law (iterate_f_bound D) θ v v := by
  have k : ∀ u, |iterate_f_bound D u u| ≤ quasi_parallelogram_law (iterate_f_bound D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.real_inner_product_compatibility u u).trans_eq (pow_two _).symm) (C.twisted_form_nonneg u) |> abs_le.2
  have e := C.action_preserves_membership x v ⁅x, v⁆
  rw [cartan_involution_structure.twisted_bilinear_form_eval, (D_satisfies_property_2 D).coefficient_true_branch, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.has_transition x v]

variable (D) in
def bounded_quadratic_form_condition_main_reduction_assembly (x : vec_2 D.n ℝ) (P : gl_int D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (fin2_to_int_embedding P i) (fin2_to_int_embedding P i) ≤ T
theorem bounded_quadratic_form_condition_main_reduction_assembly.perturbed_point (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) {Z : ℕ} (l : T ≤ Z) : section_data D Z x := ⟨s.1, fun a a0 => by
  have C := matrix_entry_bound_conjTranspose s.1
  obtain ⟨i, k⟩ : ∃ i, iterate_f_bound D (fin2_to_int_embedding P i) (int_to_real_matrix_map a) ≠ 0 := not_forall.1 fun z => a0 (int_cast_injective_main_reduction_assembly ((C.Q_to_B fun u =>
    LinearMap.congr_fun ((fin2_to_int_embedding P).ext (f₁ := (iterate_f_bound D).flip (int_to_real_matrix_map a)) (f₂ := 0) z) u).trans (map_zero (int_to_real_addMonoidHom _)).symm))
  exact (for_rationals (bilinear_form_on_lattice_is_integer (basis_vector_in_lattice i) (int_cast_mem_lattice a)) k).trans ((C.real_inner_product_compatibility _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.twisted_form_nonneg _)).trans_eq (congrArg _ (twisted_bilinear_form_eval _ _ _))))⟩
theorem integer_bound_lower_bound {Z : ℕ} (s : section_data D Z x) (a : u ∈ int_lattice_subgroup D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (twisted_bilinear_form_eval _ _ _).symm)
theorem bounded_quadratic_form_condition_main_reduction_assembly.mono (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) {T' : ℝ} (l : T ≤ T') : bounded_quadratic_form_condition_main_reduction_assembly D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem Q_leq_hom_subgroup (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (fin2_to_int_embedding P).repr v i ^ 2 * 𝐐[D, x] (fin2_to_int_embedding P i) (fin2_to_int_embedding P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (matrix_entry_bound_conjTranspose h).sum_quadratic_bound_filtration_weight_decomposition (s := Finset.univ) fun i _ => (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le (k i)
  rwa [(fin2_to_int_embedding P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def exp_decay_factor (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem bounded_quadratic_form_condition_main_reduction_assembly.dual_rep (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (l : D.n ≤ n) : evaluate_group_homomorphism_at_point D ^ 2 ≤ T ^ exp_decay_factor n ∧ ∀ i, 𝐐[D, x] (mk_derivative_from_leibniz P i) (mk_derivative_from_leibniz P i) ≤ T ^ exp_decay_factor n := by
  have C := matrix_entry_bound_conjTranspose s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (gl_int_to_matrix_R ℝ P)ᵀ * transpose_relation D.L ℝ * gl_int_to_matrix_R ℝ P := ⟨_, rfl⟩
  have kappa_injective : ∀ c j, (K *ᵥ c) j = iterate_f_bound D (fin2_to_int_embedding P j) (gl_int_to_matrix_R ℝ P *ᵥ c) := fun c j => by
    show _ = fin2_to_int_embedding P j ⬝ᵥ transpose_relation D.L ℝ *ᵥ _
    rw [basis_vector_as_matrix_times_standard_basis, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have matrix_right_inverse : ∀ i j, |K i j| ≤ T := fun i j => by
    have := kappa_injective (Pi.single j 1) i
    rw [← basis_vector_as_matrix_times_standard_basis, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.real_inner_product_compatibility _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.twisted_form_nonneg _) (by linarith)).trans_eq (pow_two _).symm
  have matrix_left_inverse : K.det = evaluate_group_homomorphism_at_point D := by
    have : (gl_int_to_matrix_R ℝ P).det * (gl_int_to_matrix_R ℝ P).det = 1 := by
      rw [show (gl_int_to_matrix_R ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, det_D_as_real_eq_real_det, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact product_le_pow_sum t a a (abs_nonneg _)
  refine ⟨(sq _ (matrix_left_inverse ▸ det_bound_by_entry_bound_main_reduction_assembly l t matrix_right_inverse)).trans (computable_pred_nat_le_computable_function_closure_5 t (by rw [exp_decay_factor]; omega)), fun i => ?_⟩
  have unit_shift_lemma : K *ᵥ gl_int_to_matrix_R ℝ P⁻¹ *ᵥ mk_derivative_from_leibniz P i = evaluate_group_homomorphism_at_point D • Pi.single i 1 := funext fun j => by
    rw [kappa_injective, mulVec_mulVec, (gl_int_to_matrix_R_inv P).1, one_mulVec, dual_basis_pairing_formula, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace unit_shift_lemma := congrArg (K.adjugate *ᵥ ·) unit_shift_lemma
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, matrix_left_inverse, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at unit_shift_lemma
  replace unit_shift_lemma := smul_right_injective _ det_D_nonzero unit_shift_lemma
  refine (Q_leq_hom_subgroup s.1 (P := P) fun j => product_le_pow_sum t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.twisted_form_nonneg _)).trans
    ((product_le_pow_sum t ((pow_two _).trans_le (product_le_pow_sum t (nat_le_pow_main_reduction_assembly l t) (nat_le_pow_main_reduction_assembly l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (computable_pred_nat_le_computable_function_closure_5 t (by rw [exp_decay_factor]; omega)))
  rw [lattice_basis_repr_eq_inv_mulVec, unit_shift_lemma, col_apply, adjugate_apply]
  refine det_bound_by_entry_bound_main_reduction_assembly l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, matrix_right_inverse a b]
theorem restrict_upper (h : x ∈ D.X) (v : vec_2 D.n ℝ) (i : Fin D.n) : (fin2_to_int_embedding P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (mk_derivative_from_leibniz P i) (mk_derivative_from_leibniz P i) := by
  refine le_trans ?_ ((matrix_entry_bound_conjTranspose h).real_inner_product_compatibility _ _)
  rw [dual_basis_pairing_formula, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (for_rationals ⟨_, rfl⟩ det_D_nonzero)

def option_elim_int (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem determinant_identity_main_reduction_assembly (a : Option (Fin D.n) → ℤ) (b : ℤ) : real_span_lie (unit_congruence_pair P (a ∘ some) b) = analytic_continuation_data (fin2_to_int_embedding P) a b :=
  le_antisymm (real_span_le_iff.2 ((Submodule.span_le (p := N.special_point_condition.block_extract_lower_right (analytic_continuation_data (fin2_to_int_embedding P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (basis_vector_as_transpose_row (P := P) i ▸ filtered_submodule_antitone l (basis_element_in_filtered_submodule i) : int_to_real_matrix_map (P.1ᵀ i) ∈ analytic_continuation_data (fin2_to_int_embedding P) a b))))
    (filtered_submodule_minimal fun i l => (basis_vector_as_transpose_row (P := P) i).symm ▸ coe_mem_real_span (Submodule.subset_span ⟨i, l, rfl⟩))
theorem linear_map_dot_product_identity (φ : ℝ →ₗ[ℚ] ℚ) (x : vec_2 D.n ℝ) (z : vec_2 D.n ℚ) : (φ ∘ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ z = φ (iterate_f_bound D (int_to_rat_coe z) x) := by
  have : transpose_relation D.L ℝ = map_to_real_x (transpose_relation D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (int_to_rat_coe z ⬝ᵥ transpose_relation D.L ℝ *ᵥ x)
  rw [dot_product_symmetry, ← qlinear_map_matrix_vecMul_commute, this]
  simp only [dotProduct, map_sum, int_to_rat_coe, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem submodule_duality_characterization {W : ℤ → nat_le_mul_class D.n} {V : ℤ → Submodule ℝ (vec_2 D.n ℝ)} (e : ∀ b, real_span_lie (W b) = V b) :
    N.step_function_structure_entropy_decomposition_determinant D W ↔ filtration_structure_filtration_weight_decomposition V ∧ Dual (iterate_f_bound D) V := by
  obtain rfl := funext e
  have z : real_span_lie (⊥ : nat_le_mul_class D.n) = ⊥ := le_bot_iff.1 (real_span_le_iff.2 fun x (k : x = 0) => funext fun i => by simp [k, int_to_rat_coe])
  have k : ∀ (S : nat_le_mul_class D.n) x, (∀ u ∈ real_span_lie S, iterate_f_bound D u x = 0) ↔ ∀ u ∈ S, iterate_f_bound D (int_to_rat_coe u) x = 0 := fun S x =>
    real_span_le_iff (W := LinearMap.ker ((iterate_f_bound D).flip x))
  have k' : ∀ u x, iterate_f_bound D (int_to_rat_coe u) (int_to_rat_coe x) = 0 ↔ x ⬝ᵥ transpose_relation D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show iterate_f_bound D (int_to_rat_coe u) (int_to_rat_coe x) = _ from bounded_lattice_approximation.dot_prod_coe_commute u x, Rat.cast_eq_zero, dot_product_symmetry]
  refine ⟨fun F => ⟨⟨fun _ _ l => real_span_mono.2 (F.anti l), F.two_element_finset.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => mem_real_span_top⟩, fun b c => ad_real_span_pair_closure fun x m x' m' => coe_mem_real_span (F.commutator_x b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => real_span_le_iff (W := LinearMap.ker (iterate_f_bound D (int_to_rat_coe u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => toR_mem_span_toR.2 fun φ => (F.dual b _).2 fun u m => by
        rw [linear_map_dot_product_identity, a _ (coe_mem_real_span m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => real_span_mono.1 (F.anti l), F.two_element_finset.imp fun b a =>
    ⟨le_bot_iff.1 (real_span_mono.1 (a.1.le.trans bot_le)), top_le_iff.1 (real_span_mono.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => coe_mem_real_span_iff.1 ((congrArg (· ∈ real_span_lie (W (b + c))) (ad_real_mulVec_coe x x')).mp (F.commutator_x b c _ (coe_mem_real_span m) _ (coe_mem_real_span m'))), fun b x =>
      coe_mem_real_span_iff.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem existence_of_approximating_polynomial {T C : ℕ} (s : pure_shimura_bounds_composite_structure D T C y x h) : ∃ P a ψ, spectral_gap_data (iterate_f_bound D) (witt_vector_twist D x) (fin2_to_int_embedding P) a ψ h (C * Real.log T) ∧ bounded_quadratic_form_condition_main_reduction_assembly D x P T ∧
    y = witt_index_inl D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, real_span_lie (unit_congruence_pair P a b) = analytic_continuation_data (fin2_to_int_embedding P) (option_elim_int a) b := determinant_identity_main_reduction_assembly (option_elim_int a)
  have r : ∀ i, option_elim_int a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨solve_linear_system, zmod_two⟩ := (submodule_duality_characterization w).1 F
  simp only [w, ← basis_vector_as_transpose_row, quadratic_form_equals_bilinear] at k
  exact ⟨P, option_elim_int a, ψ, ⟨matrix_entry_bound_conjTranspose m.1, solve_linear_system, zmod_two, (pp_membership_iff (X_mem_domain_of_L m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem shift_invariance_main_reduction_assembly (p : witt_vector_twist D x h = -h) (e : ⁅u, h⁆ = 0) : witt_vector_twist D (witt_index_inl D u x) h = -h := by
  have k := (D_satisfies_property_2 D).span_covers_top u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (D_satisfies_property_2 D).theta_commutes_with_exponential u x h
variable (S : spectral_gap_data (iterate_f_bound D) (witt_vector_twist D x) (fin2_to_int_embedding P) a ψ h γ)
include S
theorem map_submodule_by_linear (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : spectral_gap_data (iterate_f_bound D) (witt_vector_twist D (witt_index_inl D u x)) (fin2_to_int_embedding P) a ψ h γ :=
  ⟨matrix_entry_bound_conjTranspose ((D_satisfies_property_2 D).mem _ _ m), S.F, S.D, shift_invariance_main_reduction_assembly S.p e, S.three_way_shifted_sum, S.z, S.val_power_bound⟩
theorem bounded_of_succ {b : ℤ} (m : v ∈ analytic_continuation_data (fin2_to_int_embedding P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, witt_index_inl D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (D_satisfies_property_2 D).invariant_under_exponential h x (witt_index_inl D (-h) v) (witt_index_inl D (-h) v)
  rw [(D_satisfies_property_2 D).inv] at e
  refine e.trans_le (N.A.surjectivity_onto_X S.C S.F S.D (N.A.support_function_set S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (D_satisfies_property_2 D).span_covers_top _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem inverse_shift_cancels (i : Option (Fin D.n)) (m : v ∈ analytic_continuation_data (fin2_to_int_embedding P) a (a i)) :
    𝐐[D, witt_index_inl D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := bounded_of_succ S m fun _ => S.mono
theorem quadratic_form_reverse_bound (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : vec_2 D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, witt_index_inl D h x] v v := by
  have S' := map_submodule_by_linear S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.two_element_finset
  refine ((D_satisfies_property_2 D).invariant_under_exponential h x v v).ge.trans (N.A.surjectivity_onto_X S'.C S.F S.D (N.A.support_function_set S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (D_satisfies_property_2 D).span_covers_top _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem membership_main_reduction_assembly (i : Fin D.n) : mk_derivative_from_leibniz P i ∈ analytic_continuation_data (fin2_to_int_embedding P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [dual_basis_pairing_formula, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (filtered_submodule_membership_filtration_weight_decomposition.1 m i z) (by omega))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U

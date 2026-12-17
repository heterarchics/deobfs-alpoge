import Proofs.rational_matrix_cast
import Proofs.coprod_block_matrix
import Proofs.stack_matrix_action
import Proofs.rational_matrix_extend_scalars
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.complexification_eigenspace_projection
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.L augmented_filter_structure Module
open matrix_quadratic_form_bounds (triplet_structure matrix_over tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (submodule_of_sub submatrix_top_left_sum_type toC is_block_upper_triangular)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem apply_group_element_at_index {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem zero_is_bounded_ratio {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← apply_group_element_at_index f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def cast_to_complex (f : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ) : vec_2 n ℂ →ₗ[ℂ] matrix_over G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem complexify_map_composition (f : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : vec_2 n ℂ) : (cast_to_complex f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [cast_to_complex, Fintype.linearCombination_apply, Matrix.sum_apply, toC, theta_series_lie_algebra.analytic_coordinate_subalgebra.linear_map_rat_smul]
theorem phi_coeq_apply (φ : ℂ →ₗ[ℚ] ℚ) (x : vec_2 n ℚ) : φ ∘ bounded_of_le ℂ x = φ 1 • x := funext fun i => by
  simpa [bounded_of_le, mul_comm] using φ.map_smul (x i) 1
theorem complexify_coeq_eq_coeq_map (f : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ) (x : vec_2 n ℚ) : cast_to_complex f (bounded_of_le ℂ x) = map_int_poly_to_rat ℂ (f x) := matrix_eq_of_map_linear_eq fun φ => by
  rw [complexify_map_composition, phi_coeq_apply, map_smul, ← map_smul_rational_matrix_special_eigenspace_transform, one_smul]
theorem map_commutes_with_congruence_construction (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrix_over g ℂ) (v : theta_series_lie_algebra.is_product_function g r ℂ) (S : theta_series_lie_algebra.neighborhood_structure r ℂ) :
    (submodule_of_sub c a v S).map φ = submodule_of_sub (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = map_int_poly_to_rat ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, map_int_poly_to_rat, one_apply, apply_ite], right_mul_map_phi_commutes]; rfl
  rw [submodule_of_sub, submodule_of_sub, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j <;>
    simp [theta_series_lie_algebra.fromBlocks_2, one_apply, apply_ite φ]
theorem span_le_iff {U : nat_le_mul_class n} {V : Submodule ℂ (vec_2 n ℂ)} (h : ∀ u ∈ U, bounded_of_le ℂ u ∈ V) : cons_bit U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem coeq_mem_span {U : nat_le_mul_class n} {u} (h : u ∈ U) : bounded_of_le ℂ u ∈ cons_bit U := Submodule.subset_span ⟨u, h, rfl⟩
theorem imaginary_scalar_mul_injective {x y : vec_2 n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : sq_matrix n ℂ) : Submodule ℂ (vec_2 n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem e2_bv_invertibility {M : sq_matrix n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : sq_matrix n ℂ) (x : vec_2 n ℂ) : vec_2 n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ) (T : triplet_structure G) : vec_2 n ℂ →ₗ[ℂ] triplet_structure G where
  toFun x := tau_matrix T * cast_to_complex f x * extract_row_from_torus T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem equiv_algebraMap (f : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ) (T : triplet_structure G) (x : vec_2 n ℚ) : ev f T (bounded_of_le ℂ x) = tau_matrix T * toC (f x) * extract_row_from_torus T :=
  congrArg (fun A : matrix_over G ℂ => tau_matrix T * A * extract_row_from_torus T) (complexify_coeq_eq_coeq_map f x)
theorem shifted_operator_product_zero {T : triplet_structure (g + r)} (d : (theta_series_lie_algebra.lifted_char_poly_eval T).det ≠ 0) : theta_series_lie_algebra.to_onnf_abbrev T * theta_series_lie_algebra.to_onnf_abbrev T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [theta_series_lie_algebra.to_onnf_abbrev, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem injective_eventually {T : triplet_structure (g + r)} (d : (theta_series_lie_algebra.lifted_char_poly_eval T).det ≠ 0) {A : matrix_over (g + r) ℂ} (h : theta_series_lie_algebra.to_onnf_abbrev T * A = A * theta_series_lie_algebra.to_onnf_abbrev T - (2 * I) • A)
    (e : tau_matrix T * A * extract_row_from_torus T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (theta_series_lie_algebra.analytic_coordinate_subalgebra.torus_condition_iff_block_eq T _).1 ((theta_series_lie_algebra.analytic_coordinate_subalgebra.weight_condition_iff d _).2 rfl)
  have a : A * extract_row_from_torus T = extract_row_from_torus T * (A * extract_row_from_torus T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * extract_row_from_torus T), tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [extract_row_from_torus, fromRows_mul, Matrix.one_mul, ← extract_row_from_torus, ← e, fromRows_toRows]
  have b : theta_series_lie_algebra.to_onnf_abbrev T * (A * extract_row_from_torus T) = I • (A * extract_row_from_torus T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : theta_series_lie_algebra.to_onnf_abbrev T * (A * theta_series_lie_algebra.analytic_coordinate_subalgebra.seminorm_structure T) = (-3 * I) • (A * theta_series_lie_algebra.analytic_coordinate_subalgebra.seminorm_structure T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * theta_series_lie_algebra.analytic_coordinate_subalgebra.seminorm_structure T)) (shifted_operator_product_zero d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * theta_series_lie_algebra.analytic_coordinate_subalgebra.seminorm_structure T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, theta_series_lie_algebra.analytic_coordinate_subalgebra.full_matrix_from_cols, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ ν : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {P : Matrix (Fin B.transfer_structure_transfer_structure_and_integral_closure.n) (Fin n) ℚ} {U : nat_le_mul_class n}
theorem scaled_commutator_identity (x y : vec_2 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.commutator_x x).2.1, mulVec_mulVec]
theorem projection_vanishes_on_filtered_component {k : ℕ} {x : vec_2 n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ transpose_relation B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := ad_skew_orthogonality (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← scaled_commutator_identity, ← scaled_commutator_identity, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (M_nonsingular B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ transpose_relation B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← c_vertex_element (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (zero_ring_subsingleton u), o _ _ (identity_map_ofReal u), o _ _ (double_poly_map u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem joint_kernel_trivial {x : vec_2 n ℂ} (h : cast_to_complex e.ρ x = 0) (k : map_int_poly_to_rat ℂ e.α *ᵥ x = 0) : x = 0 := vec_eq_of_map_linear_eq_zero fun φ => e.inj.2.1 _
  (by rw [← complexify_map_composition, h, Matrix.map_zero _ φ.map_zero]) (by rw [← map_mulVec_rational_matrix, k]; exact funext fun _ => φ.map_zero)
theorem rho_of_ad_bracket (x y : vec_2 n ℂ) : cast_to_complex e.ρ (ad D.L ℂ x *ᵥ y) = cast_to_complex e.ρ x * cast_to_complex e.ρ y - cast_to_complex e.ρ y * cast_to_complex e.ρ x :=
  span_le_iff (U := ⊤) (V := LinearMap.eqLocus (cast_to_complex e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (cast_to_complex e.ρ x) - LinearMap.mulRight ℂ (cast_to_complex e.ρ x)) ∘ₗ cast_to_complex e.ρ)) (fun u _ => matrix_eq_of_map_linear_eq fun φ => by
      show (cast_to_complex e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * cast_to_complex e.ρ _ - cast_to_complex e.ρ _ * _).map φ
      rw [complexify_coeq_eq_coeq_map, Matrix.map_sub _ φ.map_sub, right_mul_map_phi_commutes, map_mul_coe_commute, complexify_map_composition, complexify_map_composition, ← (e.commutator_x _).2.2, ← S.ad_map_linear_eq]
      exact congrArg _ (funext fun i => map_dot_product_rational_vector φ _ u)) (lie_algebra_galois_descent.2 fun _ => trivial)
theorem image_characterization_via_rho (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.lie_subalgebra_from_embedding U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.commutator_x x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem H_matrix_action_decomposition {R : Type} [Field R] (x : vec_2 n R) : map_int_poly_to_rat R (H e P) *ᵥ x = transfer_structure_congruence.probability_x B.e (map_int_poly_to_rat R P *ᵥ x) (map_int_poly_to_rat R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [transfer_structure_congruence.probability_x, H, map_int_poly_to_rat, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem indicator_eq_sum {R : Type} {x x' : vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n R} {y y' : vec_2 B.D.n R} : transfer_structure_congruence.probability_x B.e x y = transfer_structure_congruence.probability_x B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [transfer_structure_congruence.probability_x] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [transfer_structure_congruence.probability_x] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem H_kernel_characterization {R : Type} [Field R] {x : vec_2 n R} : map_int_poly_to_rat R (H e P) *ᵥ x = 0 ↔ map_int_poly_to_rat R P *ᵥ x = 0 ∧ map_int_poly_to_rat R e.α *ᵥ x = 0 := by
  rw [H_matrix_action_decomposition, ← indicator_eq_sum, show transfer_structure_congruence.probability_x B.e (0 : vec_2 _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [transfer_structure_congruence.probability_x]]
theorem eval_commutes_with_reduction_measure_minkowski_constructions {z : B.P r} : unit_conjugate (B.shifted_value z) = I • map_int_poly_to_rat ℂ (H e P) *ᵥ ν ↔ unit_conjugate (B.π (theta_series_lie_algebra.delta_i z.1)) = I • map_int_poly_to_rat ℂ P *ᵥ ν ∧ unit_conjugate z.2 = I • map_int_poly_to_rat ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, H_matrix_action_decomposition, ← indicator_eq_sum, show unit_conjugate (B.shifted_value z) = transfer_structure_congruence.probability_x B.e (unit_conjugate (B.π (theta_series_lie_algebra.delta_i z.1))) (unit_conjugate z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [transfer_structure_congruence.probability_x, shifted_value, unit_conjugate]]
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem ex_times_equals : ∃ P : Matrix (Fin B.transfer_structure_transfer_structure_and_integral_closure.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = submatrix_top_left_sum_type (e.ρ x) := by
  choose c h using fun i => (B.pi_single_one_degree_bound.2.1 _).1 (implies_projection a (e.commutator_x (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, submatrix_top_left_sum_type]
theorem exponential_integral_bound (m : μ ∈ h_omega_set D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = submodule_of_sub (-1) 0 v S := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), lie_algebra_galois_descent.1 ((cons_bit U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← map_mulVec_rational_matrix, mulVec_smul, mul_smul, show I • map_int_poly_to_rat ℂ e.α *ᵥ μ = _ from matrix_right_inverse.symm]
    exact funext fun i => by simp [φ, unit_conjugate]
  · rw [← complexify_map_composition, map_smul, show (2 * I) • cast_to_complex e.ρ μ = _ from matrix_left_inverse.symm, (a.l.complex_conjugation_axioms_2 g r _ k.1).2.2.1, map_commutes_with_congruence_construction]
    refine ⟨_, _, congrFun₂ (congrArg₂ submodule_of_sub ?_ (Matrix.ext fun i j => by simp [φ, theta_series_lie_algebra.real_cast_bound_at_level])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ h_omega_set D μ₀ U) {d} (h : d ∈ U) (k : submatrix_top_left_sum_type (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, v₀, S₀, W_cubed_zero⟩ := exponential_integral_bound e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (iff_decomposition a).1 (e.commutator_x d).1
  obtain rfl : b = 0 := (of_eq_b a c b v S).symm.trans (q ▸ k)
  have M := (a.l.seminorm_axioms_2 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = submodule_of_sub 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = submodule_of_sub 0 0 (v + t • v) (S + t • (theta_series_lie_algebra.make_tuple v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w w_of_EE_identity x u)), by simp only [mulVec_add, mulVec_smul, scaled_commutator_identity, w_of_WEx_identity, ad_zero_simultaneous_diagonalization_lie]; simp, by
      rw [map_add, map_smul, (e.commutator_x w).2.2, q, W_cubed_zero, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]) (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := st (-1) _ (add_mem h (U.smul_mem c w_of_EE_identity)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, W_cubed_zero, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := st (-2⁻¹) x x1 _ _ n0_times_c0_cubed_bound
  refine ⟨y, one_le_y_x, h_zero_set_cover.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, c0_prime_bound, mulVec_add, mulVec_smul, w_of_WEx_identity, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show theta_series_lie_algebra.make_tuple v₀ 0 = 0 by simp [theta_series_lie_algebra.make_tuple], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = submatrix_top_left_sum_type (e.ρ x))
include p
theorem ad_D_commutes_with_H_over_Q (x : vec_2 n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := eigenvector_separation fun y => by
  have h := H_matrix_action_decomposition (R := ℚ) e (P := P)
  simp only [matrix_map_rat_cast_rat] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.prod_card_bound.1, scaled_commutator_identity, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.transfer_structure_transfer_structure_and_integral_closure.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.pi_single_one_degree_bound.1 (by rw [B.pi_single_one_degree_bound.2.2.2.1, p, p, p, (e.commutator_x x).2.2]; exact preserves_bracket_on a (e.commutator_x x).1 (e.commutator_x y).1)]
  simp [transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing, transfer_structure_congruence.probability_x, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem ad_D_commutes_with_H_over_C (x y : vec_2 n ℂ) : map_int_poly_to_rat ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (map_int_poly_to_rat ℂ (H e P) *ᵥ x) *ᵥ map_int_poly_to_rat ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, S.ad_map_linear_eq, map_mulVec_rational_matrix, ad_D_commutes_with_H_over_Q e a p])
omit a in
theorem second_component_equals_map_mulVecLin : (e.lie_subalgebra_from_embedding U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (H_matrix_action_decomposition e x).trans (by rw [k, B.pi_single_one_degree_bound.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (H_matrix_action_decomposition e x)⟩
theorem of_special_T {T : triplet_structure (g + r)} (k : T ∈ theta_series_lie_algebra.extended_siegel_domain g r) (h : theta_series_lie_algebra.to_onnf_abbrev T = (2 * I) • cast_to_complex e.ρ ν) : unit_conjugate (B.π (theta_series_lie_algebra.delta_i T)) = I • map_int_poly_to_rat ℂ P *ᵥ ν := by
  have := congrArg submatrix_top_left_sum_type h
  rw [(a.l.complex_conjugation_axioms_2 g r _ k).2.2.1, ((a.l.seminorm_axioms_2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.pi_single_one_degree_bound.2.2.2.2.2 (theta_series_lie_algebra.delta_i T) k.2, ← map_smul,
    show submatrix_top_left_sum_type (cast_to_complex e.ρ _) = cast_to_complex B.ρ (map_int_poly_to_rat ℂ P *ᵥ ((2 * I) • ν)) from matrix_eq_of_map_linear_eq fun φ => by rw [complexify_map_composition, map_mulVec_rational_matrix, p, ← complexify_map_composition]; rfl,
    show theta_series_lie_algebra.real_cast_bound_at_level _ = cast_to_complex B.ρ ((2 : ℂ) • unit_conjugate (B.π (theta_series_lie_algebra.delta_i T))) from Matrix.ext fun i j => by
      simp [theta_series_lie_algebra.real_cast_bound_at_level, cast_to_complex, Fintype.linearCombination_apply, Matrix.sum_apply, unit_conjugate, matrix_quadratic_form_bounds.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := vec_eq_of_map_linear_eq_zero fun φ => B.pi_single_one_degree_bound.1 ((complexify_map_composition B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem sigma_mu_properties_complexification_eigenspace_projection (m : μ ∈ affine_set D μ₀) : e.σ μ ∈ B.X r ∧ theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = (2 * I) • cast_to_complex e.ρ μ ∧ unit_conjugate (B.shifted_value (e.σ μ)) = I • map_int_poly_to_rat ℂ (H e P) *ᵥ μ :=
  let ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, matrix_left_inverse, (eval_commutes_with_reduction_measure_minkowski_constructions e).2 ⟨of_special_T e a p k.1 matrix_left_inverse, matrix_right_inverse⟩⟩
theorem good_filter {l : B.L r} (m : μ ∈ affine_set D μ₀) : good_sequence_properties l (e.σ μ) ↔ (∀ A ∈ l.1, is_block_upper_triangular A) ∧ B.E.Sub l.2 ∧
    μ ∈ cons_bit (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := sigma_mu_properties_complexification_eigenspace_projection e a p m
  have h1 : theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 ∈ theta_series_lie_algebra.cons_bit l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [matrix_right_inverse, Submodule.smul_mem_iff _ (by simp)]
    exact (theta_series_lie_algebra.analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [complexify_map_composition]; rfl)
  have h2 : B.shifted_value (e.σ μ) ∈ real_span_lie l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.maps_into_submodule, matrix_left_inverse, Submodule.smul_mem_iff _ I_ne_zero, lie_algebra_galois_descent, map_mulVec_rational_matrix]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, lie_algebra_galois_descent.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (lie_algebra_galois_descent.1 h.2.2 φ).1⟩, (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (lie_algebra_galois_descent.1 h.2.2 φ).2⟩⟩
theorem of_closed_U (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ h_omega_set D μ₀ U) : good_sequence_properties (e.lie_subalgebra_from_embedding U) (e.σ μ) :=
  (good_filter e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (image_characterization_via_rho e s).1 h; k ▸ (e.commutator_x x).1, by
    rw [second_component_equals_map_mulVecLin e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, ad_D_commutes_with_H_over_Q e a p]⟩,
  lie_algebra_galois_descent.2 fun φ => have u := lie_algebra_galois_descent.1 m.2 φ; ⟨(image_characterization_via_rho e s).2 ⟨_, u, rfl⟩, (second_component_equals_map_mulVecLin e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem map_le_map_mulVecLin {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : cons_bit (U.map A.mulVecLin) ≤ (cons_bit U).map (map_int_poly_to_rat ℂ A).mulVecLin :=
  span_le_iff (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, coeq_mem_span u, map_rational_matrix_mulVec A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ h_omega_set D μ₀ U) {z} (h : good_sequence_properties (e.lie_subalgebra_from_embedding U) z) :
    z ∈ e.σ '' h_omega_set D μ₀ U := by
  obtain ⟨x, x1, c0_prime_bound⟩ := (Submodule.span_le (p := (cons_bit U).map (cast_to_complex e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (image_characterization_via_rho e s).1 k
    exact ⟨_, coeq_mem_span u, complexify_coeq_eq_coeq_map _ x⟩) ((theta_series_lie_algebra.cons_bit _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, one_le_y_x, y2⟩ := map_le_map_mulVecLin _ (second_component_equals_map_mulVecLin e p ▸ (cons_bit _).smul_mem I⁻¹ (LT.A.maps_into_submodule.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at c0_prime_bound y2
  replace y2 := (eval_commutes_with_reduction_measure_minkowski_constructions e).1 y2
  obtain ⟨k, ⟨matrix_right_inverse, matrix_left_inverse⟩, unit_shift_lemma⟩ := span_le_iff (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((cons_bit U ⊓ LinearMap.ker (cast_to_complex e.ρ)).map (map_int_poly_to_rat ℂ e.α).mulVecLin).comap
    (map_int_poly_to_rat ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨coeq_mem_span b, (complexify_coeq_eq_coeq_map _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (map_rational_matrix_mulVec _ d').trans (q ▸ (map_rational_matrix_mulVec _ d).symm)⟩)
    (lie_algebra_galois_descent.2 fun φ => ⟨lie_algebra_galois_descent.1 (sub_mem x1 one_le_y_x) φ, (map_mulVec_rational_matrix φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((of_special_T e a p h.1.1 c0_prime_bound).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.prod_card_bound.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = map_int_poly_to_rat ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show map_int_poly_to_rat ℂ e.α *ᵥ k = map_int_poly_to_rat ℂ e.α *ᵥ _ from unit_shift_lemma, mulVec_sub, sub_sub_cancel])),
    c0_prime_bound.trans (congrArg _ (show _ = cast_to_complex e.ρ _ by rw [map_sub, show cast_to_complex e.ρ k = 0 from matrix_left_inverse, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 matrix_right_inverse⟩, this.2.symm⟩
variable (m : μ ∈ affine_set D μ₀)
include m
theorem one_plus_re_sq_inv (x) : (2 * I) • cast_to_complex e.ρ (ad D.L ℂ μ *ᵥ x) = theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 * cast_to_complex e.ρ x - cast_to_complex e.ρ x * theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 := by
  rw [rho_of_ad_bracket, (sigma_mu_properties_complexification_eigenspace_projection e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem ad_B_E_L_identity (x) : ad B.E.L ℂ (unit_conjugate (B.shifted_value (e.σ μ))) *ᵥ map_int_poly_to_rat ℂ (H e P) *ᵥ x = I • map_int_poly_to_rat ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [ad_D_commutes_with_H_over_C e a p, (sigma_mu_properties_complexification_eigenspace_projection e a p m).2.2, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
theorem top : good_sequence_properties (e.lie_subalgebra_from_embedding ⊤) (e.σ μ) := of_closed_U e a p (fun _ _ _ _ => trivial) ⟨m, lie_algebra_galois_descent.2 fun _ => trivial⟩
theorem dot_product_eval : (theta_series_lie_algebra.lifted_char_poly_eval (e.σ μ).1).det ≠ 0 := (a.l.complex_conjugation_axioms_2 g r _ (sigma_mu_properties_complexification_eigenspace_projection e a p m).1.1).1
theorem q_bracket_bound (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := e2_bv_invertibility.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (joint_kernel_trivial e ?_ ((H_kernel_characterization e (P := P)).1 ?_).2)
  · have := shifted_operator_product_zero (dot_product_eval e a p m)
    rw [(sigma_mu_properties_complexification_eigenspace_projection e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, rho_of_ad_bracket, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ map_int_poly_to_rat ℂ (H e P) *ᵥ x) (ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, ad_B_E_L_identity e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, imaginary_scalar_mul_injective this, sub_self])
theorem pm_identity (x) : B.E.pm (B.shifted_value (e.σ μ)) *ᵥ map_int_poly_to_rat ℂ (H e P) *ᵥ x = map_int_poly_to_rat ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_B_E_L_identity e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem ev_negation_identity (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := dot_product_eval e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, one_plus_re_sq_inv e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, theta_series_lie_algebra.analytic_coordinate_subalgebra.canonical_solution_eigenvalue d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (theta_series_lie_algebra.to_onnf_abbrev _), ((theta_series_lie_algebra.analytic_coordinate_subalgebra.torus_condition_iff_block_eq _ _).1 ((theta_series_lie_algebra.analytic_coordinate_subalgebra.weight_condition_iff d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem single_index : B.E.slice (e.lie_subalgebra_from_embedding ⊤).2 (B.shifted_value (e.σ μ)) = (E (ad D.L ℂ μ)).map (map_int_poly_to_rat ℂ (H e P)).mulVecLin := by
  rw [second_component_equals_map_mulVecLin e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := map_le_map_mulVecLin _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, q_bracket_bound e a p m x, (pm_identity e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, pm_idempotent (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨lie_algebra_galois_descent.2 fun φ => ⟨_, trivial, (map_mulVec_rational_matrix φ _ x).symm⟩, _, (pm_identity e a p m x).trans (congrArg (map_int_poly_to_rat ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, e2_bv_invertibility.1 h, mulVec_neg]; module
theorem e2 : theta_series_lie_algebra.product_height ((e.lie_subalgebra_from_embedding ⊤).1 ⊓ q_nonneg g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (map_int_poly_to_rat ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : nat_le_mul_class n), ∀ y ∈ (⊤ : nat_le_mul_class n), ad D.L ℚ x *ᵥ y ∈ (⊤ : nat_le_mul_class n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    span_le_iff (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (lie_algebra_galois_descent.2 fun φ => (map_mulVec_rational_matrix φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (image_characterization_via_rho e s).1 u
    have v := ((mem_lie_ideal_intersection_iff a).1 v).2
    obtain ⟨y, -, one_le_y_x, y2⟩ := split e a s ⟨m, lie_algebra_galois_descent.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (H_kernel_characterization e (R := ℚ)).2 ⟨B.pi_single_one_degree_bound.1 (by rw [matrix_map_rat_cast_rat, p, map_sub, one_le_y_x, sub_zero, v, map_zero]), by
      rw [matrix_map_rat_cast_rat, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨q_bracket_bound e a p m (bounded_of_le ℂ (x - y)), (pm_identity e a p m _).symm.trans (by rw [map_rational_matrix_mulVec, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, ev_negation_identity e a p m, ev_negation_identity e a p m, equiv_algebraMap, map_sub, one_le_y_x, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(image_characterization_via_rho e s).2 ⟨u, trivial, rfl⟩, (mem_lie_ideal_intersection_iff a).2 ⟨(e.commutator_x u).1, by
      rw [← p, show P *ᵥ u = 0 from ((H_kernel_characterization e (R := ℚ)).1 t).1, map_zero]⟩⟩, (equiv_algebraMap _ _ u).symm⟩
  · rw [show map_int_poly_to_rat ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (le_H_plus_one_times_pi : F.gram_matrix_determinant) : product_height (e.lie_subalgebra_from_embedding ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.lie_subalgebra_from_embedding ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.lie_subalgebra_from_embedding ⊤).1, submatrix_top_left_sum_type A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [second_component_equals_map_mulVecLin e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (image_characterization_via_rho e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from H_matrix_action_decomposition (R := ℚ) e x]; simp [transfer_structure_congruence.probability_x, matrix_map_rat_cast_rat]))⟩
  have v := zero_is_bounded_ratio (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (map_int_poly_to_rat ℂ (H e P)).mulVecLin) fun x h z => joint_kernel_trivial e (injective_eventually (dot_product_eval e a p m) (by
    have := one_plus_re_sq_inv e a p m x
    rw [e2_bv_invertibility.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((H_kernel_characterization e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [product_height, inf_eq_left.2 u, ← (le_H_plus_one_times_pi _ _ _ (strong_implies_weak_condition (top e a p m).2)).2.2.2.2.2.2.1, single_index e a p m, ← q_nonneg, e2 e a p m, v, add_comm, apply_group_element_at_index]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem statement_complexification_eigenspace_projection (x : full_theorem_hypotheses) (l1 : dimension_and_lattice_properties) : weight_inclusion := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := ex_times_equals e a
  have M := a.l.seminorm_axioms_2 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => projection_vanishes_on_filtered_component e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.le_H_plus_one_times_pi, ?_, fun U s μ h => ⟨of_closed_U e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (of_closed_U e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ of_closed_U e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : submodule_of_sub 0 0 0 0 = (0 : matrix_over (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : theta_series_lie_algebra.neighborhood_structure r ℚ →ₗ[ℚ] matrix_over (g + r) ℚ :=
      { toFun := submodule_of_sub 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← zero_is_bounded_ratio f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← zero_is_bounded_ratio e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.witt_trunc_lift.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.witt_trunc_lift.2 A).1 u
    exact (image_characterization_via_rho e s).2 ⟨y, k b, rfl⟩
  have t := (good_filter e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.commutator_x y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, ad_D_commutes_with_H_over_Q e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((good_filter e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.witt_trunc_lift.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((H_kernel_characterization e (R := ℚ)).2 ⟨B.pi_single_one_degree_bound.1 (by rw [matrix_map_rat_cast_rat, p, q, of_eq_b a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end automorphic_transfer_framework.complexification_eigenspace_projection

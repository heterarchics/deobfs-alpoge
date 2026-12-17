import Proofs.rational_linear_map_matrix
import Proofs.intertwining_subalgebra
import Proofs.denominator_integrality_equiv
import Proofs.bounded_predicate_tower
import Proofs.bounded_complex_property

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.W.state_sequence_bound
open Matrix Finset almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L tower_exp_and_integral_bounds almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 Filter
open fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber (Sc bounded_representation_data prop_implies_succ trace_quadratic_form_ratio property_iff)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties Pair)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (quaternion_structure)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4 * k] R) x
def matrix_Z_def (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem approx_star (h : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] (nat_poly_bound_growth_bound_predicates^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := denominator_monotone h (subring_monotonicity (by omega) R)
theorem matrix_Z_def.up (h : matrix_Z_def R i M) (e : i ≤ k := by omega) : matrix_Z_def R k M := fun u v => (h u v).up e
theorem Z.height_sum_le_bounded_arithmetic_instances_3 {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  approx_star (bounded_finsum (n.trans (R_le_iterated_F _ R)) fun j _ => h j)
theorem matrix_Z_def.height_sum_le_bounded_arithmetic_instances_3 {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, matrix_Z_def R k (f j)) : matrix_Z_def R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.height_sum_le_bounded_arithmetic_instances_3 n fun j => h j u v
theorem of_rational_matrix {m : ℕ} {M : sq_matrix m ℚ} (h : (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds M).p R) : matrix_Z_def R k (over_morphism_component_properties M) := fun u v => Z.up (i := 0) (_root_.fast_growing_bounds_algebraic.K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℝ) (prop_implies_succ (h u v)))
variable (g : growth_param_conditions R)
include g
theorem iterate_R_ge_two (k : ℕ) : 2 ≤ nat_poly_bound_growth_bound_predicates^[k] R := le_trans (le_trans (by norm_num) g) (R_le_iterated_F k R)
theorem reindexed_product_function {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := iterate_R_ge_two g (4 * k); alpha_k_is_integer (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := approx_star (bounded_add_tower_exp_and_integral_bounds h h' (iterate_R_ge_two g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := approx_star (set_closed_under_mul_representation_galois_scaled_hom h h' (iterate_R_ge_two g _))
theorem matrix_Z_def.add (h : matrix_Z_def R k M) (h' : matrix_Z_def R k M') : matrix_Z_def R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem matrix_Z_def.smul (h : Z R k x) (h' : matrix_Z_def R k M) : matrix_Z_def R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem matrix_Z_def.one_2 [DecidableEq a] : matrix_Z_def R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using reindexed_product_function (K := K) g (z := 1) (by simp), by simpa using reindexed_product_function (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem dot_product {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.height_sum_le_bounded_arithmetic_instances_3 ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem matrix_Z_def.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : matrix_Z_def R k A) (h' : matrix_Z_def R k C) : matrix_Z_def R (k + 2) (A * C) :=
  fun u v => dot_product g l (h u) (h' · v)
theorem matrix_Z_def.det {A : sq_matrix n K} (h : matrix_Z_def R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine approx_star (bounded_finsum ?_ fun σ _ => Z.mul g (reindexed_product_function g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (approx_star (bounded_finprod (((card_fin n).trans_le l).trans (R_le_iterated_F _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (factorial_le_tower_exp R)).trans (subring_monotonicity (k := 1) (by omega) R)
theorem matrix_Z_def.action_preserves_membership {A : sq_matrix n K} (h : matrix_Z_def R k A) : matrix_Z_def R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine matrix_Z_def.smul g (property_preserved_under_inverse (h.det g l)) fun x y => adjugate_apply A x y ▸ matrix_Z_def.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using reindexed_product_function (K := K) g (z := 1) (by simp), by simpa using reindexed_product_function (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : structure_alt_jac n} (s : choice_admissibility L R)
include s
theorem L_c (u v w) : Z R k (L.c u v w : K) := alpha_k_is_integer ((s.2 u v w).trans (Nat.cast_le.2 (R_le_iterated_F _ R))) (one_le_two.trans (iterate_R_ge_two g _))
theorem ad_2 {v : vec_2 n K} (h : ∀ j, Z R k (v j)) : matrix_Z_def R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using dot_product g s.1 h fun j => L_c g s j x y
theorem representability_of_triple : matrix_Z_def R 3 (transpose_relation L K) := fun u v => by
  simpa [transpose_relation, trace, mul_apply] using Z.height_sum_le_bounded_arithmetic_instances_3 (s := univ) ((card_fin n).trans_le s.1) fun x => dot_product (K := K) (k := 0) g s.1 (L_c g s u x) (L_c g s v · x)
end

theorem posdef_entry_bound {n : ℕ} {M : sq_matrix n ℝ} (h : M.PosDef) (x : vec_2 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem quadratic_form_ratio_bounded {m R : ℕ} (g : growth_param_conditions R) (l : m ≤ R) {Q b : sq_matrix m ℝ} (h : Q.PosDef) (p : matrix_Z_def R 20 Q) (r : matrix_Z_def R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have ad_orthogonality : ∀ x : ℝ, Z R 24 x → |x| ≤ (nat_poly_bound_growth_bound_predicates^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.fast_growing_bounds_algebraic.K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (_root_.fast_growing_bounds_algebraic.K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom e)).1
  have t := iterate_R_ge_two g 96
  have l' := l.trans (R_le_iterated_F 96 R)
  refine ⟨(nat_poly_bound_growth_bound_predicates^[96] R + 1) ^ 4, (two_pow_q_leq_C (x := nat_poly_bound_growth_bound_predicates^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (iterated_map_bound_bounded_k g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (posdef_entry_bound h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ad_orthogonality _ (p.action_preserves_membership g l i i))) q0)
  replace r := fun i j => ad_orthogonality _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (nat_poly_bound_growth_bound_predicates^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have spec_condition_a : (0 : ℝ) ≤ (nat_poly_bound_growth_bound_predicates^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear ad_orthogonality t p
  generalize ((nat_poly_bound_growth_bound_predicates^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) spec_condition_a
theorem eval_divX_decomposition {b : ℕ} (A : sq_matrix b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem inner_product_of_Z_up {n m : ℕ} {ρ B : Fin n → sq_matrix m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ} {y : vec_2 D.n ℝ}
theorem rational_num_bound (M : ℕ) : flat_instance_indexed_norm_entropy_fiber.shift_le_x (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds M) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → sq_matrix m ℚ} (h : ∑ k, ρ k * B k = 1) : flat_instance_indexed_norm_entropy_fiber.root_system_parameters (bounded_representation_data ρ ψ a y z t e) 3 flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun N : ℕ => ∃ B : Fin D.n → sq_matrix m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((transpose_relation D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .search_step_with_A (j := 1) (((((eventually_all.2 fun k => eval_divX_decomposition (ρ k)).and (eventually_all.2 fun k => eval_divX_decomposition (B k))).and
    ((eventually_all.2 fun k => eval_divX_decomposition (e k)).and (eval_divX_decomposition ψ))).and ((eval_divX_decomposition ψ⁻¹).and ((eval_divX_decomposition a).and (eval_divX_decomposition (transpose_relation D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (property_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : sq_matrix n ℚ}, matrix_Z_def R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (trace_quadratic_form_ratio (denominator_monotone (h u v) (iterated_map_bound_bounded_k g))).2
    have q : ∀ {M : sq_matrix m ℚ}, (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds M).p R → matrix_Z_def R 0 M := fun h u v => prop_implies_succ (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, matrix_Z_def R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, inner_product_of_Z_up h, ⟨⟨fun k => o (r k).up, fun k => o (matrix_Z_def.mul g l (r' k).up ((matrix_Z_def.height_sum_le_bounded_arithmetic_instances_3 ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).action_preserves_membership g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).action_preserves_membership g l).up,
      o (q s.2.2.2.2.1).up, o ((representability_of_triple g d).action_preserves_membership g d.1).up⟩
theorem trace_quadratic_bound (ρ : Fin D.n → sq_matrix m ℚ) (ψ a z t e) (h : y ∈ D.X) : flat_instance_indexed_norm_entropy_fiber.root_system_parameters (bounded_representation_data ρ ψ a y z t e) 3 flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (over_morphism_component_properties (ρ k) * over_morphism_component_properties (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.real_quadratic_operator y *ᵥ u) :=
  .search_step_with_A (j := 1) (bilinear_deriv_lift (matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series (bounded_lattice_approximation.posDef_bounded_lattice_approximation h)) _) fun R g s => by
    have d := (property_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := ad_2 (k := 0) g d s.1.2.1
    refine quadratic_form_ratio_bounded g d.1 (bounded_lattice_approximation.posDef_bounded_lattice_approximation h) ?_ fun k j => Z.up (Z.height_sum_le_bounded_arithmetic_instances_3 ((card_fin _).trans_le l) fun i =>
      matrix_Z_def.mul (k := 0) g l (of_rational_matrix (s.2.2.1 k)) (of_rational_matrix (s.2.2.1 j)) i i)
    have := matrix_Z_def.smul g (reindexed_product_function g (z := -1) (by simp)) (matrix_Z_def.mul g d.1 ((representability_of_triple g d).up (k := 6)) ((matrix_Z_def.one_2 g).add g
      (matrix_Z_def.smul g (reindexed_product_function g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem identity_quadratic_bound (ρ : Fin D.n → sq_matrix m ℚ) (ψ a y z t e) : flat_instance_indexed_norm_entropy_fiber.root_system_parameters (bounded_representation_data ρ ψ a y z t e) 3 flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun C : ℕ => ∀ u,
    |u ⬝ᵥ (over_morphism_component_properties a * over_morphism_component_properties a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : sq_matrix m ℝ) *ᵥ u) :=
  .search_step_with_A (j := 1) (bilinear_deriv_lift (matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series .one) _) fun _ g s =>
    quadratic_form_ratio_bounded g s.2.1 .one (matrix_Z_def.one_2 g) (matrix_Z_def.mul (k := 18) g s.2.1 (of_rational_matrix s.2.2.2.2.1) (of_rational_matrix s.2.2.2.2.1))
theorem map_to_real_x (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, integrality_conditions_main (t i) y = y) : flat_instance_indexed_norm_entropy_fiber.root_system_parameters (bounded_representation_data ρ ψ a y z t e) 3 flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) :=
  .search_step_with_A (j := 1) (trace_ratio_is_rational p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → v = 0
    · have := one_le_two.trans ((iterate_R_ge_two g 0).trans (iterated_map_bound_bounded_k g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, linear_map_from_basis]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, index_three, c0⟩ := o
    refine (trace_ratio_is_rational p hy f).imp fun q h => ⟨trace_quadratic_form_ratio ?_, h⟩
    have d := (property_iff.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : over_morphism_component_properties (t i) * ad D.L ℝ y = ad D.L ℝ y * over_morphism_component_properties (t i) :=
      (hom_equivariance_of_ad (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : over_morphism_component_properties (t i) * over_morphism_component_properties (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have modular_filter_def := matrix_Z_def.mul g d.1 (ad_2 (k := 0) g d s.1.2.1) ((matrix_Z_def.one_2 g).add g (of_rational_matrix (s.1.2.2 i)))
    have fx : over_morphism_component_properties (t i) * (ad D.L ℝ y * (1 + over_morphism_component_properties (t i))) = ad D.L ℝ y * (1 + over_morphism_component_properties (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + over_morphism_component_properties (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + over_morphism_component_properties (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) index_three.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + over_morphism_component_properties (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have evaluate_over_D : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + over_morphism_component_properties (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact modular_filter_def j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + over_morphism_component_properties (t i))) *ᵥ Pi.single k 1 = v at n mv evaluate_over_D e1
    have kappa_injective : v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v ≠ 0 := (bilinear_form_equality ((predicates_coincide_on_domain hy).1 mv) v).symm.trans_ne ((bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).dotProduct_mulVec_pos n).ne'
    have int_to_real_matrix_map : matrix_Z_def R 6 (linear_map_from_basis ρ v) := matrix_Z_def.height_sum_le_bounded_arithmetic_instances_3 ((card_fin _).trans_le d.1) fun j => matrix_Z_def.smul g (evaluate_over_D j) (of_rational_matrix (s.2.2.1 j))
    have integer_matrix_one : Z R 11 (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties (e i)).trace := sq (linear_map_from_basis ρ v) ▸ Z.height_sum_le_bounded_arithmetic_instances_3 ((card_fin _).trans_le l) fun j =>
      matrix_Z_def.mul g l (int_to_real_matrix_map.mul g l int_to_real_matrix_map) (of_rational_matrix (s.2.2.2.2.2.2 i)) j j
    have total_scale : Z R 11 (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := Z.up (dot_product (k := 6) g d.1 (fun j => (evaluate_over_D j).up) fun j =>
      dot_product g d.1 (fun u => (representability_of_triple g d j u).up) evaluate_over_D)
    obtain ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ := denominator_monotone (integer_matrix_one.mul g (property_preserved_under_inverse total_scale)) (iterated_map_bound_bounded_k g)
    rw [e1, mul_inv_cancel_right₀ kappa_injective] at two_pow_le_ack_three
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans two_pow_le_ack_three).trans
      (map_zero _).symm)⟩
open flat_instance_indexed_norm_entropy_fiber (shift_le_x integral_matrix) in
theorem fin {n N cast_vec_int_to_rat action_preserves_C C₁ C₂ i j j' k : ℕ} {matrix_entry_bound_conjTranspose : Fin 2 → ℕ} (bN : shift_le_x (bounded_representation_data ρ ψ a y z t e) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds N) 3) (bound_iterated : shift_le_x (bounded_representation_data ρ ψ a y z t e) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C₁) 3)
    (k_leq_R_bound : shift_le_x (bounded_representation_data ρ ψ a y z t e) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C₂) 3) (fin2_to_int_embedding : shift_le_x ((flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod .top) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds cast_vec_int_to_rat) i) (mul_e2_eq_self : shift_le_x (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (n * n)) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds action_preserves_C) j)
    (monomial_eval_polynomial_representation_degree : ∀ u, shift_le_x ((flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (t u))) (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (matrix_entry_bound_conjTranspose u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    shift_le_x ((bounded_representation_data ρ ψ a y z t e).tower_le_prod (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))
      (flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ((N.factorial + 1 + (cast_vec_int_to_rat + 1) * action_preserves_C) * 20 + (matrix_entry_bound_conjTranspose 0 + matrix_entry_bound_conjTranspose 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ integral_matrix h R → h ≤ i + j + j' + 3 → x ≤ integral_matrix (i + j + j' + 3) R := fun p q => p.trans (flat_instance_indexed_norm_entropy_fiber.tower_index_monotone q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (bound_iterated.le R s.1) (by omega)
  have h3 := u (k_leq_R_bound.le R s.1) (by omega)
  have h4 := u (fin2_to_int_embedding.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (mul_e2_eq_self.le _ (((Nat.mul_le_mul s.2 s.2).trans (flat_instance_indexed_norm_entropy_fiber.nat_poly_bound_growth_bound_predicates R).2.1).trans (flat_instance_indexed_norm_entropy_fiber.tower_one_lower_bound R).1)) (flat_instance_indexed_norm_entropy_fiber.shift_add_growth_bound_predicates j 1 R).ge) (by omega)
  have reduction_coordinate_height_dichotomy := fun v => u ((monomial_eval_polynomial_representation_degree v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have z_sub_x_ne_zero := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((flat_instance_indexed_norm_entropy_fiber.shift_add_growth_bound_predicates _ _ R).ge.trans (flat_instance_indexed_norm_entropy_fiber.tower_index_monotone l le_rfl))
  generalize integral_matrix (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero
  refine le_trans ?_ ((rational_num_bound M).le M le_rfl)
  have := Nat.factorial_le h1
  have := reduction_coordinate_height_dichotomy 0
  have := reduction_coordinate_height_dichotomy 1
  show _ ≤ _
  gcongr⟩

end fast_growing_bounds_algebraic.W.state_sequence_bound

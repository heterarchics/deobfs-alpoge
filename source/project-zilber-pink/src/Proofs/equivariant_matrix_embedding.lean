import Proofs.denominator_bound_matrix
import Proofs.kernel_seminorm_triangle
import Proofs.matrix_complex_differentiability
import Proofs.scalar_mul_congruence
import Proofs.polynomial_growth_bounds
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.V
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open W (over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure compatible_subring_structure lipschitz_bound_statement)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property uniformly_expressible_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {l : sq_matrix D.n ℚ} {x y z : vec_2 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : vec_2 D.n ℝ → ℂ}

theorem equivariant_function_characterization_filtered_ring_approximation : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y := by
  simp only [poly_degree_bound_structure, matrix_determinant_diophantine_approximation.cell_lifting_data, mem_ball_iff_mem_X, mul_one, one_mul, forall_const]; rfl
theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := (((field_property_instance D 3).1 γ).1 h).1
theorem gamma_in_level3_implies (h : γ ∈ D.tag_of 3) : D.matroid_isomorphism D (map_int_to_rat γ) := (field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property h)
theorem of_equals (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (map_int_to_rat γ) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem mul_integral_extension_automorphism_2 (γ δ : gl_int D.n) : map_int_to_rat (γ * δ) = map_int_to_rat γ * map_int_to_rat δ := gl_int_to_matrix_R_mul γ δ
theorem inverse_property (γ : gl_int D.n) : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 ∧ map_int_to_rat γ⁻¹ * map_int_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : vec_2 c ℝ) : integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec y _ _).symm
theorem equivariant_value_invariance (cn : image_density_property) (h : γ ∈ D.tag_of 3) (m : y ∈ D.X) (e : g (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y) :
    p_adic_norm_formula D k g (multiplicative_action_instance γ y) = p_adic_norm_formula D k f y := by
  rw [p_adic_norm_formula, p_adic_norm_formula, e, ← (vector_x cn (gamma_in_level3_implies_L_property h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem divisor_x_is_variable (le_H_plus_one_times_pi : F.gram_matrix_determinant) (D : data_bundle_almost_complex_lattice_automorphic) : D.irreducible_set_property D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_real_span_top : D.shifted_set ⊤ D.y₀ = D.X) ▸
  (le_H_plus_one_times_pi D ⊤ _ ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩).2.2.2.2.2.2.2.1
theorem submonoid_element_is_nonsingular (a : D.matroid_isomorphism D l) : uniformly_expressible_family D (over_morphism_component_properties l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (is_fixed_by_l a).e), (is_fixed_by_l a).h⟩, a.2.2.2⟩
theorem preserves_involution (e : l * l = 1) : over_morphism_component_properties l * over_morphism_component_properties l = 1 := (rat_det_mul l l).symm.trans ((congrArg over_morphism_component_properties e).trans cast_one_eq_one_descent_approximation_framework)
theorem gamma_invariance (h : γ ∈ D.tag_of 3) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D (multiplicative_action_instance γ y) (multiplicative_action_instance γ v) = evaluation_norm_bound D y v := by
  rw [← of_equals, ← of_equals]; exact (is_fixed_by_l (gamma_in_level3_implies h)).evaluation_norm_bound (m := D.mem) (m' := D.mem) y v
theorem dist_invariant_under_isometry (h : γ ∈ D.tag_of 3) (y x : vec_2 D.n ℝ) : coercion_difference D (multiplicative_action_instance γ y) (multiplicative_action_instance γ x) = coercion_difference D y x := by
  rw [coercion_difference, coercion_difference, ← gamma_invariance h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem theta_eq_smul (h : γ ∈ D.tag_of 3) (m : section_data D B y) : section_data D B (multiplicative_action_instance γ y) := by
  simpa only [one_pow, mul_one, of_equals] using
    scaled_by_alpha_centralizer_extension_2 (gamma_in_level3_implies h) ((congrArg (denominators_bounded_by 1) (inv_eq_right_inv (inverse_property γ).1)).mpr (scaled_aeval_is_integer γ⁻¹.1)) m
theorem galois_fixed_matrix_vector_product {l' : sq_matrix D.n ℚ} (h : γ ∈ D.tag_of 3) (e : map_int_to_rat γ * l = l' * map_int_to_rat γ) (m : y ∈ symplectic_structure D (over_morphism_component_properties l)) : multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties l') :=
  ⟨group_action_preserves_subset (gamma_in_level3_implies_L_property h) m.1, by
    change integrality_conditions_main _ _ = _
    rw [← of_equals, ← matrix_product_composition_filtered_ring_approximation, ← e, matrix_product_composition_filtered_ring_approximation, show integrality_conditions_main l y = y from m.2]⟩
theorem gamma_inverse_conjugation_identity {l' : sq_matrix D.n ℚ} (e : l' * map_int_to_rat γ = map_int_to_rat γ * l) : map_int_to_rat γ⁻¹ * l' = l * map_int_to_rat γ⁻¹ := by
  rw [← mul_one l', ← (inverse_property γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (inverse_property γ).2, one_mul]
theorem compatible_structure_canonical_family (D : data_bundle_almost_complex_lattice_automorphic) : filtration_pair D (D.tag_of 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem reflexive_distance_bound {r : ℝ} (m : y ∈ D.X) : compatible_subring_structure D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem mulSet_mono (h : compatible_subring_structure D (1 / B) x y) (spec_condition_a : 0 < T) (le : T ≤ B) : compatible_subring_structure D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem zero_set_in_family (h : compatible_subring_structure D (1 / B) x y) : 1 + √(coercion_difference D y x) ≤ 2 := by
  have : √(coercion_difference D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem scalar_multiple_preserves_condition_covering_diophantine_approximation (h : poly_degree_bound_structure D Γ l k f) (c : ℂ) : poly_degree_bound_structure D Γ l k (c • f) := ⟨rational_polynomial_class_closed_under_scalar_mult h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem product_of_bounded_functions_bounded_type_annihilators (L : Γ ≤ D.tag_of 3) (hu : poly_degree_bound_structure D (D.tag_of 3) 1 k₀ u) (h : poly_degree_bound_structure D Γ l k f) : poly_degree_bound_structure D Γ l (k₀ + k) (u * f) :=
  ⟨rational_polynomial_class_closed_under_multiplication (weight_one_implies_weight_l hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, automorphic_function_transformation_law_descent_approximation_framework_3 hu (L m) p.1]; ring⟩
theorem evaluation_scaling_by_inverse {C : ℝ} (C0 : 0 < C) (y : vec_2 D.n ℝ) : p_adic_norm_formula D k (((C⁻¹ : ℝ) : ℂ) • f) y = p_adic_norm_formula D k f y / C := by
  rw [seminorm_scalar_multiplication, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem unit_factor_two : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (exp_neg_nat_le_half_pow 1).trans (by norm_num)
theorem lub_scaled_evaluation_bounds {C : ℝ} {S : Set (vec_2 D.n ℝ)} (h : IsLUB (p_adic_norm_formula D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, p_adic_norm_formula D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < p_adic_norm_formula D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [evaluation_scaling_by_inverse C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : ackermann_growth_bounds_3) (m : z ∈ D.X) (M : sq_matrix D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + evaluation_norm_bound D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, evaluation_norm_bound D z ((M * (transpose_relation D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (nonneg_centralizer_extension m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (transpose_relation D.L ℝ)⁻¹) i) w).2
  have e : (M * (transpose_relation D.L ℝ)⁻¹) i ⬝ᵥ transpose_relation D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (transpose_relation D.L ℝ)⁻¹) *ᵥ transpose_relation D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (M_nonsingular (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => evaluation_norm_bound D z ((M * (transpose_relation D.L ℝ)⁻¹) i)) (fun i _ => nonneg_centralizer_extension m _) (Finset.mem_univ i)).trans hA
  have a := nonneg_centralizer_extension m ((M * (transpose_relation D.L ℝ)⁻¹) i)
  have b := nonneg_centralizer_extension m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (evaluation_norm_bound D z w), mul_nonneg (a.trans q) b]
theorem mv_poly_has_growth_bound (cn : image_density_property) (proj_second_component : domain_regular_axiom) (nm : ackermann_growth_bounds_3) (decomposition_implies_height_bound : h_evaluation_property) (finsupp_of_tuple : property_with_bound) (s : irreducibility_and_nonzero D) (L : filtration_pair D Γ Y) (i : D.matroid_isomorphism D l) (d : denominators_bounded_by B l)
    (h : poly_degree_bound_structure D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), section_data D Z y → p_adic_norm_formula D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := decomposition_implies_height_bound D.n, finsupp_of_tuple D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(transpose_relation D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : sq_matrix D.n ℚ × vec_2 D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * map_int_to_rat γ = map_int_to_rat γ * l → ∃ δ ∈ Γ, map_int_to_rat δ * l = l * map_int_to_rat δ ∧
      ∀ y, ‖multiplicative_action_instance δ y‖ ≤ A + evaluation_norm_bound D p.2 (multiplicative_action_instance γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * map_int_to_rat γ = map_int_to_rat γ * l
    · obtain ⟨m, γ₀, g_at_base, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem g_at_base) g, by
        rw [mul_integral_extension_automorphism_2, mul_assoc, ← e, ← mul_assoc, gamma_inverse_conjugation_identity e0, mul_assoc], fun y => by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : rho_structure fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, one_le_y_x, y2, h_zero_set_cover⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, two_pow_le_ack_three⟩ := hS l y₁ i (denominator_bound_monotone d (by omega)) one_le_y_x.2 (monotone_T_centralizer_extension_2 y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p two_pow_le_ack_three.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := galois_fixed_matrix_vector_product (L.1 g') e m
  have n1 := (h3 D le_rfl _ two_pow_le_ack_three.1 _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (L.1 g)) one_le_y_x.1)).2.2.2.1 (multiplicative_action_instance γ y)
  obtain ⟨-, -, -, shift_two, -, -, degree_triple, -⟩ := h3 D le_rfl _ one_le_y_x.1 _ m.1
  have square_cubic_bound : √(coercion_difference D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((proj_second_component D y m.1).2.2.1 y₁ one_le_y_x.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (h_zero_set_cover Z t).trans (by nlinarith)⟩
  have triple_product_cubic_bound : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [gamma_invariance (L.1 g)] at n1
  rw [← equivariant_value_invariance cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add triple_product_cubic_bound (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (zero_set_in_family two_pow_le_ack_three) _) ((shift_two y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl square_cubic_bound) _)
      degree_triple (nonneg_centralizer_extension m.1 y) (by positivity))) (nonneg_centralizer_extension one_le_y_x.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem extract_witness_from_existential_bounded_field_degree_framework (cn : image_density_property) (proj_second_component : domain_regular_axiom) (nm : ackermann_growth_bounds_3) (decomposition_implies_height_bound : h_evaluation_property) (finsupp_of_tuple : property_with_bound) (dec : step_5_property) (s : irreducibility_and_nonzero D) (L : filtration_pair D Γ Y) (i : D.matroid_isomorphism D l)
    (d : denominators_bounded_by B l) (h : poly_degree_bound_structure D Γ l k f) (kappa_injective : 0 < k₀) (hu : poly_degree_bound_structure D (D.tag_of 3) 1 k₀ u) (b : ∀ y ∈ D.X, p_adic_norm_formula D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := mv_poly_has_growth_bound cn proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(transpose_relation D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : rho_structure fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (compatible_structure_canonical_family D) (domain_trivial_automorphic D) (mul_one 1) rational_one_satisfies_predicate kappa_injective hu (fun y m => b y m.1) y
    (mem_ball_iff_mem_X.2 m.1)
  have q : ∀ κ : ℕ, section_data D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → p_adic_norm_formula D k₀ u y ≤ Real.exp (1 - κ) →
      p_adic_norm_formula D k₀ u y * p_adic_norm_formula D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (kernel_nonneg_descent_approximation_framework _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [seminorm_product_multiplicativity]
  by_cases e : ∃ κ : ℕ, section_data D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : p_adic_norm_formula D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (kernel_nonneg_descent_approximation_framework _ _ _ _)).trans (by positivity)

theorem one_point_case_split_teichmuller_lift_aggregation {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem eq_norm_x (y : vec_2 D.n ℝ) : ‖f y * (√(inner_product_of_Z_up D y ^ k) : ℝ)‖ = p_adic_norm_formula D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), p_adic_norm_formula]
def homogeneous_polynomial_vanishing_lie_adjugation_intertwining : Prop := uniform_property_wrapper fun c D X => ∀ (Z k : ℕ) (s : Finset (vec_2 D.n ℝ)), (∀ y ∈ s, section_data D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  poly_degree_bound_structure D (D.tag_of 3) 1 k u ∧ (∀ x ∈ D.X, p_adic_norm_formula D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * p_adic_norm_formula D k u y
theorem multivariate_eval (conditional_select : good_data) : homogeneous_polynomial_vanishing_lie_adjugation_intertwining := fun n => by
  obtain ⟨c, hc⟩ := conditional_select n
  obtain ⟨a, ha⟩ : rho_structure fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have matrix_left_inverse : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, poly_degree_bound_structure D (D.tag_of 3) 1 k u ∧ (∀ x ∈ D.X, p_adic_norm_formula D k u x ≤ c) ∧ 2 * (1 / 4) ≤ p_adic_norm_formula D k u y := fun y => by
    obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, equivariant_function_characterization_filtered_ring_approximation.2 u1, double_submodule_via_product, ?_⟩
    have p := triple_product_of_t_minus_one_is_zero y (reflexive_distance_bound (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D y) y ^ k / (√(inner_product_of_Z_up D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D y) y‖ = inner_product_of_Z_up D y from rfl, Real.div_sqrt] at q
    unfold p_adic_norm_formula
    linarith
  choose u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using this
  obtain ⟨b, hb⟩ := one_point_case_split_teichmuller_lift_aggregation (fun q p : S => u q p * (√(inner_product_of_Z_up D p ^ k) : ℝ)) fun p => (triple_product_of_t_minus_one_is_zero p).trans_eq (eq_norm_x _).symm
  have e : ∀ x, p_adic_norm_formula D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(inner_product_of_Z_up D x ^ k) : ℝ))‖ := fun x => by
    rw [← eq_norm_x, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, scalar_multiple_preserves_condition_covering_diophantine_approximation (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (poly_degree_bound_structure D (D.tag_of 3) 1 k) (fun _ _ => automorphic_sum_closed)
    zero_automorphic (s := Finset.univ) fun q _ => scalar_multiple_preserves_condition_covering_diophantine_approximation (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [evaluation_scaling_by_inverse C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, eq_norm_x, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (double_submodule_via_product q x m) (kernel_nonneg_descent_approximation_framework _ _ _ _) (Nat.cast_nonneg _)
  · rw [evaluation_scaling_by_inverse C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem theta_nonzero_on_X {c : ℝ} (h : 1 ≤ c * p_adic_norm_formula D k f y) : f y ≠ 0 := fun e => by
  rw [p_adic_norm_formula, e, norm_zero, zero_mul, mul_zero] at h; linarith
def chain_nonvanishing_existence_property : Prop := uniform_property_wrapper fun c D X => ∀ Γ Y k v, filtration_pair D Γ Y → nondegenerate_shift D Γ k v → ∃ y, section_data D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  compatible_subring_structure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → compatible_subring_structure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem chain_nonvanishing_holds (cn : image_density_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (proj_second_component : domain_regular_axiom) (nm : ackermann_growth_bounds_3) (decomposition_implies_height_bound : h_evaluation_property) (finsupp_of_tuple : property_with_bound) (dec : step_5_property) (minimizer_stability : lipschitz_bound_statement) (conditional_select : good_data) : chain_nonvanishing_existence_property := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := decomposition_implies_height_bound n, multivariate_eval conditional_select n, dec n, minimizer_stability n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (domain_trivial_automorphic D) rational_one_satisfies_predicate (mem_ball_iff_mem_X.2 zero_mem_V)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have kappa_injective : 0 < k₀ := by rw [e]; positivity
  have spec_condition_a : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := extract_witness_from_existential_bounded_field_degree_framework cn proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec s L (domain_trivial_automorphic D) rational_one_satisfies_predicate v1 kappa_injective u1 double_submodule_via_product
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (mem_ball_iff_mem_X.2 m)).image (p_adic_norm_formula D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (divisor_x_is_variable le_H_plus_one_times_pi D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, mem_ball_iff_mem_X.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => theta_nonzero_on_X (triple_product_of_t_minus_one_is_zero _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, integer_matrix_one, total_scale⟩ := lub_scaled_evaluation_bounds hC C0
  have g := scalar_multiple_preserves_condition_covering_diophantine_approximation (product_of_bounded_functions_bounded_type_annihilators L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have coefficient_true_branch := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (domain_trivial_automorphic D) (mul_one 1) rational_one_satisfies_predicate (by omega) g g1 z integer_matrix_one
    n).trans unit_factor_two).not_gt total_scale
  refine ⟨z, monotone_T_centralizer_extension_2 coefficient_true_branch ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (submonoid_element_is_nonsingular (domain_trivial_automorphic D)) (preserves_involution (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (mem_ball_iff_mem_X.2 (And.left a)) y (mem_ball_iff_mem_X.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : p_adic_norm_formula D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [p_adic_norm_formula, o]
  linarith [(w x z a integer_matrix_one.1).1, (w x' x b a.1).1]
theorem main_result_from_chain (top_level_sigma_equals_base : chain_nonvanishing_existence_property) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) : vanishing_on_threshold_implies_zero := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := top_level_sigma_equals_base n, trace_norm_lt_one_implies_x_small n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', q_bracket_bound, pm_identity, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨domain_trivial_automorphic D,
    denominator_bound_monotone rational_one_satisfies_predicate (Nat.one_le_pow _ _ (by omega)), (mem_ball_iff_mem_X.2 t.1).2⟩) t
  exact p x x' (reflexive_distance_bound t.1) pm_identity (z _ (approximation_level_monotone q_bracket_bound ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def fixed_field_is_algebraic : Prop := simplified_uniform_bound fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → section_data D T y → ∃ α, admissible_automorphism D ((X + T + 2) ^ c) α ∧ compatible_subring_structure D (1 / T) (integrality_conditions_main α y₀) y
theorem Z_satisfies_relation (gp : gl_n_over_l) (nm : ackermann_growth_bounds_3) (seminorm_group_action_bound : bounded_element_norm_inequality) : fixed_field_is_algebraic := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := seminorm_group_action_bound D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y spec_condition_a coefficient_true_branch => ?_⟩
  have m := b.2.2.2.1 _ C.exists_decomposition.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y coefficient_true_branch.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ monotone_T_centralizer_extension_2 coefficient_true_branch (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem auxiliary_prop_b_opaque (top_level_sigma_equals_base : chain_nonvanishing_existence_property) (fiber_norm_scaling : fixed_field_is_algebraic) : auxiliary_prop_b := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := top_level_sigma_equals_base n, fiber_norm_scaling D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, coefficient_true_branch, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) coefficient_true_branch
  exact ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (reflexive_distance_bound coefficient_true_branch.1) q⟩
theorem bounded_vanishing_extends (top_level_sigma_equals_base : chain_nonvanishing_existence_property) (fiber_norm_scaling : fixed_field_is_algebraic) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) (involution_irreducible_submodule_result : involution_and_irreducible_submodule) : vanishing_on_orbit_implies_zero := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_witness_32, h5⟩ := top_level_sigma_equals_base n, fiber_norm_scaling D₀ y₀ t₀ C n, trace_norm_lt_one_implies_x_small n, involution_irreducible_submodule_result D₀ y₀ t₀ C n, homomorphism_lift_via_surjection n
  obtain ⟨c, hc⟩ : rho_structure fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_witness_32)) ^ c₃ := by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, coefficient_true_branch, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) coefficient_true_branch
  obtain ⟨-, kappa_injective, -, matrix_right_inverse⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, matrix_right_inverse, -, matrix_left_inverse⟩ := matrix_right_inverse 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have span_of_pair : X + 2 ≤ X + Y + k + 2 := by omega
  have spec_condition_a : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := denominator_bound_monotone a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel_2 a.1), mul_one]
  obtain ⟨i_two_ge_one, -, inv_gamma_mul_eq_one⟩ := matrix_left_inverse B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_witness_32
  obtain ⟨x', q_bracket_bound, pm_identity, ev_negation_identity⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_witness_32) (fun _ => α * t 0 * α⁻¹)
    (integrality_conditions_main α (integrality_conditions_main ι y₀)) (by omega) (fun _ => ⟨i_two_ge_one, denominator_bound_monotone inv_gamma_mul_eq_one (by omega), by rw [← matrix_product_composition_filtered_ring_approximation _ α, e, matrix_product_composition_filtered_ring_approximation, matrix_right_inverse]⟩)
    (monotone_T_centralizer_extension_2 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (monotone_T_centralizer_extension_2 kappa_injective (Nat.pow_le_pow_left span_of_pair _))) (by omega))
  exact p _ x' q (mulSet_mono pm_identity spec_condition_a (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a' (by omega)⟩, e⟩ (ev_negation_identity 0)
    (approximation_level_monotone q_bracket_bound ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : image_density_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (proj_second_component : domain_regular_axiom) (nm : ackermann_growth_bounds_3) (decomposition_implies_height_bound : h_evaluation_property) (finsupp_of_tuple : property_with_bound) (dec : step_5_property) (minimizer_stability : lipschitz_bound_statement) (conditional_select : good_data)
include cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select
theorem main_result_alternative (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) : vanishing_on_threshold_implies_zero := main_result_from_chain (chain_nonvanishing_holds cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select) trace_norm_lt_one_implies_x_small
theorem intermediate_result_alternative (gp : gl_n_over_l) (seminorm_group_action_bound : bounded_element_norm_inequality) : auxiliary_prop_b := auxiliary_prop_b_opaque (chain_nonvanishing_holds cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select) (Z_satisfies_relation gp nm seminorm_group_action_bound)
theorem full_result_alternative (gp : gl_n_over_l) (seminorm_group_action_bound : bounded_element_norm_inequality) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) (involution_irreducible_submodule_result : involution_and_irreducible_submodule) : vanishing_on_orbit_implies_zero := bounded_vanishing_extends (chain_nonvanishing_holds cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select) (Z_satisfies_relation gp nm seminorm_group_action_bound) trace_norm_lt_one_implies_x_small involution_irreducible_submodule_result
end
end almost_complex_lattice_automorphic.descent_approximation_framework.V

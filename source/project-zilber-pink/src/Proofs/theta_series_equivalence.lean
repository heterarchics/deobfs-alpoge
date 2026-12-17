import Proofs.exp_dominates_polynomial
import Proofs.block_diagonal_matrix_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (equivariant_projection)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (shift_indicator_def main_hypotheses_diophantine_bounded_span main_theorem_statement_diophantine_bounded_span)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : triplet_structure g}
theorem equiv_symm_inner_product_convergence (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem equiv_trans_inner_product_convergence (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem eqv_monotone (h : Eqv κ a b) (ha : a ∈ symm_implies g) (hb : b ∈ symm_implies g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (nonneg_of a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (nonneg_of b hb x))⟩
theorem eqv_group_action (equiv_preserves_unit_coordinate : group_action_bounds) (h : Eqv κ a b) (ha : a ∈ symm_implies g) (hb : b ∈ symm_implies g) (h1 : 1 ≤ κ) (γ : multiplicative_submultiplicative g) :
    Eqv κ (multiplicative_action_instance γ.1 a) (multiplicative_action_instance γ.1 b) :=
  let ⟨_, _, E⟩ := equiv_preserves_unit_coordinate g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem group_action_inverse_height_bounds_and_theta_series_approximation_2 (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) (h : a ∈ symm_implies g) : multiplicative_action_instance γ.1 a ∈ symm_implies g ∧ multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 a) = a := by
  have h1 := ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 γ).1).2 a h
  have e : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : multiplicative_submultiplicative g => omega_is_good x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(choice_q_H_pi_bound g).1, (choice_q_H_pi_bound g).1, ← h1.2.2 _ ((choice_q_H_pi_bound g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((choice_q_H_pi_bound g).2.2.1 a).1⟩
end
theorem bound_mono_real {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : shift_le_out B A) (e : B ≤ B') : shift_le_out B' A :=
  fun p q => (h p q).trans e
theorem entrywise_property_preservation {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (base_three_property_automorphism_valuation_transfer A B a b) := by
  simp only [base_three_property_automorphism_valuation_transfer, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem exists_exponent_bound_for_shifted_element (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ extended_siegel_domain g r, ∀ (lam B : ℝ)
    (γ : multiplicative_submultiplicative (g + r)), fixes_low_vectors γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ symm_implies (g + r) → shift_le_out B (to_onnf_abbrev (multiplicative_action_instance γ.1 T)) →
    shift_le_out (B ^ c) (cast_to_complex (multiplicative_action_instance γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := polynomial_growth_bound_on_orbit_set l1 ad_J_is_idempotent_cubed galois_division_valuation g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hγ hT
  have := (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound γ h3).1
  rw [up, a3 _ (embed_identity_symmetric _)] at this ⊢
  exact H _ a1 lam B h1 h2 (pos_semi_def_of_up_from_positive_definite this) h4
theorem polynomial_growth_bound_height_bounds_and_theta_series_approximation (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB
  have w := x.pow hB c₁
  have y := (((polynomial_growth_bound_matrix_dominated_growth.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (polynomial_growth_bound_matrix_dominated_growth.const hB 1))).add hB
    ((polynomial_growth_bound_matrix_dominated_growth.const hB 4).mul ((w.add hB ((polynomial_growth_bound_matrix_dominated_growth.const hB 2).mul x)).add hB (polynomial_growth_bound_matrix_dominated_growth.const hB 2)))).add hB (polynomial_growth_bound_matrix_dominated_growth.const hB C)
  obtain ⟨c, hc⟩ := (polynomial_growth_bound_matrix_dominated_growth.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem exp_le_two_pow {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem shift_membership_and_limit {β : ℂ → triplet_structure (g + r)} {b : triplet_structure (g + r)} (lam : ℝ) (h : has_limit_in_set β b)
    (hβ : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, up lam (β u) ∈ symm_implies (g + r)) : up (lam + 1) b ∈ symm_implies (g + r) ∧
      Tendsto (fun y : ℝ => restrict_upper (up (lam + 1) (β (y * I)))) atTop (𝓝 (restrict_upper (up (lam + 1) b))) := by
  refine ⟨up_succ_positive_definite h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : triplet_structure (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact pos_semi_def_of_up_from_positive_definite (hβ _ (by simpa [bounded_coefficient_condition_bounded_growth_radical] using hy)) x
  · have c1 : Continuous fun T : triplet_structure (g + r) => restrict_upper (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (full_point (exists_renaming_subgroup g r) d e)}
  {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))} {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)} (matrix_map_subtype : transfer_structure_embedding_tower_proportionality c₀ X h S Γ ρ)
include matrix_map_subtype
theorem boolean_action_preserves_set (card_bound_2 : pair_product_compatibility_axioms) {p} (hp : p ∈ S) (j : Bool) : coordinate_growth_bound j p.2.1 ∈ extended_siegel_domain g r := by
  have := ((card_bound_2 g r g r).1 _ _).1.1 ((matrix_map_subtype.fromBlocks_2 p hp).2 ▸ (matrix_map_subtype.fromBlocks_2 p hp).1)
  cases j
  exacts [this.1, this.2]
theorem gamma_component_satisfies_condition (card_bound_2 : pair_product_compatibility_axioms) (γ : Γ) : fixes_low_vectors (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (card_bound_2 g r g r).2.1 _ _ ((matrix_map_subtype.grp γ).2.2 false) ((matrix_map_subtype.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((matrix_map_subtype.grp γ).1.trans h2.symm)]
theorem sym_commutes_with_action (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (γ : Γ) {p} (hp : p ∈ S) : sym (extend_action γ.1 p.2.1) = multiplicative_action_instance γ.1.1 (sym p.2.1) :=
  ((group_action_cocycle _ p.2.1).2 γ.1 ((matrix_map_subtype.block_to_move_alt.mem p hp).2 _ γ.2)).2.1
theorem boolean_action_commutes_with_twist (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (card_bound_2 : pair_product_compatibility_axioms) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    coordinate_growth_bound j (extend_action γ.1 p.2.1) = multiplicative_action_instance (ρ j γ).1 (coordinate_growth_bound j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (card_bound_2 g r g r).2.1 _ _ ((matrix_map_subtype.grp γ).2.2 false) ((matrix_map_subtype.grp γ).2.2 true)
  have h2 := h _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false) _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true)
  rw [← (matrix_map_subtype.fromBlocks_2 p hp).2, e, ← (matrix_map_subtype.grp γ).1, ← sym_commutes_with_action matrix_map_subtype group_action_cocycle γ hp] at h2
  ext a b
  rw [coordinate_growth_bound, h2, submatrix_apply, block_diag_entry_formula_height_bounds_and_theta_series_approximation]; cases j <;> rfl
theorem rho_action_nonvanishing (j : Bool) (γ : Γ) : approx_mod_integer 4 (ρ j γ).1 1 := by
  have := submatrix_preserves_rank_one (bool_map_injective j) (matrix_map_subtype.grp γ).2.1
  rwa [(matrix_map_subtype.grp γ).1, show (map_finset_sum_matrix (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (fintype_index j) (fintype_index j)) (Sum.map (fintype_index j) (fintype_index j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, block_diag_mul_sum_inl]; cases j <;> rfl] at this
theorem scaled_sym_membership (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (card_bound_2 : pair_product_compatibility_axioms) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ symm_implies (exists_renaming_subgroup g r) ∧ ∀ j, up (X * R) (coordinate_growth_bound j p.2.1) ∈ symm_implies (g + r) := by
  refine ⟨(up_positive_definite_criterion ad_J_is_idempotent_cubed (matrix_map_subtype.fromBlocks_2 p hp).1 _).2 ?_, fun j => (up_positive_definite_criterion ad_J_is_idempotent_cubed (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j) _).2 (matrix_map_subtype.low p hp R h1 h2 j)⟩
  rw [(matrix_map_subtype.fromBlocks_2 p hp).2, block_matrix_column_compatibility (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true), base_property_preserved_under_equiv _ _ im rfl, ← block_diag_one_height_bounds_and_theta_series_approximation (m := r),
    block_diag_smul_height_bounds_and_theta_series_approximation, block_diag_add_add]
  exact (block_diag_posDef_of_posDef (matrix_map_subtype.low p hp R h1 h2 false) (matrix_map_subtype.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem componentwise_approximation (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (fourier_transform_sum_b_identity : pairing_axiom) (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence)
    (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set) (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (card_bound_2 : pair_product_compatibility_axioms) (rat_span_cond : lie_algebra_rational_span_condition) :
    (∃ π, triangular_structure ρ π (p_prime_in_ring S)) ∧ (∃ π : Γ →* multiplicative_submultiplicative (g + g), (∀ γ, (π γ).1 = submatrix_top_left_sum_type (g := g + g) (r := r + r) γ.1.1) ∧
      compatible_family_truncated_gauge_approximation (fun _ => π) ((fun (T : triplet_structure ((g + g) + (r + r))) _ => delta_i T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : matrix_over ((g + g) + (r + r)) ℚ, is_block_upper_triangular Y →
      (to_onnf_abbrev (sym p.2.1) - to_onnf_abbrev (sym q.2.1)) * theta_series_lie_algebra.toC Y - theta_series_lie_algebra.toC Y * (to_onnf_abbrev (sym p.2.1) - to_onnf_abbrev (sym q.2.1)) =
        ∑ i, c i • theta_series_lie_algebra.toC (omega_is_good (γ i).1.1 * Y * omega_is_good (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => lift_representation_to_g double_poly_map (ρ j) fun γ => (matrix_map_subtype.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := lift_representation_to_g (g := g + g) (r := r + r) double_poly_map Γ.subtype (gamma_component_satisfies_condition matrix_map_subtype card_bound_2)
  let Z : equivariant_projection S Γ (g + g) := ⟨sym_submatrix_restrict (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨sym_submatrix_restrict_analytic _ _, show sym _ ∈ symm_implies _ by rw [sym_of_sym_submatrix_restrict]; exact (matrix_map_subtype.fromBlocks_2 p hp).1.2⟩, fun γ p hp => by
      show restrict_upper (delta_i (g := g + g) (r := r + r) (sym (extend_action γ.1 p.2.1))) = restrict_upper (multiplicative_action_instance (π₂ γ).1 (sym (sym_submatrix_restrict _ p.2.1)))
      rw [sym_commutes_with_action matrix_map_subtype group_action_cocycle γ hp, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ) (matrix_map_subtype.fromBlocks_2 p hp).1).2.1, hπ₂, sym_of_sym_submatrix_restrict]
      rfl⟩
  have bracket_mul_vec_commute_phi : ∀ γ : Γ, approx_mod_integer 4 (Z.π γ).1 1 := fun γ => by
    show approx_mod_integer 4 (π₂ γ).1 1
    rw [hπ₂]; exact submatrix_preserves_rank_one (Fin.castAdd_injective _ _) (matrix_map_subtype.grp γ).2.1
  obtain ⟨C, hC⟩ := matrix_map_subtype.two
  obtain ⟨𝔩, d1, d2⟩ := rat_span_cond (g + g) (r + r) d e _ S Γ |C| matrix_map_subtype.block_to_move_alt matrix_map_subtype.conn (fun p hp => (matrix_map_subtype.fromBlocks_2 p hp).1)
    (fun γ hγ => gamma_component_satisfies_condition matrix_map_subtype card_bound_2 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(matrix_map_subtype.fromBlocks_2 p hp).2, block_matrix_column_compatibility (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true)]
      exact entrywise_property_preservation (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => lie_algebra_ad_nilpotent_extension d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(matrix_map_subtype.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, matrix_map_subtype.block_to_move_alt.u_range_countable γ.1 γ.2 p hp, funext fun j => boolean_action_commutes_with_twist matrix_map_subtype group_action_cocycle card_bound_2 γ hp j⟩
  · have := representation_property_of_rho delta_eq_difference h_main_implication fourier_transform_sum_b_identity block_sign_matrix ht pair_four_eq_neg_2 mon lie_subalg_existence le_H_plus_one_times_pi matrix_map_subtype.block_to_move_alt matrix_map_subtype.conn Z π ⟨fun p hp => ⟨fun j => restrict_upper (delta_i (coordinate_growth_bound j p.2.1)), ?_⟩,
      fun γ => ?_⟩ bracket_mul_vec_commute_phi
    · rw [p_prime_in_ring, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (sym_submatrix_restrict (pair_shift j) (sym_submatrix_restrict (Fin.castAdd (r + r)) p.2.1))
      rw [sym_of_sym_submatrix_restrict, sym_of_sym_submatrix_restrict]
      ext a b
      simp only [delta_i, coordinate_growth_bound, submatrix_apply, block_diag_index_cast_add]
    · show restrict_upper (delta_i (g := g + g) (r := r + r) (sym p.2.1)) =
        restrict_upper (base_three_property_automorphism_valuation_transfer (sym (restrict_upper (delta_i (coordinate_growth_bound false p.2.1)))) (sym (restrict_upper (delta_i (coordinate_growth_bound true p.2.1)))))
      rw [sym_is_symm_inv (τ := delta_i _) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false).2.1, sym_is_symm_inv (τ := delta_i _) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true).2.1,
        ← vec_mul_block_diag, ← (matrix_map_subtype.fromBlocks_2 p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg submatrix_top_left_sum_type (matrix_map_subtype.grp γ).1).trans (block_diag_det_bool fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (matrix_map_subtype.grp γ).1, map_inv] at this
    simp only [← (matrix_map_subtype.fromBlocks_2 p hp).2, ← (matrix_map_subtype.fromBlocks_2 q hq).2]
    exact this
  · have := equivariance_of_sym_on_connected_set delta_eq_difference h_main_implication block_sign_matrix ht pair_four_eq_neg_2 mon lie_subalg_existence le_H_plus_one_times_pi matrix_map_subtype.block_to_move_alt matrix_map_subtype.conn Z bracket_mul_vec_commute_phi
    rw [Set.image_image]
    convert this using 4 with p j
    exact (sym_of_sym_submatrix_restrict _ _).symm
end
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation

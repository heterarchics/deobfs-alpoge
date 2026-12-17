import Proofs.approximation_valuation_bounds
import Proofs.lie_lattice_integral_matrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.B.approximation_preservation_maps
open Matrix Finset automorphic_forms_lie_algebra automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.adjoint_action_conjugacy
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct indexed_function h_omega_set symm_implies toR omega_is_good good_sequence_properties inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra gram_matrix_determinant axiom_dimension_formula axiom_equivariance compatible_tau_lie approx_mod_integer valuation_divisibility_property_bounded_integer_matrix_constructions primrec_fst_of_tuple hermite_reduction_conditions)
open automorphic_forms (seminorm_structure delta_to_real_matrix)
open automorphic_forms.galois_coercion_approximation (coercion_mul_is_mul ultraproduct_inv conjugation_preserves_pairing congruent_inv_preserved)
open approximation_growth_bounds (growth_param_conditions E Le approximate_function up le_R_implies_le_E)
open almost_complex_lattice_automorphic (structure_alt_jac special_mu_set congruent_mod_n)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem integer_matrix_existence (m_divisible_by_three : pade_approximation_main) (lin : bounded_coefficient_growth) {L : structure_alt_jac n} {J₀ : Fin n → ℝ} {c : group_action_separation_structure L J₀ g m} (h₀ : J₀ ∈ special_mu_set L) {R : ℕ} (b : growth_param_conditions R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, rational_bounded_by R (c.ρ i a b)) (h2 : ∀ i a b, rational_bounded_by R (c.z i a b)) {a : multiplicative_submultiplicative g}
    (z : a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) (h : approx_mod_integer (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, congruent_mod_n M X 1 ∧ respects_quadratic_scaling c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (fin_g_coproduct g × fin_g_coproduct g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have volume_bound_measure : ∀ u p, (A *ᵥ u) p = (continuous_linear_map_pi_proj ℚ c (u ∘ .inl) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := injectivity_of_decomposition c h₀ (rho_z_commute c _) (rho_z_commute c _) (Matrix.ext fun i j => (volume_bound_measure (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (volume_bound_measure _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (volume_bound_measure (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := span_element_scaling (f := fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := span_element_scaling (f := fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h
  have r : ∀ j, c.ρ j = continuous_linear_map_pi_proj ℚ c (Pi.single j 1) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuous_linear_map_pi_proj, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), matrix_conjugate ℝ a (toR (c.ρ j)) =
      continuous_linear_map_pi_proj ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (rational_algebra_membership_characterization c _).1 ((((m_divisible_by_three g).2.2 c.h_lift_zmod).2.1 (matrix_conjugate ℚ a (c.ρ j))).1 (by
      rw [ad_action_commutes_with_toR]
      exact nz z _ (Submodule.subset_span ⟨_, (rational_algebra_membership_characterization c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : matrix_over g ℤ →+* matrix_over g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : matrix_int_cast ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have g_inverse_lipschitz : matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (matrix_int_cast ℚ a * c.ρ j - c.ρ j * matrix_int_cast ℚ a) * matrix_int_cast ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), cast_mul_cast_inv_eq_one, mul_one, add_sub_cancel, sandwich_linear_map_apply]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [g_inverse_lipschitz, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = matrix_int_cast ℚ a⁻¹ from rfl]
      generalize matrix_int_cast ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← ad_action_commutes_with_toR, e, toR_map_add, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR]
    refine congrArg (continuous_linear_map_pi_proj ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conjugacy_weight_surjection h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuous_linear_map_pi_proj ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem main_existence_theorem_lie_algebra (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (p : hodge_locus_property) (o : local_trivialization_exists) :
    bounded_coefficient_growth → nullstellensatz_closure → approximation_growth_bounds.analytic_bound_hypothesis → fast_growing_bounds_algebraic.approximation_valuation_bounds.torsion_approximation_property_approximation_valuation_bounds_2 := by
  rintro lin bounded_of_succ monomial_inverse_map D g m c R fiber_norm_scaling sz ⟨t, t0, t1, red⟩ τ p_lifts_to_ring
  obtain ⟨N, n1, shift_two⟩ := bounded_of_succ D g m c R fiber_norm_scaling sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := fiber_norm_scaling
  obtain ⟨seq_E6_toM, right_mul_end, h1, h2⟩ := sz
  have monomial_to_poly : ∀ {q}, rational_bounded_by R q → rational_bounded_by (E 1 R) q := fun h => ⟨le_R_implies_le_E 1 h.1, le_R_implies_le_E 1 h.2⟩
  have minimum_exponential_sum_implies_zero_derivative := fun M a => integer_matrix_existence (M := M) m_divisible_by_three lin D.mem (b.E 1) (approximation_growth_bounds.le_one_of_le_enum b ((((Le.le_of_le_R seq_E6_toM).add (.le_of_le_R seq_E6_toM)).mul ((Le.le_of_le_R seq_E6_toM).add (.le_of_le_R seq_E6_toM)) :
    Le 2 R _).mono)) (approximation_growth_bounds.le_one_of_le_enum b (((Le.le_of_le_R nR).add (.le_of_le_R right_mul_end) : Le 1 R _).mono)) (fun _ _ _ => monomial_to_poly (h1 _ _ _))
    (fun _ _ _ => monomial_to_poly (h2 _ _ _)) (a := a)
  have dl := fun δ τ => reduction_conjugacy_main choice_q_H_pi_bound le_H_plus_one_times_pi lie_algebra_decomp action_preserves_subspace_and_rank (monomial_inverse_map g t R b seq_E6_toM t0 t1) red (good_filter choice_cp_log_q_bound (tau_relation_holds c l1)) shift_two (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have double_submodule_via_product : E 1 (E 1 R) ≤ E 16 R := up (approximation_growth_bounds.E_add_cancel 1 1 R).le
  have triple_product_of_t_minus_one_is_zero : E 12 R ≤ E 16 R := up le_rfl
  have u4 := le_R_implies_le_E 16 seq_E6_toM
  generalize E 1 (E 1 R) = x at minimum_exponential_sum_implies_zero_derivative double_submodule_via_product
  generalize E 1 R = y, E 12 R = w at minimum_exponential_sum_implies_zero_derivative dl u1 triple_product_of_t_minus_one_is_zero
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (approximate_function (k := 16) b (extract_witness_from_existential_bounded_field_degree_framework u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 n1)), fun M _ block_matrix_type δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (p_lifts_to_ring x₀ hx).1 (e ▸ (p_lifts_to_ring x' hx').1))
  replace h : approx_mod_integer (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := minimum_exponential_sum_implies_zero_derivative M δ z h
  obtain ⟨X', -, hX'⟩ := minimum_exponential_sum_implies_zero_derivative M δ⁻¹ (inv_mem z) (congruent_inv_preserved h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((conjugacy_unique D.mem (conjugacy_mul_product hX hX') (by rw [mul_inv_cancel]; exact identity_matrix_represents_ad_one)).trans gl_int_to_matrix_R_one.symm))
  have property_N := conjugacy_gl_int_implies_property D.mem l1 choice_q_H_pi_bound p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨property_N, cg⟩, Subgroup.subset_closure ⟨property_N, fun i j => (Int.natCast_dvd_natCast.2 block_matrix_type).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := p_lifts_to_ring _ (property_N.2.subset ⟨y, hy, rfl⟩)
  have v2 := conjugacy_preserves_orbit D.mem l1 choice_q_H_pi_bound p hX (p_lifts_to_ring y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end fast_growing_bounds_algebraic.B.approximation_preservation_maps

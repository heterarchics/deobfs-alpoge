import Proofs.analytic_fiber_lifting
import Proofs.theta_function_bounds
import Proofs.polynomial_field_subring
import Proofs.ackermann_valuation_transfer
import Proofs.ackermann_growth_bounds
import Proofs.automorphic_form_orbit

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds
open almost_complex_lattice_automorphic MvPolynomial K U.main_hypotheses_bundle_automorphic_transfer_framework_2

theorem main_result_85 : restriction_preserves_analytic_homogeneous_polynomial_framework := fun n L J _ J' m M R r θ ζ a => by
  have h := orbit_set_invariance L m
  have h2 := dimension_invariance_orbit L m
  obtain ⟨θ', p, q⟩ : ∃ θ', good_condition_for_theta L (affine_set L J') (good_dim L J') (tag_of L J') θ' M R ζ ∧
      orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' = orbit_set_of_theta L (affine_set L J) (good_dim L J) θ := by
    rw [h, h2, indep_J_ackermann_dominated_approximation_5 h]
    exact ⟨θ, (iff_good_condition L).1 a, rfl⟩
  refine ⟨θ', (iff_good_condition L).2 p, fun c k b => ?_⟩
  unfold height_bounded_by bounded_separated_set_def polynomially_defined_subset at b ⊢
  rwa [show span_membership_set L J' θ' = span_membership_set L J θ from q, h, indep_J_ackermann_dominated_approximation_5 h, vanishing_locus_orbit_invariance h h2, maximal_irreducible_component_invariance h h2, indep_J_ackermann_dominated_approximation_3 h h2,
    quotient_set_condition_independent_of_J h, indep_J_ackermann_dominated_approximation_4 h] at b

theorem homogeneous_mv_poly_bound {D : data_bundle_almost_complex_lattice_automorphic} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, D.symplectic_change_of_basis M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.symplectic_change_of_basis M (w * j) fun y => eval (θ y) P := ⟨good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, theta_series_lie_algebra.hom_preserves_smul p, pow_mul]⟩
theorem power_transform_preserves_vanishing {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : structure_involution_properties Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : structure_involution_properties Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← theta_series_lie_algebra.hom_preserves_smul (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem integer_poly_map_property {σ : Type} {P : MvPolynomial σ ℤ} (B : growth_param_conditions R) (h : spectral_gap_data R P) : analytic_path_structure R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ tower_exp_and_integral_bounds.alpha_k_is_integer (h.2 m) (le_trans (by omega) B)⟩
theorem root_of_integer_poly_is_algebraic (B : growth_param_conditions R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : spectral_gap_data R P) (e : aeval (fun _ => ζ) P = 0) : vanishing_ideal_cone_geometry (A 2 R) ζ := by
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (integer_poly_map_property B h) (Unit × ℂ) (fun a _ => a.2) _
  refine holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit ℂ _ (gl_scaling_invariance.tower_one_lower_bound (j := 1) B) (ackermann_bound_index_leq_A1 B _) (ackermann_bound_index_leq_A1 B _) () ζ (·.elim)
    (bounded_polynomial_root_bound (K.P.mono this.h (iterated_ack_right_bound_bounded_by_A1 B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem col_dot_symm (B : growth_param_conditions R) (c : r ≤ R) (c' : l ≤ R) (z : vanishing_ideal_cone_geometry R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, spectral_gap_data R P) :
    complex_invariance (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨c⟩
  have : sc_reaches_class (iterated_ack_right_bound B) l 0 := ⟨c'⟩
  have : K.algebraic_element ℂ (iterated_ack_right_bound B) ζ 1 := .of_exists_and_bound z
  have := fun P : 𝓔 => transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (integer_poly_map_property B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (integer_poly_map_property B (h P.1 (.inr P.2)))
  exact valuation_bound_implies_coverage B

theorem action_preserves_membership (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) : product_in_number_field := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, kappa_injective, theta_specialization, -, full⟩ B nat_abs_le_sup product_height
  classical
  have le : D.tag_of M ≤ D.tag_of 1 := fun _ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv u)
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up, bounded_of_succ⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  obtain ⟨k, matrix_right_inverse, h_dim_bound_2, f1, f2⟩ := product_height.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 kappa_injective
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 matrix_right_inverse
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : vec_2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_mono_product : ∀ i, D.symplectic_change_of_basis M (k + 1) (Θ · i) := fun i => ⟨(embed_to_r_vector D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have w_is_grade_zero := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, span_membership_set D.L D.y₀ θ' W = differential_matrix_data W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w_is_grade_zero y F h), by rw [l_fixes_vector_c y F h, smul_smul, div_mul_cancel₀ _ (w_is_grade_zero y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (standard_derivative_on_ratfunc y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w_is_grade_zero y F h), by rw [e, l_fixes_vector_c y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ span_membership_set D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    homogeneous_mv_poly_bound h_mono_product (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, cauchy_approximation a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have inv_apply_2 : structure_involution_properties D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.Z_F_family x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := homogeneous_mv_poly_bound theta_specialization ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, q_bracket_bound, pm_identity⟩ := bounded_of_succ _ _ g.1.1 g.2 (good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.construct_lattice_data lv ch nu M0 b v (good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on b.jet_implies (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := f2 _ f q_bracket_bound _ (mem x u)
      refine ⟨e, P, Q, s1, s2, cancellation_mod_three, fun y w => (standard_derivative_on_ratfunc y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [l_fixes_vector_c y F h, theta_series_lie_algebra.hom_preserves_smul s1, theta_series_lie_algebra.hom_preserves_smul s2, ← existence_bound_nat_param y F h, pm_identity y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 cancellation_mod_three existence_bound_nat_param using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← existence_bound_nat_param i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => product_height.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => cancellation_mod_three j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, h_dim_bound_2, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨matrix_right_inverse, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, inv_apply_2⟩, power_transform_preserves_vanishing inv_apply_2 a3, ?_⟩
  obtain ⟨P₀, z0, integer_matrix_one, total_scale⟩ := product_height.alg
  obtain ⟨𝓔, 𝓧, power_p_minus_one_in_closure, four_vector_interleave⟩ := product_height.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.approx_relation_monotone_approximation_and_algebraic_transfer (col_dot_symm (l := l) (gl_scaling_invariance.tower_one_lower_bound (j := 2) B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer product_height.card) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)) (root_of_integer_poly_is_algebraic B z0 integer_matrix_one total_scale) fun P h =>
    ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (power_p_minus_one_in_closure P h).1, fun m => ((power_p_minus_one_in_closure P h).2 m).trans (Nat.cast_le.2 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))⟩) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, four_vector_interleave.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (four_vector_interleave.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (cauchy_approximation a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds

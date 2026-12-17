import Proofs.spanning_family_axioms
import Proofs.bounded_poly_algebraic_roots

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.height_discriminant_bounds_3
open almost_complex_lattice_automorphic MvPolynomial pair_factorization_definitions analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds
open analytic_homogeneous_polynomial_framework (differential_matrix_data cauchy_approximation structure_involution_properties)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k r : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem lw_from_8 (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (i) : hensel_structure D (D.tag_of M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem extract_witness_from_existential_bounded_field_degree_framework (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (k * (n + 1)) f := by
  have : ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.construct_lattice_data lv ch nu M0 bs v (good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on bs.jet_implies (X i ^ n)).2
    (fun γ g y v => by have := fun i => lw_from_8 wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => good_tuple_structure_polynomial_representation_and_determinant_solvers.matrix_bounded_iff_entrywise.1 (this i)
  refine good_tuple_structure_polynomial_representation_and_determinant_solvers.matrix_bounded_iff_entrywise.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem one_2 {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : structure_involution_properties Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 cancellation_mod_three existence_bound_nat_param using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← existence_bound_nat_param i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => cancellation_mod_three j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem group_element_satisfies_property (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) : axiom_of_algebraic_independence := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ ring_int_embedding dvd_map B norm_at_infty ⟨-, h_instance_2, full⟩ ⟨E, hE⟩ product_height
  have le : Γ ≤ D.tag_of 1 := fun _ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv (lm u))
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up, bounded_of_succ⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  obtain ⟨k', matrix_right_inverse, nat_abs_le_sup, f1, f2⟩ := product_height.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial matrix_right_inverse nat_abs_le_sup).trans dvd_map
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ ring_int_embedding : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) matrix_right_inverse; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : vec_2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_mono_product : ∀ i, (Θ · i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := fun i => (embed_to_r_vector D _ le).1 ⟨_, p1 i⟩
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have w_is_grade_zero := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, span_membership_set D.L D.y₀ θ' W = differential_matrix_data W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w_is_grade_zero y F h), by rw [l_fixes_vector_c y F h, smul_smul, div_mul_cancel₀ _ (w_is_grade_zero y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (standard_derivative_on_ratfunc y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w_is_grade_zero y F h), by rw [e, l_fixes_vector_c y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ span_membership_set D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (h_mono_product m.1) (pow_mem (h_mono_product m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, cauchy_approximation a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [cauchy_approximation, dotProduct]) (a2 m y u).symm⟩
  have coefficient_true_branch : ∀ i, (θ · i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := b.jet_implies
  have inv_apply_2 : ∀ (ι : Type) [Finite ι] (ξ : vec_2 D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D ∧ hensel_structure D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → structure_involution_properties D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    one_2 (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.Z_F_family x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => product_height.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, q_bracket_bound, pm_identity⟩ := bounded_of_succ (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (coefficient_true_branch t).1 _) (h i).1 : _ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D)
        (fun γ g y v => by have := lw_from_8 wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (extract_witness_from_existential_bounded_field_degree_framework lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at q_bracket_bound pm_identity
      obtain ⟨e, P, Q, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := f2 _ f q_bracket_bound _ (mem x u)
      refine ⟨e, P, Q, s1, s2, cancellation_mod_three, fun y w => (standard_derivative_on_ratfunc y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [l_fixes_vector_c y F h, theta_series_lie_algebra.hom_preserves_smul s1, theta_series_lie_algebra.hom_preserves_smul s2, ← existence_bound_nat_param y F h, pm_identity y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have i_two_ge_one := inv_apply_2 _ η j E (by omega) (fun i => ⟨(h_instance_2 i).1.1, (h_instance_2 i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (coefficient_true_branch p) j :) fun γ g y v => by
      have := lw_from_8 wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff ring_int_embedding.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, i_two_ge_one⟩, power_transform_preserves_vanishing i_two_ge_one a3, ?_, inv_apply_2 _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (coefficient_true_branch p).1 1) (coefficient_true_branch i).1 : _ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D), fun γ g y v => ?_⟩
    have := fun i => lw_from_8 wt i γ (lm g) y v
    simp only [evaluate_over_D, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, integer_matrix_one, total_scale⟩ := product_height.alg
  obtain ⟨𝓔, 𝓧, power_p_minus_one_in_closure, four_vector_interleave⟩ := product_height.eqn
  replace norm_at_infty : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.approx_relation_monotone_approximation_and_algebraic_transfer (col_dot_symm (l := l) (gl_scaling_invariance.tower_one_lower_bound (j := 2) B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (product_height.card.trans norm_at_infty)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer lR)
    (root_of_integer_poly_is_algebraic B z0 ⟨integer_matrix_one.1.trans norm_at_infty, fun m => (integer_matrix_one.2 m).trans (Nat.cast_le.2 norm_at_infty)⟩ total_scale) fun P h =>
    ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ((power_p_minus_one_in_closure P h).1.trans norm_at_infty), fun m => ((power_p_minus_one_in_closure P h).2 m).trans (Nat.cast_le.2 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer norm_at_infty))⟩) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (k := 9) (by omega)))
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
end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.height_discriminant_bounds_3

import Proofs.diophantine_approximation_3
import Proofs.galois_analytic_approximation
import Proofs.bordered_matrix_killing_form
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure
open Matrix Filter Topology Metric automorphic_forms.integer_matrix_properties
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset gl_rep_one action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex vector_x lam_ge_1)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

theorem submatrix_2 (n : ℕ) : ∃ m : ℕ, ∀ d ≤ n, Summable fun A : sq_matrix d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : sq_matrix d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  choose m h using fun d => summable_power_decay (fun (A : sq_matrix d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨(Finset.range (n + 1)).sup m, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem bounded_on {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : automorphic_data_axioms X a j μ t) {h : A → ℂ}
    {c k : ℕ} {u : G → ℝ} (hu : Summable u) (h1 : ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ) {D : ℝ} (zero_pos_def : 0 ≤ D)
    (hD : ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ (2 * c)) : ∃ B : ℝ, ∀ y ∈ X, ‖subgroup_finiteness_property_base a j k h y‖ * μ y ^ k ≤ B := by
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have sign_form : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖twisted_coeval_term a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le sign_form ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) zero_pos_def)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, twisted_coeval_term a j k h γ (a δ x) = _ from K.measure_m_equals_opaque_constant k δ hx, norm_mul, norm_pow] at h3
  rw [← K.teichm_ller_lift δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem l2_distance_squared {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) {ι : Type} {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i, D.smooth_decay_condition (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) {y} (hy : y ∈ D.X) {v} (e : D.pm D.y₀ *ᵥ v = v) :
    HasSum (fun i => W.prime_span_is_prime D v (F i) y) (W.prime_span_is_prime D v (fun y => ∑' i, F i y) y) := by
  obtain ⟨w, rfl⟩ : ∃ w, c.B *ᵥ w = v := e ▸ group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c L.lie_algebra_property_instance L.lie_instance v
  obtain ⟨r, height_zero_real, s, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.Z_satisfies_relation c (c.bij.2 y hy).1
  obtain ⟨R, hR⟩ := matrix_left_inverse.isBounded.exists_norm_le
  have p : ∀ z : ℂ, c.cd y + z • w ∈ ball (c.cd y) r →
      Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + z • c.B *ᵥ w) = c.pt (c.cd y + z • w) := fun z q => by
    rw [← (c.bij.2 y hy).2.2, ← mulVec_smul, ← mulVec_add, ← group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c (s q)]
    exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
      rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
        (c.bij.1 _ (s q)).1
  exact Complex.hasSum_deriv_of_summable_norm (U := {z : ℂ | c.cd y + z • w ∈ ball (c.cd y) r}) (hu.mul_right ((1 + R) ^ q))
    (fun i => (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c).1 (h i)).comp (f := fun z : ℂ => c.cd y + z • w) (by fun_prop) fun z m => s m).congr
      fun z m => congrArg (F i) (p z m)) (isOpen_ball.preimage (f := fun z : ℂ => c.cd y + z • w) (by fun_prop))
    (fun i z m => by
      rw [p z m]
      exact ((b i).2 _ (matrix_right_inverse (unit_shift_lemma m))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hR _ (unit_shift_lemma m))) q) (b i).1)) (by simpa using height_zero_real)

theorem trivial_proposition_summability_approximation (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : series_convergence_and_approximation := fun n => by
  obtain ⟨m, submatrix_2⟩ := submatrix_2 n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b derivation_vanishes_on_k0 => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) L.lie_algebra_property_instance
  obtain ⟨u, hu, h1⟩ : ∃ u : D.tag_of M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖multiplicative_action_instance γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((submatrix_2 _ l).comp_injective (i := fun γ : D.tag_of M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (lam_ge_1 _) (lam_ge_1 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (membership_implies_condition γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : automorphic_data_axioms D.X (fun γ : D.tag_of M => multiplicative_action_instance γ.1) (fun γ => D.twisted_determinant (integer_cast_bound_at_level D γ.1)) (fun y => √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => group_action_preserves_subset (membership_implies_condition γ.2) u, fun y _ => gl_rep_one y, fun γ δ y u => ⟨action_composition_group_action_height_bounds_2 _ _ y,
      (congrArg (D.twisted_determinant · y) (int_matrix_mul_compat_complex γ.1 δ.1)).trans ((vector_x cn (membership_implies_condition δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (vector_x cn (membership_implies_condition γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, lam_ge_1 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, mu_prime_at_base, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.tag_of M, D.smooth_decay_condition (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h) := fun γ => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_invariant_under_group c (membership_implies_condition γ.2) ⟨hh, C, a, b⟩).1
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _).1 (fun y hy => (vector_x cn (membership_implies_condition γ.2) hy).1) k
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ : D.tag_of M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)), fun y hy => by
      obtain ⟨g_at_base, g1, -, g2, -⟩ := g y hy
      have matrix_right_inverse := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (lam_ge_1 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (lam_ge_1 y)) m)))) mu_prime_at_base))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one g_at_base.le g1 two_ne_zero)) g_at_base.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left matrix_right_inverse (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := bounded_on K hu h1 mu_prime_at_base hE
  exact ⟨⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.summable_family_analytic_membership c ho (hu.mul_left _) extract_witness_from_existential_bounded_field_degree_framework).1, fun γ i y hy => K.measure_m_equals_opaque_constant k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => l2_distance_squared c ho (hu.mul_left _) extract_witness_from_existential_bounded_field_degree_framework hy e⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure

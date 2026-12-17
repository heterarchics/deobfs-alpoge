import Proofs.bounded_geometry_decomposition
import Proofs.cocycle_neighborhood_decomposition
import Proofs.operator_norm_polynomial_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Matrix Complex Metric Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.local_approximation_and_group_action
open W (height_growth_structure symplectic_structure)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference t_pow_r_eq real_part_of_2i_mu lie_algebra_padic_definitions domain_regular_axiom gl_n_over_l type_one_condition)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (evaluation_map_well_defined unit_element_one)
open descent_approximation_framework.Std (bilinear_form_invariance_under_scaling)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem trace_divisibility_bound {t : Fin 2 → sq_matrix D.n ℝ} (h : type_one_condition D t) (w : vec_2 D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, evaluation_norm_bound D D.y₀ (t i *ᵥ v) = evaluation_norm_bound D D.y₀ v := fun i => by
    have := bilinear_form_invariance_under_scaling (h.1 i).1.1 D.y₀ v
    rwa [(h.1 i).2.2.1] at this
  have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
  have p := theta_proportionality D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
  have e2 : evaluation_norm_bound D D.y₀ ((-2 : ℝ) • v) = 4 * evaluation_norm_bound D D.y₀ v := by
    simp only [evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, n, n] at p
  have g_inverse_lipschitz : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
    have : 0 < evaluation_norm_bound D D.y₀ _ := distance_positive_for_nonzero (y0_in_domain_X D) m
    linarith
  exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • g_inverse_lipschitz,
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • g_inverse_lipschitz⟩)
theorem eigenvalue_decomposition_bound {t : Fin 2 → sq_matrix D.n ℝ} (h : type_one_condition D t) {R e : ℕ} (am : matrix_entrywise_analytic_analytic_matrix_implicit_function R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] vec_2 D.n ℂ}
    {μ : vec_2 D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have pair_relation_def : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, matrix_right_inverse, matrix_left_inverse⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((val_eval_in_subring (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => val_eval_in_subring (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, matrix_right_inverse, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.embed_right_real D.y₀ *ᵥ β w)) = β w := by
      rw [← N.matrix_regularity_and_sqrt.ad_map_eq, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact valuation_pair_lex_order (trace_divisibility_bound h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), matrix_left_inverse i w]
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := am
  have b := polynomial_annihilator_norm_bound i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) two_pow_le_ack_three (LinearMap.ext fun w => z _ (by
      rw [aeval_eigenvalue_map β.map_add β.map_smul hT, pow_four_le_two_pow, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) pair_relation_def).trans ?_⟩⟩
  · rw [map_add, matrix_right_inverse, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem seminorm_structure_existence (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (cn : image_density_property) (hn : bounded_conjugate_existence) {t : Fin 2 → sq_matrix D.n ℝ} (h : type_one_condition D t) {R : ℕ} (implies_E : is_constructible_curve R D.n)
    (am : matrix_entrywise_analytic_analytic_matrix_implicit_function R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (vec_2 D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = evaluation_norm_bound D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : multiplicative_submultiplicative (nonsingular_submonoid gp D) D.X e d) (μ : vec_2 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = y0_in_domain_X D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(coercion_difference D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ symplectic_structure D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.smooth_decay_condition f → S.equivariant_differentiability fun x => f x) ∧
      S.derivation_basis_structure (fun g x => real_part_of_2i_mu D g x) (fun x => inner_product_of_Z_up D x) ∧ neighborhood_structure S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨asymptotic_height_bound, nR, c, nat_matrix_to_real, c', nat_matrix_to_real_fwd, -, implies_E⟩ := implies_E
  obtain ⟨nu, cl⟩ := implies_E D le_rfl
  have bad_reduction_condition : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) asymptotic_height_bound
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 nat_matrix_to_real
  have functor_preserves_fn : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have m_def_11 : 2 * 2 ^ c ≤ C := by nlinarith
  have main_rank_bound : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right main_rank_bound z)
  have bounded_of_succ : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := (gp D).2.2.2.2 _ (y0_in_domain_X D).2
  have cm : Continuous fun g : sq_matrix D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, finset_product_norm_ratio, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨submonoid_element_is_nonsingular (1 : nonsingular_submonoid gp D), mul_one _, one_mulVec _, (y0_in_domain_X D).2⟩
  choose d _ _ B h_iso_2 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := p_adic_lift_bound hχ (C := R) (by linarith) (Nat.cast_le.2 nat_matrix_to_real_fwd)
  choose ψ p0 p1 p2 two_pow_le_ack_three using fun i => p_adic_lift_bound (hψ i) (C := R) (by linarith) (Nat.cast_le.2 nat_matrix_to_real_fwd)
  have index_three : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have graded_alg_hom_iterated : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have delta_le_v0_times_two_pow_T : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(coercion_difference D D.y₀ (χ a)) ∧ √(coercion_difference D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, y0_in_domain_X] using (x1 0 index_three).2.2 a m
  have pow_four_le_two_pow : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(coercion_difference D D.y₀ (ψ i a)) ∧ √(coercion_difference D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, y0_in_domain_X] using (p1 i 0 index_three).2.2 a m
  have n_is_positive_choice_cardinality_bounds : ∀ (x : D.X) r, √(coercion_difference D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(coercion_difference D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := c0_prime_bound x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (delta_le_v0_times_two_pow_T a m).1.trans k, (delta_le_v0_times_two_pow_T a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] vec_2 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 index_three).1
    rw [inj_on_cayley_transform ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 index_three).2.1.symm))] at this
    simpa [coercion_difference, evaluation_norm_bound, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have exponential_growth_bounds_4 : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := n_is_positive_choice_cardinality_bounds _ _ (pow_four_le_two_pow i b (graded_alg_hom_iterated l)).2 l
    rw [← (p1 i b (graded_alg_hom_iterated l)).2.1, ← a1, μβ]
    exact ⟨a2, (pow_four_le_two_pow i b (graded_alg_hom_iterated l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.height_range_card (β a)).1 ⟨a, rfl⟩).1
  have trace_zero_sl2_subalgebra : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := eigenvalue_decomposition_bound h am μβ pβ (fun i a l => by
      have k := (tr D D _ (reflection_fixes_v (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := bilinear_form_invariance_under_scaling (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (graded_alg_hom_iterated l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (n_is_positive_choice_cardinality_bounds ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (delta_le_v0_times_two_pow_T a (graded_alg_hom_iterated l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).height_range_card (β (z i))).2 ⟨pβ _, (total_scale i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, integer_matrix_one], fun i => (val_eval_in_subring (.id ℂ _) (μ.comp (B i)) (fun b l => (exponential_growth_bounds_4 i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (total_scale i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have witt_trunc_lift : ∀ x z : D.X, coercion_difference D x z = coercion_difference D z x := fun x z => ((trace_norm_lt_one_implies_x_small D _ x.2).2.2.1 _ z.2).2.2.1
  have subring_membership_from_posdef_and_antisymmetric : ∀ (x z : D.X) r, √(coercion_difference D z x) ≤ r → ∀ v, evaluation_norm_bound D x v ≤ (1 + r) ^ c * evaluation_norm_bound D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (distance_nonneg_local_approximation_and_group_action z v))
  have cmp := fun x z => subring_membership_from_posdef_and_antisymmetric x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.smooth_decay_condition f → ∀ (g : nonsingular_submonoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    two_pow_le_ack_three i _ (((tr D D _ (reflection_fixes_v (submonoid_element_is_nonsingular g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → evaluation_norm_bound D D.y₀ a ≤ r ^ 2 * evaluation_norm_bound D D.y₀ b → ν a ≤ r * ν b := fun height_zero_real l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg height_zero_real (n0 _))).2
  have is : ∀ {g}, g ∈ height_growth_structure D → g *ᵥ D.y₀ = D.y₀ → ∀ v, evaluation_norm_bound D D.y₀ (g *ᵥ v) = evaluation_norm_bound D D.y₀ v := fun m e v => by
    have := bilinear_form_invariance_under_scaling ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : nonsingular_submonoid gp D, κ • y0_in_domain_X D = y0_in_domain_X D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := y0_in_domain_X D, q := fun x z => √(coercion_difference D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ symplectic_structure D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, zeta_first_n_coords := fun x z => ?_, qs := fun x z => congrArg _ (witt_trunc_lift x z), adjusted_quadratic_form := fun g x z => ?_
    finite_tiling_existence := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := ext_galois_basis (y0_in_domain_X D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := unit_shift_lemma _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), evaluation_norm_bound := fun r height_zero_real u hu x l => ?_, chi_zero_eq_y := x0
    h_mult_submult := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    ball_image_cond := fun x l => c0_prime_bound x ⟨x.2, one_mulVec _⟩ (bounded_of_succ l), combined_map_first_component := p0
    h_ball_approximation := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (pow_four_le_two_pow i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    h_ball_cover := fun i x m l => p2 i x m (bounded_of_succ l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    surjectivity_alpha := fun a => let ⟨b, e, _⟩ := trace_zero_sl2_subalgebra a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, bad_reduction_condition.trans main_rank_bound, (Nat.cast_le.2 (finset_product_norm_ratio.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans main_rank_bound,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s height_zero_real r1 s0 u hu v boolean_component_weight w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε boolean_component_weight p hp => ?_, trace_zero_sl2_subalgebra,
    fun i b => up (val_eval_in_subring (μ.comp (B i)) (.id ℂ _) (fun b l => (exponential_growth_bounds_4 i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (distance_positive_for_nonzero x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [coercion_difference, evaluation_norm_bound]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (bilinear_form_invariance_under_scaling (submonoid_element_is_nonsingular g).1 _ _))
  · have a : √(coercion_difference D x z) ^ 2 = evaluation_norm_bound D x (z - x) := Real.sq_sqrt (distance_nonneg_local_approximation_and_group_action x _)
    have b : √(coercion_difference D z w) ^ 2 = evaluation_norm_bound D z (w - z) := Real.sq_sqrt (distance_nonneg_local_approximation_and_group_action z _)
    have p := theta_proportionality x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (witt_trunc_lift x z ▸ l) (w - z)
    refine sqrt_le_linear_bound C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right m_def_11 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(coercion_difference D x z) * √(coercion_difference D z w)) := by positivity
    rw [add_sq, a, b, coercion_difference]
    linarith [distance_nonneg_local_approximation_and_group_action x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (distance_nonneg_local_approximation_and_group_action x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ nonsingular_submonoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert matrix_right_inverse 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert matrix_left_inverse using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := theta_proportionality D.y₀ (x - D.y₀) D.y₀
    have l' : evaluation_norm_bound D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ evaluation_norm_bound D D.y₀ (x - D.y₀ - D.y₀) := distance_nonneg_local_approximation_and_group_action (y0_in_domain_X D) _
    have o := (nu _ x.2 D.y₀ (y0_in_domain_X D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine sqrt_le_linear_bound C1 height_zero_real ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right functor_preserves_fn (sq_nonneg r)]
  · have kappa_injective : proj_second_component D D.y₀ = 1 := by simp [proj_second_component, determinant_of_identity_is_zero, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]
    obtain ⟨_, _, g_at_base, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.twisted_determinant · x.1) (Matrix.map_mul (f := ofRealHom))) ((galois_descent_framework.K.cocycle_property cn (submonoid_element_is_nonsingular g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(g_at_base      _ x.2).1, (g_at_base _ x.2).2.1, ?_⟩, fun g => hl _ (evaluation_map_well_defined cn _).1, fun g => n0_times_c0_cubed_bound _ (evaluation_map_well_defined cn _).1⟩
    · have := congrArg norm (((trace_norm_lt_one_implies_x_small D     _ x.2).2.2.1 _ x.2).2.2.2 _ (submonoid_element_is_nonsingular g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (y0_in_domain_X D).2).2.2.1
      have z : 0 ≤ coercion_difference D D.y₀ x := distance_nonneg_local_approximation_and_group_action (y0_in_domain_X D) _
      have g1 : inner_product_of_Z_up D D.y₀ = 1 :=        by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, kappa_injective, unit_element_one cn (y := D.y₀) (y0_in_domain_X D).2, norm_one]
      rw [t_pow_r_eq, kappa_injective, g1, unit_element_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (g_at_base _ x.2).1.le)
      change _ ≤ Real.exp (C * √(coercion_difference     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans main_rank_bound) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (boolean_component_weight w))) (boolean_component_weight w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := unit_shift_lemma _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((exp_ad_minus_one_norm_bound (y0_in_domain_X D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨subring_membership_from_posdef_and_antisymmetric ⟨_, m⟩ _ _ l w, subring_membership_from_posdef_and_antisymmetric _ ⟨_, m⟩ _ (witt_trunc_lift _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (distance_nonneg_local_approximation_and_group_action (y0_in_domain_X D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [binomial_plus_linear_inequality c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (m_def_11.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.real_quadratic_operator D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 (y0_in_domain_X D).2).2 matrix_left_inverse
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, evaluation_norm_bound])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine boolean_component_weight _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : nonsingular_submonoid gp D).1 ⟨(1 : nonsingular_submonoid gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end fast_growing_bounds_algebraic.growth_bounds_and_global_properties

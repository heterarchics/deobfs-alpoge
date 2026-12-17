import Proofs.bounded_type_annihilators
import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open matrix_quadratic_form_bounds (ex)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k : ℕ} {f : vec_2 D.n ℝ → ℂ} {x y : vec_2 D.n ℝ}

theorem sqrt_power_factorization {g g' J : ℝ} (p : 0 ≤ J) (e : g' * J ^ 2 = g) : √(g ^ k) = J ^ k * √(g' ^ k) := by
  rw [← e, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
theorem equivariant_value_invariance (cn : image_density_property) (h : D.symplectic_change_of_basis M k f) {γ} (i : γ ∈ D.tag_of M) (m : y ∈ D.X) : p_adic_norm_formula D k f (multiplicative_action_instance γ y) = p_adic_norm_formula D k f y := by
  rw [W.p_adic_norm_formula, W.p_adic_norm_formula, h.2 γ i y m, sqrt_power_factorization (norm_nonneg _) (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) m).2.2, norm_mul, norm_pow, mul_left_comm, mul_assoc]; rfl
theorem bound_monotone_standard_approximation_transfer {Z Z' : ℕ} (h : section_data D Z y) (l : Z ≤ Z') : section_data D Z' y := ⟨h.1, fun a n => (h.2 a n).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((bounded_lattice_approximation.posDef_bounded_lattice_approximation h.1).posSemidef.dotProduct_mulVec_nonneg _))⟩
theorem bounded_on_compartment (ch : N.arc_relation_property) (cn : image_density_property) (block_embed : assignment_family) (h : D.symplectic_change_of_basis 3 k f) (u : auxiliary_structure_parametric_polynomial_construction_3 D k f) (a : D.cone_data_approximation_admissibility) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, eta_pos, O, -, o', -, H⟩ := block_embed D 3 a a.K three_pos a.annihilator_is_zero.1 a.annihilator_is_zero.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.annihilator_is_zero.1.image_of_continuousOn (((ch D).1 _ zero_mem_V).1.mono a.annihilator_is_zero.2))
  have block_extract_lower_right := Set.prod_mono (graded_finite_generation.sub_2 (m := a.m) three_pos eta_pos) o'
  obtain ⟨C, hC⟩ := cS.exists_bound_of_continuousOn (a1.continuousOn.mono block_extract_lower_right)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS (f := Θ) fun p hp =>
    let ⟨K, t, ht, l⟩ := (a1 p (block_extract_lower_right hp)).contDiffAt.exists_lipschitzOnWith
    ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨C₂, p₂, g2⟩ := bounded_on_domain (D := D) cn
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (a.N j i : ℂ)‖ := ⟨_, rfl⟩
  have mem_A_zero_iff : 0 ≤ A := hA ▸ by positivity
  refine ⟨(|C| + K) * (C₂ * (1 + A) ^ (D.n * 2)) ^ k * ((D.n * 2 * k).factorial * Real.exp 1), fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.cone_vector fun j => I * t j‖ ≤ ‖t‖ * A := by
    rw [hA, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
  have shift_two := (g2 _ x (a.annihilator_is_zero.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.cone_vector fun j => I * t j‖ ≤ (1 + A) * (1 + ‖t‖) by nlinarith [norm_nonneg t]) _) p₂)
  have e := a2 x (a.annihilator_is_zero.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (z j)) tr
  have m := graded_finite_generation.set_Q_membership three_pos z
  have q_bracket_bound : ∀ j, ‖(fun j => ex (I * t j / (2 * (3 : ℕ)))) j‖ ≤ Real.exp (-t j) := fun j => by
    rw [show (fun j => ex (I * t j / (2 * (3 : ℕ)))) j = exp (-(Real.pi * t j / 3) : ℝ) from congrArg exp (by
      push_cast; linear_combination Real.pi * t j / 3 * I_mul_I), norm_exp_ofReal]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)])
  generalize (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q at e m q_bracket_bound
  have n1 : ‖Θ (q, D.co D.y₀ x)‖ ≤ (|C| + K) * Real.exp (-‖t‖) := by
    rcases isEmpty_or_nonempty (Fin a.m) with _ | _
    · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
      exact (hC _ ⟨m, x, hx, rfl⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right K.2))
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (product_update_split (‖·‖ ≤ 1)
        (fun i => (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 m)) (by simp) j)), x, hx, rfl⟩
    have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simp [Function.update_of_ne n]]
    have := hK.dist_le_mul (q, D.co D.y₀ x) ⟨m, x, hx, rfl⟩ _ m'
    rw [a3 u _ (block_extract_lower_right m') ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
    exact this.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg C)) (d.trans ((q_bracket_bound j).trans (Real.exp_le_exp.2 (neg_le_neg
      ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (hj i)))))) dist_nonneg (by positivity))
  have degree_triple := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + ‖t‖) (by positivity)
    (D.n * 2 * k))) (Real.exp_pos (-‖t‖)).le
  rw [mul_assoc (_ : ℝ), ← Real.exp_add, add_neg_cancel_right] at degree_triple
  rw [← e, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) shift_two k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left degree_triple (by positivity)))
  generalize 1 + A = u, 1 + ‖t‖ = v, |C| + K = w
  ring
theorem class_from_div3 (ch : N.arc_relation_property) (cn : image_density_property) (block_embed : assignment_family) (matrix_map_subtype : graded_finite_generation.covering_condition_graded_module_integrality) (h : D.symplectic_change_of_basis 3 k f) (u : auxiliary_structure_parametric_polynomial_construction_3 D k f) :
    BddAbove (p_adic_norm_formula D k f '' D.X) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨𝒞, f1, f2, -⟩ := matrix_map_subtype D 3 three_pos dvd_rfl
  choose C hC using bounded_on_compartment ch cn block_embed h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C', Set.forall_mem_image.2 fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← equivariant_value_invariance cn h i m]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (norm_nonneg _)
    (c0 _ (group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) m)).2.1))).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))

theorem isotropic_submodule_trivial (W : Submodule ℝ (vec_2 D.n ℝ)) (h : ∀ x ∈ W, x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, ad D.L ℝ v *ᵥ x ∈ W) : W = ⊥ := by
  let S : Submodule ℝ (vec_2 D.n ℝ) := ⨅ x ∈ W, W.comap (ad D.L ℝ x).mulVecLin
  have ms : ∀ v, v ∈ S ↔ ∀ x ∈ W, ad D.L ℝ v *ᵥ x ∈ W := fun v => by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie v, neg_mem_iff]
  have u : IsUnit (transpose_relation D.L ℝ).det := (M_nonsingular D.mem).isUnit
  have y0_in_domain_X := (ms _).1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S D.y₀).1 fun φ q => by
    obtain ⟨z, hz⟩ : ∃ z, ∀ v, φ v = z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := ⟨(fun i => φ (Pi.single i 1)) ᵥ* (transpose_relation D.L ℝ)⁻¹, fun v => by
      rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ u, vecMul_one]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)⟩
    have sk : ∀ a b c, a ⬝ᵥ transpose_relation D.L ℝ *ᵥ ad D.L ℝ b *ᵥ c = -((ad D.L ℝ b *ᵥ a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ c) := fun a b c => by
      rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie b), neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have witt_trunc_lift : ∀ a b, a ⬝ᵥ transpose_relation D.L ℝ *ᵥ b = b ⬝ᵥ transpose_relation D.L ℝ *ᵥ a := fun a b => by rw [ad_trace_bilinear_form, ad_trace_bilinear_form, trace_mul_comm]
    have e : transpose_relation D.L ℝ * (ad D.L ℝ D.y₀ * ad D.L ℝ z * ad D.L ℝ D.y₀) = 0 := matrix_bilinear_form_injective fun a b => by
      have := (Submodule.mem_dualAnnihilator φ).1 q _ ((ms (ad D.L ℝ (ad D.L ℝ D.y₀ *ᵥ b) *ᵥ ad D.L ℝ D.y₀ *ᵥ a)).2 fun x m => by
        rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact sub_mem ((h _ ((h x m).2 _ ⟨a, rfl⟩)).2 _ ⟨b, rfl⟩) ((h _ ((h x m).2 _ ⟨b, rfl⟩)).2 _ ⟨a, rfl⟩))
      rw [hz, sk, neg_eq_zero, witt_trunc_lift] at this
      simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero]
      rw [sk, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, dotProduct_neg, this, neg_neg]
    rw [((isUnit_iff_isUnit_det _).2 u).mul_right_eq_zero] at e
    rw [hz, ad_trace_bilinear_form, ← neg_eq_zero, ← trace_neg, ← mul_neg, ← D.mem.1, pow_succ, ← mul_assoc, trace_mul_comm, pow_two, ← mul_assoc,
      ← mul_assoc, e, zero_mul, trace_zero])
  refine eq_bot_iff.2 fun x m => by_contra fun n => ((bounded_lattice_approximation.posDef_bounded_lattice_approximation (zero_mem_V (D := D))).dotProduct_mulVec_pos n).ne' ?_
  have m' : L.left_mult_conjugation D.L D.y₀ *ᵥ x ∈ W := by
    rw [L.left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem m (W.smul_mem _ (y0_in_domain_X _ (y0_in_domain_X x m)))
  have := (h _ (add_mem m m')).1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, (h _ m).1, (h _ m').1, ad_trace_bilinear_form, trace_mul_comm, ← ad_trace_bilinear_form] at this
  rw [star_trivial, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation]
  linarith
theorem height_reduction_step (cn : image_density_property) (tr : lie_algebra_padic_definitions) (proper_subgroup_existence : isomorphism_existence) (nd : number_field_height_bounds_2) {D₀ : data_bundle_almost_complex_lattice_automorphic} (s₀ : irreducibility_and_nonzero D₀) (n : ℕ) : ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) ι (X Z k : ℕ) f, irreducibility_and_nonzero D →
    D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < k → f ∈ D.tempered_analytic_functions → (∀ y ∈ D.X, p_adic_norm_formula D k f y ≤ 1) → ∀ x, section_data D Z x →
      ∃ y, section_data D ((X + 2) ^ c) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D k f y := by
  suffices H : ∀ m, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) ι (X Z k : ℕ) f, irreducibility_and_nonzero D → D.n = m → theta_functoriality D₀ D ι X X → 0 < k → f ∈ D.tempered_analytic_functions →
      (∀ y ∈ D.X, p_adic_norm_formula D k f y ≤ 1) → ∀ x, section_data D Z x →
        ∃ y, section_data D ((X + 2) ^ c) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D k f y by
    choose c hc using H
    obtain ⟨e, he⟩ := Finite.exists_le fun m : Fin (n + 1) => c m
    refine ⟨e, fun D ι X Z k f a b d p q r x t => (hc _ D ι X Z k f a rfl d p q r x t).imp fun y o => ?_⟩
    have l : c D.n ≤ e := he ⟨_, Nat.lt_succ_of_le b⟩
    exact ⟨bound_monotone_standard_approximation_transfer o.1 (Nat.pow_le_pow_right (by omega) l), o.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_cast; omega) (Nat.mul_le_mul_right _ l)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))⟩
  intro m
  by_cases q : ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (ι₁ : _) (X₁ : ℕ), irreducibility_and_nonzero D₁ ∧ D₁.n = m ∧ theta_functoriality D₀ D₁ ι₁ X₁ X₁
  swap
  · exact ⟨0, fun D ι X _ _ _ a b d => (q ⟨D, ι, X, a, b, d⟩).elim⟩
  obtain ⟨D₁, ι₁, X₁, s₁, rfl, b₁⟩ := q
  have fx : symplectic_structure D₁ 1 = D₁.X := Set.ext fun y => and_iff_left (one_mulVec y)
  obtain ⟨c, hc⟩ := nd D₁ 1 1 ⟨⟨by simp, by simp⟩, by simp⟩ (mul_one _) (one_mulVec _) (fun W h => isotropic_submodule_trivial W fun x m =>
    ⟨(h x m).2.1, fun v p => (h x m).2.2 v p (one_mulVec v)⟩) (fun z => s₁.1 (by rw [← one_mulVec D₁.y₀, z, zero_mulVec]))
    (mul_one _) (by simp)
  refine ⟨c, fun D ι X Z k f a b d p o r x t => ?_⟩
  obtain ⟨g, reflection_fixes_v, -⟩ := proper_subgroup_existence D₀ D₁ ι₁ D ι _ _ _ _ s₀ s₁ a b₁ d b.symm
  obtain ⟨t1, -, -, t2, j, delta_x_expansion_sum, -, delta_eq_difference, -⟩ := tr D₁ D g reflection_fixes_v
  obtain ⟨_, _, c0, -⟩ := (cn D₁).2.2.2.2
  have ring_int_embedding : ∀ y ∈ D₁.X, j y ≠ 0 := fun y m z => (c0 y m).1.ne' (by rw [← (delta_eq_difference y m).1, z]; simp)
  have e : ∀ y ∈ D₁.X, p_adic_norm_formula D₁ k (fun y => f (g *ᵥ y) / j y ^ k) y = p_adic_norm_formula D k f (g *ᵥ y) := fun y m => by
    rw [W.p_adic_norm_formula, W.p_adic_norm_formula, sqrt_power_factorization (norm_nonneg _) ((mul_comm _ _).trans (delta_eq_difference y m).1), norm_div, norm_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (ring_int_embedding y m)))]
  obtain ⟨x, m, rfl⟩ := t1.surjOn t.1
  rw [fx] at hc
  obtain ⟨y, m', q_bracket_bound, pm_identity⟩ := hc D g X Z k _ a reflection_fixes_v (fun ω q => Submodule.subset_span ⟨1, by simp [commutant_of_lie_element], ext_iff_mulVec.2 fun v => by
    obtain ⟨v, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (reflection_fixes_v.1.trans (reflection_fixes_v.2.1.trans (Module.finrank_fin_fun ℝ).symm))).ge (Submodule.mem_top (x := v))
    rw [over_morphism_component_properties, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec, mulVecLin_apply, mulVec_mulVec, q, Matrix.mul_one]⟩)
    d.2.2.2.2.1 p (division_preserves_membership ((t2 f).1 o.1) delta_x_expansion_sum.1 ring_int_embedding k) (fun y m => (e y m).trans_le (r _ (t1.mapsTo m))) x m t
  exact ⟨_, q_bracket_bound, e x m ▸ e y m' ▸ pm_identity⟩

theorem scaled_product_sum (iterate_ack_four_le_ack_six : matrix_quadratic_form_bounds.height_bound_thue_siegel) (n : ℕ) : ∃ C : ℕ, ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  choose C hC using fun e => iterate_ack_four_le_ack_six e (ball 0 1) (closedBall 0 (1 / 2)) (fun x => max (1 / 2) (2 * ‖x‖)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one) (by fun_prop) fun _ _ => lt_max_of_lt_left one_half_pos
  obtain ⟨c, hc⟩ := Finite.exists_le fun e : Fin (n + 1) => C e
  refine ⟨c, fun e l m => (hC e m).imp fun E ⟨a, b, h⟩ => ⟨a, b.trans (Nat.mul_le_mul_right _ (hc ⟨e, Nat.lt_succ_of_le l⟩)),
    fun f s d z q x p => ?_⟩⟩
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have : ∀ j : ℕ, (∀ x ∈ ball 0 1, ‖f x‖ ≤ s * 2 ^ j * max (1 / 2) (2 * ‖x‖) ^ m) →
      ‖f x‖ ≤ s * 2 ^ 0 * max (1 / 2) (2 * ‖x‖) ^ m := fun j => by
    induction j with
    | zero => exact fun h => h x (mem_ball_zero_iff.2 (by linarith))
    | succ j ih => exact fun r => ih fun y o => (le_total ‖y‖ (1 / 2)).elim (fun l => (h f _ d z r y
        (mem_closedBall_zero_iff.2 l)).trans_eq (by ring)) fun l => (q y o).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (le_max_of_le_right (by linarith)))))
  have := this m fun y o => (q y o).trans (by
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right s0 (one_le_pow₀ (by linarith [le_max_left (1 / 2) (2 * ‖y‖)])))
  rwa [pow_zero, mul_one, max_eq_left (by linarith)] at this
theorem infl_bound_via (N l : ℕ) : l ^ N ≤ (N + 1) ^ N * 2 ^ l :=
  (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l N.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) N).trans (by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ N.le_succ).trans (Nat.div_mul_le_self _ _))))
theorem weight_norm_product_formula (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom) (m : x ∈ D.X) (m' : y ∈ D.X) : p_adic_norm_formula D k f x = ‖matrix_map_subtype D k f y x‖ * √(t_pow_r_eq D x y ^ k) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have a := (c0 y m').1
  have b := norm_pos_iff.2 ((norm_le_of_product_norm_le D y m').2.2.1 x m).2.1
  have := sqrt_power_factorization (k := k) b.le (div_mul_cancel₀ (inner_product_of_Z_up D x * inner_product_of_Z_up D y) (pow_pos b 2).ne')
  rw [mul_pow, Real.sqrt_mul' _ (by positivity)] at this
  rw [W.p_adic_norm_formula, matrix_map_subtype, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_assoc, t_pow_r_eq,
    ← this, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
theorem unit_avoidance_subset (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom) {c c' m : ℕ} (nu : ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
    1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c) {β χ} (h : matrix_inverse_data c' D 1 y (d := derivation_as_end D) β χ) (o : f ∈ D.tempered_analytic_functions) (b : ∀ x ∈ D.X, p_adic_norm_formula D k f x ≤ 1)
    (g : ∀ s : ℝ, DifferentiableOn ℂ (fun a => matrix_map_subtype D k f y (χ a)) (ball 0 1) → (∀ a ∈ ball 0 1, ‖matrix_map_subtype D k f y (χ a)‖ ≤ s) →
      ∀ a, ‖a‖ ≤ 1 / 4 → ‖matrix_map_subtype D k f y (χ a)‖ ≤ s * (1 / 2) ^ m) (hx : x ∈ D.X) (q : c' * coercion_difference D x y ≤ 1 / 16) :
    p_adic_norm_formula D k f x ≤ (2 ^ c) ^ k * (1 / 2) ^ m := by
  have z := mem_ball_self (x := (0 : Fin (derivation_as_end D) → ℂ)) one_pos
  have hy : y ∈ D.X := h.surj_onto_image.1 ▸ (h.pt 0 z).1.1
  have d0 : ∀ x, 0 ≤ coercion_difference D y x := fun x => (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).posSemidef.dotProduct_mulVec_nonneg _
  have r1 : ∀ x ∈ D.X, t_pow_r_eq D x y ^ k ≤ 1 := fun x m => pow_le_one₀ (nu x m y hy).1.le ((le_mul_of_one_le_right (nu x m y hy).1.le
    (le_add_of_nonneg_right (div_nonneg (d0 x) c.cast_nonneg))).trans (nu x m y hy).2.1)
  obtain ⟨a, ha, rfl⟩ := h.surj_onto_image.2 x ⟨hx, one_mulVec x⟩ (by rw [((norm_le_of_product_norm_le D y hy).2.2.1 x hx).2.2.1]; linarith)
  have n := ((h.pt a ha).2.2 0 z).1
  rw [sub_zero, h.surj_onto_image.1] at n
  obtain ⟨φ, p1, p2⟩ := ((norm_le_of_product_norm_le D y hy).1 _).1 ((symplectic_family_condition D).mul_mem o ((symplectic_family_condition D).pow_mem (evaluation_map_well_defined cn (proj_second_component D y)) k)).1
  rw [weight_norm_product_formula cn norm_le_of_product_norm_le hx hy]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (r1 _ hx))).trans (g _ (((p1.comp β.differentiableOn fun a m =>
    ⟨_, (h.pt a m).1.1, (h.pt a m).2.1⟩).mul_const _).congr fun a m => (div_eq_mul_inv _ _).trans (congrArg (· * _)
      ((p2 _ (h.pt a m).1.1).trans (congrArg φ (h.pt a m).2.1)))) (fun a m => ?_) a (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2)
  have m' := (h.pt a m).1.1
  have d1 := ((h.pt 0 z).2.2 a m).2
  rw [h.surj_onto_image.1, zero_sub, norm_neg] at d1
  have e := (weight_norm_product_formula cn norm_le_of_product_norm_le m' hy).symm.trans_le (b _ m')
  have height_zero_real := (nu _ m' y hy).1
  have r2 := one_le_pow₀ ((nu _ m' y hy).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (d0 _))
    (show _ ≤ (2 : ℝ) by nlinarith [mem_ball_zero_iff.1 m, norm_nonneg a]) c) height_zero_real.le)) (n := k)
  refine (le_mul_of_one_le_right (norm_nonneg _) r2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (by positivity) (r1 _ m') two_ne_zero)) (norm_nonneg _)).trans e)
theorem normalize_weight_above_half (cn : image_density_property) (h : D.symplectic_change_of_basis 3 k f) (b : BddAbove (p_adic_norm_formula D k f '' D.X)) (m : x ∈ D.X) (n : f x ≠ 0) : ∃ a : ℂ,
    D.symplectic_change_of_basis 3 k (a • f) ∧ (∀ y ∈ D.X, p_adic_norm_formula D k (a • f) y ≤ 1) ∧ ∃ y ∈ D.X, 1 / 2 < p_adic_norm_formula D k (a • f) y := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have l := fun y m => le_csSup b ⟨y, m, rfl⟩
  have p := (mul_pos (norm_pos_iff.2 n) (Real.sqrt_pos.2 (pow_pos (c0 x m).1 k))).trans_le (l x m)
  obtain ⟨_, ⟨y, q, rfl⟩, r⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, m⟩) (half_lt_self p)
  generalize sSup (p_adic_norm_formula D k f '' D.X) = S at l p r
  have e : ∀ y, p_adic_norm_formula D k ((S : ℂ)⁻¹ • f) y = p_adic_norm_formula D k f y / S := fun y => by
    rw [W.p_adic_norm_formula, W.p_adic_norm_formula, Pi.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg p.le, mul_assoc, div_eq_inv_mul]
  exact ⟨(S : ℂ)⁻¹, ⟨(symplectic_family_condition D).smul_mem h.1 _, fun γ i y m => by simp only [Pi.smul_apply, smul_eq_mul, h.2 γ i y m]; ring⟩,
    fun y m => (e y).trans_le ((div_le_one p).2 (l y m)), y, q, ((lt_div_iff₀ p).2 (by linarith)).trans_eq (e y).symm⟩
theorem exponential_product_inequality {A : ℝ} {a b c K : ℕ} (p : 0 ≤ A) (h : A ≤ 2 ^ a) (q : 0 < K) :
    A ^ (c * K) * ((2 ^ b) ^ K * (1 / 2) ^ ((a * c + b + 1) * K)) ≤ 1 / 2 := by
  have : A ^ c * (2 ^ b * (1 / 2) ^ (a * c + b + 1)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h c)
    (by positivity)).trans_eq (by rw [← pow_mul, ← mul_assoc, ← pow_add, pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (this.trans one_half_lt_one.le) q.ne').trans this
theorem composite_natural_number_bound_bounded_type_annihilators {j S c m e n l k V : ℕ} (a : e ≤ n) (b : j ≤ S * (m + 1) ^ e) (d : m + 1 ≤ c * l * (k + 1)) (h : 2 ^ l ≤ V * (k + 1)) :
    j ^ 2 ≤ S ^ 2 * (c * (2 * n + 1)) ^ (2 * n) * V * (k + 1) ^ (2 * e + 1) :=
  calc j ^ 2 ≤ (S * ((c * l) ^ n * (k + 1) ^ e)) ^ 2 := Nat.pow_le_pow_left (b.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left d e).trans
        ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at d) a)))))) 2
    _ = S ^ 2 * c ^ (2 * n) * (k + 1) ^ (2 * e) * l ^ (2 * n) := by generalize k + 1 = u; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((infl_bound_via _ _).trans (Nat.mul_le_mul_left _ h))).trans_eq (by
      generalize k + 1 = u, 2 * n + 1 = v; ring)

theorem graded_zmod_family_under_structural_hypotheses (ch : N.arc_relation_property) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (block_embed : assignment_family) (extract_witness_from_existential_bounded_field_degree_framework : vanishing_implies_zero_property) (co : graded_finite_generation.covering_condition_graded_module_integrality) (iterate_ack_four_le_ack_six : matrix_quadratic_form_bounds.height_bound_thue_siegel) : main_implication_d_matrix_determinant_diophantine_approximation := by
  intro tr norm_le_of_product_norm_le _ nu hl proper_subgroup_existence coefficient_true_branch col_dot_symm nd conditional_select matrix_entry_bound_conjTranspose D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := height_reduction_step cn tr proper_subgroup_existence nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := coefficient_true_branch n
  obtain ⟨h_witness_32, x_exists_3⟩ := col_dot_symm n
  obtain ⟨c₆, x_def⟩ := conditional_select n
  obtain ⟨c7_nonneg, h_norm_ratio_bound⟩ := matrix_entry_bound_conjTranspose n
  obtain ⟨h_c_3, iterate_bound⟩ := scaled_product_sum iterate_ack_four_le_ack_six n
  obtain ⟨lam_times_minkowski_nonneg, h_rho_structure⟩ : rho_structure fun W => W + (W + 3) ^ h_witness_32 := by pb
  obtain ⟨e, he⟩ : rho_structure fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ c7_nonneg * h_c_3) ^ 2 * ((lam_times_minkowski_nonneg * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := by pb
  refine ⟨e, fun D ι X k j f s_iota_equals_s_e_iota hn quarter_min a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := quarter_min.2.2.2.2.1
  have i_two_ge_one : D.matroid_isomorphism D 1 := (show int_vec_to_rat (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (D.tag_of 3).one_mem)
  have bounded_of_succ : ∀ B, 0 < B → denominators_bounded_by B (1 : sq_matrix D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : filtration_pair D (D.tag_of 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn s_iota_equals_s_e_iota dt 1 1 _ i_two_ge_one (bounded_of_succ 1 one_pos) (X_in_W_level_set.ge zero_mem_V)
  beta_reduce
  obtain ⟨u₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := x_def D X hn s_iota_equals_s_e_iota dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have matrix_right_inverse : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero matrix_right_inverse ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := triple_product_of_t_minus_one_is_zero y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 matrix_right_inverse) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_snd_bound := extract_witness_from_existential_bounded_field_degree_framework D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ inner_product_of_Z_up D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (double_submodule_via_product y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_norm_ratio_bound D X hn s_iota_equals_s_e_iota dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, matrix_inverse_data c₃ D 1 p (d := derivation_as_end D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w_of_EE_identity := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w_of_WEx_identity := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w_of_EE_identity w_of_WEx_identity
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, g_inverse_lipschitz⟩ := iterate_bound _ en (((l + 1) * lam_times_minkowski_nonneg * c₁ + c₂ + 1) * (k + k₀))
  refine composite_natural_number_bound_bounded_type_annihilators (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ c7_nonneg) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (lam_times_minkowski_nonneg * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.symplectic_change_of_basis 3 k fun x => ∑ i, u i * f i x := equivariant_function_characterization_filtered_ring_approximation.1 (linear_combination_of_bounded_functions (fun i => bounded_type_from_larger_group le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (divisor_x_is_variable le_H_plus_one_times_pi _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, l_fixes_vector_c⟩ := normalize_weight_above_half cn (bounded_fn_mul g u1) (class_from_div3 ch cn block_embed co (bounded_fn_mul g u1) (graded_finite_generation.divisibility_mul_product_graded_module_integrality block_embed three_pos g h_snd_bound)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 l_fixes_vector_c v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F s_iota_equals_s_e_iota hn quarter_min K0 f1.1 f2 x (by_contra fun twisted_coeval_term => (l_fixes_vector_c.trans_le (x_exists_3 D X hn s_iota_equals_s_e_iota dt _ 1 1 1 _ 1 F l1 i_two_ge_one
    (mul_one _) (bounded_of_succ 1 one_pos) K0 (bounded_type_from_larger_group le_rfl f1) (fun y m => f2 y m.1) x (X_in_W_level_set.ge m) twisted_coeval_term)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y i_two_ge_one (bounded_of_succ _ (by omega)) (X_in_W_level_set.ge t.1).2 (bound_monotone_standard_approximation_transfer t (Nat.le_add_right _ _))
  have := unit_avoidance_subset cn norm_le_of_product_norm_le (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => g_inverse_lipschitz _ r d
    fun a o => by rw [matrix_map_subtype, v0 p hp a o, zero_mul, zero_div]) (group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [equivariant_value_invariance cn f1 i t.1] at this
  refine (l_fixes_vector_c.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (exponential_product_inequality (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_rho_structure (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w_of_EE_identity.le _))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J

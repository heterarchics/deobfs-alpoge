import Proofs.local_chart_trivialization
import Proofs.matrix_poly_decomposition
import Proofs.analytic_inverse_period
import Proofs.adjoint_weight_decomp
import Proofs.lie_subalgebra_fiber_membership

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic Filter Topology augmented_filter_structure automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open theta_series_lie_algebra (co real_cast_bound_at_level at_5 extended_siegel_domain)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
variable {n g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {𝔲 : theta_series_lie_algebra.Sub r}

theorem period_determinant_power_identity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {𝒯} (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ T ∈ extended_siegel_domain g r, ∀ k,
    co M (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T) k ^ (2 * E) = (matrix_quadratic_form_bounds.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := graded_alg_hom_iterated.mono
  refine ⟨e * (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((graded_alg_hom_iterated.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem lattice_action_preserves_module {γ : gl_int n} (h : preserves_structure D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ affine_set D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ affine_set D μ₀ ∧
    (matrix_factorization_of_submodule D μ₀ (γ.1.map Int.cast *ᵥ μ) F → matrix_factorization_of_submodule D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : real_cast_bound_at_level (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.stability_implies_eigenspace_preservation h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.is_nilpotent_iff_complexified.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem rank_locally_constant {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : matrix_factorization_prop) (h₀ : μ₀ ∈ special_mu_set D) {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} {Λ : Subgroup (gl_int n)} {k q : ℕ} {s : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, modular_form_structure D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * e2_matrix_product σ (of F) ^ k)
include fx h₀ hf p
theorem analytic_composition_on_section {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => to_lex_ordering (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' affine_set D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (to_lex_ordering (Φ w)) (L i j)
  have analytic : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ matrix_factorization_of_submodule D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (rank_locally_constant analytic.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (analytic.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ matrix_factorization_of_submodule D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => e2_matrix_product σ (of (F w))) v := theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem measurable_composition_on_section (property_N : structural_axioms) (im : decomposition_bound_prop) {z : ℂ → B.P r} (hz : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, z u ∈ e.σ '' affine_set D μ₀)
    (t1 : weakly_in_subalgebra (ex approx_star) fun u => (theta_series_lie_algebra.to_onnf_abbrev (z u).1, unit_conjugate (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(at_5 (z u).1 i j).im| : ℂ)) ∈ ex approx_star) :
    (fun u => ψ (z u)) ∈ ex approx_star := by
  have m₀ : μ₀ ∈ affine_set D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, matrix_factorization_of_submodule D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 shift_two using hz
  choose! A t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A using fun u (m : u ∈ bounded_coefficient_condition_bounded_growth_radical) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := property_N n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex approx_star := fun c φ h => by
    refine ex_plus_one_le_2n_plus_51 (pow_mem ((ex approx_star).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← shift_two u m]
    exact ((mul_le_mul (le_abs_self c) (a_le_t_minus_invR_times_J_with_Q u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have c0_prime_bound : weakly_in_subalgebra (ex approx_star) fun u => I • unit_conjugate (t u) := .smul (.iInf_mem_x fun i => .of_exists_and_bound (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have n0_times_c0_cubed_bound : weakly_in_subalgebra (ex approx_star) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.linear_combination_of_evaluations l).sub_2 c0_prime_bound).energy_minus_max_def fun u m => by
    rw [← shift_two u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace n0_times_c0_cubed_bound : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex approx_star := extremal_finite_product_iff.2 fun i => n0_times_c0_cubed_bound (LinearMap.proj i)
  replace n0_times_c0_cubed_bound : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex approx_star := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex approx_star).smul_mem (pow_mem (add_mem (one_mem _) n0_times_c0_cubed_bound) N) (C' : ℂ)
  have delta_le_v0_times_two_pow_T : weakly_in_subalgebra (ex approx_star) fun u => (A u)⁻¹.map ofReal := .of_entries fun i j => extremal_real_bound_membership n0_times_c0_cubed_bound fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have n_is_positive_choice_cardinality_bounds : weakly_in_subalgebra (ex approx_star) fun u => ad D.L ℂ (-(I • unit_conjugate (t u))) := c0_prime_bound.linear_combination_of_evaluations (almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', n_le_T_choice_cardinality_bounds_3⟩ : ∃ F' : ℂ → period_domain_seminorm_axiom_bundle D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • unit_conjugate (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex approx_star := ⟨_, fun _ => rfl, (((weakly_in_subalgebra.const 1).add n_is_positive_choice_cardinality_bounds).transpose_2.mul (delta_le_v0_times_two_pow_T.transpose_2.mul (.const (of F)))).matrix_eq_entrywise⟩
  have bound_256C_h_le_C0_v0_2T : (fun u => e2_matrix_product σ (of (F' u))) ∈ ex approx_star := mv_polynomial_eval_in_subalgebra (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => n_le_T_choice_cardinality_bounds_3 x.1 x.2) σ
  have bound_512C_sq_le_C0 : ∀ χ, (fun u => theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ -(I • unit_conjugate (t u)))) ∈ ex approx_star := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖bounded_of_le ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [unit_conjugate] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have bound_256C_sq_x_beta_le_C0prime : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex approx_star := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine ex_plus_one_le_2n_plus_51 ((ex approx_star).smul_mem (bound_512C_sq_le_C0 χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.scaled_evaluation_set (a2 u m)))) _ _ (ackermann_bound_by_A u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine ex_plus_one_le_2n_plus_51 (mul_mem (pow_mem (sum_mem bound_256C_sq_x_beta_le_C0prime) q) (pow_mem bound_256C_h_le_C0_v0_2T k)) fun u _ m => ?_
  rw [← shift_two u m, p _ (F' u) (e' u ▸ (ackermann_bound_by_A u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem measure_m_equals_opaque_constant {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (eisenstein_lambert_series : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem jac_times_prod (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (property_N : structural_axioms) (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {Γ Λ} (gp : e.arithmetic_group_condition_automorphic_transfer_framework M Γ) (le : Λ ≤ Γ)
    (lv : F.theta_abelian_variety_heights) {h_main_conditions b_element} (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M h_main_conditions) (b : B.D.Base M θ b_element) {k : ℕ} {s : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, modular_form_structure D μ₀ Λ k χ (f χ)) (c₀ : theta_series_lie_algebra.coefficient_sum_type g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → slice_by_index (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : sq_matrix (good_dim D μ₀) ℂ), e2_matrix_product σ (F * u) = u.det ^ q * e2_matrix_product σ F) ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → e2_matrix_product σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * e2_matrix_product σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ affine_set D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' affine_set D μ₀ → isomorphism_data_affine_map_intertwining M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ group_action_analytic_solution.chain_and_tails_property U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := bounded_of_succ n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, mu_prime_at_base, hE⟩ := period_determinant_power_identity a graded_alg_hom_iterated
  obtain ⟨j, ring_int_embedding, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, matrix_factorization_of_submodule D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * e2_matrix_product σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ q * e2_matrix_product σ (of (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', mu_prime_at_base.ne', ring_int_embedding.ne']
  · obtain ⟨β, u1, δ, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := gp.2.1 γ (le u)
    have m' := (lattice_action_preserves_module (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u1) (((lv _ M).1 δ).1 double_submodule_via_product).1 triple_product_of_t_minus_one_is_zero u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ double_submodule_via_product _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((lattice_action_preserves_module (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (map_submodule_by_linear β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact measure_m_equals_opaque_constant v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' affine_set D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.analytic v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.analytic v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact analytic_composition_on_section fx h₀ hf p (h.analytic v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := o.primitive_root_conjugacy β xl
  exact extremal_iff_property.1 (mul_mem (pow_mem (measurable_composition_on_section fx h₀ hf p property_N im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem sum_bounded_by_next_growth _) (pow_mem opaque_implication_3 _)))

theorem relation_symmetric_analytic_coordinate_subalgebra {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem relation_transitive_analytic_coordinate_subalgebra {κ : Type} {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem measurable_set_inclusion_from_group_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (monomial_to_poly : property_existence_and_separation) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (good_dim : weight_inclusion) (property_N : structural_axioms)
    (embed_to_r_vector : separation_and_eigenvalue_conditions) (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) : gamma_function_space_inclusion := fun g => theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (monomial_to_poly g))
      (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (al g) (brumerkraemer_bound a d weighted_matrix_sum al g)))) fun M M0 ⟨⟨⟨c, h_main_conditions, h_mu_property⟩, monomial_to_poly⟩, weighted_matrix_sum, al, a0⟩ r 𝔲 𝒟 block_matrix_type B κ _ θ b_element b
        n D μ₀ e Γ h₀ gp W cl => by
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c h_main_conditions h_mu_property
  obtain ⟨-, monomial_to_poly⟩ := monomial_to_poly r 𝔲 𝒟 block_matrix_type B κ θ b_element b
  obtain ⟨⟨𝒯, product_height⟩, weighted_matrix_sum, -⟩ := weighted_matrix_sum r 𝔲 𝒟 block_matrix_type B κ θ b_element b
  have top : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := Set.ext fun μ => and_iff_left (almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial)
  obtain ⟨ad, un, embed_torsion⟩ := (good_dim n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have fiber_norm_scaling : compatible_tau_lie (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀) := ⟨ad.1.top_divides_y0 a.l, almost_complex_lattice_automorphic.L.strong_implies_weak_condition ad.2⟩
  obtain ⟨G, Φ, π, gl_int_to_matrix_R⟩ := to_transfer_data a y d t lc map_to_V.delta_eq_difference M0 block_matrix_type fiber_norm_scaling
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 block_matrix_type B κ θ b_element b _ _ fiber_norm_scaling (un le_top)).1
  have e2_matrix_product := (a0 r 𝔲 𝒟 block_matrix_type B κ θ b_element b _ _ fiber_norm_scaling).1
  rw [embed_torsion, top] at gl_int_to_matrix_R z₁ e2_matrix_product
  have X := fun μ m => gl_int_to_matrix_R.im.2 ⟨μ, m, rfl⟩
  have st := (((embed_to_r_vector n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ affine_set D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ jet_universe_contains_special_set M {x} → valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ x) (slice_by_index 𝒟.θ θ z) := fun x m z m' i => (monomial_to_poly x m z m').2
    (orbit_map_monotone (W' := shifted_set _ x) (Set.singleton_subset_iff.2 ⟨theta_series_lie_algebra.y_in _ m.1, maps_into_E_X m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ affine_set D μ₀, valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ (e.σ μ)) (slice_by_index 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((monomial_to_poly _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ (e.σ μ)) (slice_by_index 𝒟.θ θ z)}
  have two_pow_le_ack_three : ∀ z ∈ V, ∃ μ ∈ W, z ∈ jet_universe_contains_special_set M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (theta_series_lie_algebra.relation_at_zero (s₁ k) j).2 ((z₁.le (element_in_closure ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (relation_transitive_analytic_coordinate_subalgebra j (relation_symmetric_analytic_coordinate_subalgebra (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ theta_specialization (slice_by_index (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((weighted_matrix_sum ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨element_of_set_in_domain k, μ, i, relation_transitive_analytic_coordinate_subalgebra j ((monomial_to_poly x m z (element_of_set_in_domain k)).2 (element_in_closure k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := e2_matrix_product.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := two_pow_le_ack_three z j
    (z₀.le (orbit_map_monotone (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ jet_universe_contains_special_set M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F residue_field_alg_inst => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s residue_field_alg_inst
  obtain ⟨c₀, 𝒰, c0, proj_omega_action, un⟩ := equiv_extension_preserves_injectivity a y map_to_V M0 h_mu_property b product_height (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π gl_int_to_matrix_R e2_matrix_product
  obtain ⟨φ, g1, -, g2, eta2_over_eta3_cubed⟩ := jac_times_prod a property_N bounded_of_succ fx im h₀ e gp le_rfl y.lv graded_alg_hom_iterated b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := gl_int_to_matrix_R.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := gl_int_to_matrix_R.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := gl_int_to_matrix_R.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.vec_eq_of_map_linear_eq_zero fun φ => (Submodule.mem_bot ℚ).1 (almost_complex_lattice_automorphic.L.span_rational_characterization.1 s0 φ)
    rw [← e1, ← e2, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' proj_omega_action
  obtain ⟨P, zc⟩ := o.zero_set_periodic_point_existence ⟨v, m₁⟩
  obtain ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := eta2_over_eta3_cubed _ G Φ π 𝒰 U subset_rfl gl_int_to_matrix_R c0 o
  obtain ⟨U', -, u1, double_submodule_via_product, P', -, triple_product_of_t_minus_one_is_zero⟩ := group_action_analytic_solution.P.property_from_element a.G.f.analytic_dense G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    eta2_over_eta3_cubed (fun γ u v m => g2 v m _ (U.u_range_countable γ u v m).1 (U.u_range_countable γ u v m).2.symm) analytic_zeta_polynomial_dependence_result
  rw [u1, double_submodule_via_product] at triple_product_of_t_minus_one_is_zero
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 triple_product_of_t_minus_one_is_zero fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (theta_series_lie_algebra.eval_bind_eval _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (theta_series_lie_algebra.good_uniformization_hypotheses.prime_ideal_zero_locus_existence_assertion _ _ (B.X r) (slice_by_index (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨proj_omega_action, by rw [← e1, ← show U.x v = dx_ratio_eq_co_ratio _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((theta_series_lie_algebra.relation_at_zero l (coordinate_map_equivalence y graded_alg_hom_iterated b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := two_pow_le_ack_three z j
    refine (theta_series_lie_algebra.relation_at_zero l (coordinate_map_equivalence y graded_alg_hom_iterated b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 triple_product_of_t_minus_one_is_zero _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F residue_field_alg_inst))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end automorphic_transfer_framework.analytic_coordinate_subalgebra

import Proofs.analytic_coordinate_subalgebra

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace diophantine_approximation_bounds_7.character_span_and_polynomial_separation
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
open MvPolynomial in
theorem homogeneous_nonvanishing_transfer {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ nonvanishing_product_set Y θ 𝒰 ∧ eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • dx_ratio_eq_co_ratio θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, dx_ratio_eq_co_ratio, matrix_quadratic_form_bounds.F.proportional_entries_from] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, theta_series_lie_algebra.eval_bind_eval, e, theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework Filter Topology automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.L automorphic_transfer_framework.analytic_coordinate_subalgebra
open matrix_quadratic_form_bounds.F (theta_specialization)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open theta_series_lie_algebra (co at_5)
variable {n g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {𝔲 : theta_series_lie_algebra.Sub r}
  (property_N : structural_axioms) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
include property_N fx im h₀
theorem real_quadratic_operator : ∃ (F' : vec_2 n ℂ → period_domain_seminorm_axiom_bundle D μ₀) (η : vec_2 n ℚ → vec_2 n ℂ → ℝ), (∀ μ ∈ affine_set D μ₀, matrix_factorization_of_submodule D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, modular_form_structure D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ affine_set D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → vec_2 n ℂ, (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ν u ∈ affine_set D μ₀) →
      (weakly_in_subalgebra (ex approx_star) fun u => (theta_series_lie_algebra.to_onnf_abbrev (e.σ (ν u)).1, unit_conjugate (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(at_5 (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex approx_star) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex approx_star) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex approx_star := by
  have m₀ : μ₀ ∈ affine_set D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, matrix_factorization_of_submodule D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := property_N n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ -(I • unit_conjugate (t μ)))‖, fun μ m => (ackermann_bound_by_A μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.scaled_evaluation_set (a2 μ m)))) _ _
      (ackermann_bound_by_A μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex approx_star := fun c φ h => by
    refine ex_plus_one_le_2n_plus_51 (pow_mem ((ex approx_star).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (a_le_t_minus_invR_times_J_with_Q _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have c0_prime_bound : weakly_in_subalgebra (ex approx_star) fun u => I • unit_conjugate (t (ν u)) := .smul (.iInf_mem_x fun i => .of_exists_and_bound (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have n0_times_c0_cubed_bound : weakly_in_subalgebra (ex approx_star) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.linear_combination_of_evaluations l).sub_2 c0_prime_bound).energy_minus_max_def fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace n0_times_c0_cubed_bound : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex approx_star := extremal_finite_product_iff.2 fun i => n0_times_c0_cubed_bound (LinearMap.proj i)
  replace n0_times_c0_cubed_bound : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex approx_star := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex approx_star).smul_mem (pow_mem (add_mem (one_mem _) n0_times_c0_cubed_bound) N) (C' : ℂ)
  have delta_le_v0_times_two_pow_T : weakly_in_subalgebra (ex approx_star) fun u => (A (ν u))⁻¹.map ofReal := .of_entries fun i j => extremal_real_bound_membership n0_times_c0_cubed_bound fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have n_is_positive_choice_cardinality_bounds : weakly_in_subalgebra (ex approx_star) fun u => ad D.L ℂ (-(I • unit_conjugate (t (ν u)))) := c0_prime_bound.linear_combination_of_evaluations (almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((weakly_in_subalgebra.const 1).add n_is_positive_choice_cardinality_bounds).transpose_2.mul (delta_le_v0_times_two_pow_T.transpose_2.mul (.const (of F)))).matrix_eq_entrywise, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖bounded_of_le ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [unit_conjugate] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (bounded_of_succ : nullstellensatz_closure) {Γ} (gp : e.arithmetic_group_condition_automorphic_transfer_framework M Γ) {c h_main_conditions b_element} (h_mu_property : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c h_main_conditions) (b : B.D.Base M θ b_element) (k : ℕ)
  (s : Finset (vec_2 n ℚ)) {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {Φ π} (h : isomorphism_data_affine_map_intertwining M (e.σ '' affine_set D μ₀) G Φ π)
include a y bounded_of_succ gp h_mu_property b h
theorem local_analytic_zero_equivalence {c₀ : theta_series_lie_algebra.coefficient_sum_type g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, group_action_analytic_solution.chain_and_tails_property U Ψ ∧ ∀ f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ,
    (∀ χ ∈ s, modular_form_structure D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := bounded_of_succ n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, mu_prime_at_base, hE⟩ := period_determinant_power_identity a (a.b.ps_val_galois g r M _ h_main_conditions h_mu_property)
  obtain ⟨j, ring_int_embedding, hj⟩ := b.full
  obtain ⟨F₁, η, f1, eta_pos, f2, l_fixes_vector_c⟩ := real_quadratic_operator property_N fx im h₀ e
  have X : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' affine_set D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 shift_two using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * e2_matrix_product σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := o.primitive_root_conjugacy β xl
    obtain ⟨n_le_T_choice_cardinality_bounds_3, bound_512C_sq_le_C0⟩ := l_fixes_vector_c _ (fun u m => n1 _ (xl.2.1 m)) (t1.energy_minus_max_def fun u m => by rw [shift_two _ (xl.2.1 m)])
      fun i j => ex_plus_one_le_2n_plus_51 (t2 i j) fun u _ m => by rw [shift_two _ (xl.2.1 m)]
    have bound_256C_sq_x_beta_le_C0prime := sum_mem fun χ (_ : χ ∈ s) => bound_512C_sq_le_C0 χ
    rw [Finset.sum_fn] at bound_256C_sq_x_beta_le_C0prime
    exact extremal_iff_property.1 (mul_mem (pow_mem (mul_mem (pow_mem bound_256C_sq_x_beta_le_C0prime q) (pow_mem (mv_polynomial_eval_in_subalgebra (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => n_le_T_choice_cardinality_bounds_3 x.1 x.2) σ) k)) _) (mul_mem (pow_mem sum_bounded_by_next_growth _) (pow_mem opaque_implication_3 _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * e2_matrix_product σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ q * e2_matrix_product σ (of (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((analytic_composition_on_section fx h₀ hf p (h.analytic v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.analytic v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.analytic v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.vec_eq_of_map_linear_eq_zero fun φ => (Submodule.mem_bot ℚ).1 (almost_complex_lattice_automorphic.L.span_rational_characterization.1 z0 φ)
    rw [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u1) (((y.lv _ M).1 δ).1 double_submodule_via_product).1 triple_product_of_t_minus_one_is_zero u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ double_submodule_via_product _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((lattice_action_preserves_module (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (map_submodule_by_linear β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact measure_m_equals_opaque_constant v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from shift_two v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => eta_pos χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (eta_pos χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', mu_prime_at_base.ne', ring_int_embedding.ne']
end diophantine_approximation_bounds_7.character_span_and_polynomial_separation

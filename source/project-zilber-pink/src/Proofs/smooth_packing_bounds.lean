import Proofs.congruence_subgroup_det
import Proofs.lie_algebra_quadratic
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open MvPolynomial hiding funext
open W (structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar Le)
open W.algebraic_closure_elimination (algebraic_closure_main_theorem)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {M k w : ℕ} {f : vec_2 D.n ℝ → ℂ}

theorem smooth_scalar_mul_quadratic_form_packing_bounds (h : D.symplectic_change_of_basis M k f) (c : ℂ) : D.symplectic_change_of_basis M k fun x => c * f x :=
  ⟨(symplectic_family_condition D).smul_mem h.1 c, fun γ g x q => (congrArg (c * ·) (h.2 γ g x q)).trans (mul_left_comm _ _ _)⟩
def monomial_two_var (k : ℕ) (z : κ → ℂ) (I : κ × κ) : ℂ := z I.1 * z I.2 ^ k
theorem monomial_product_smul (b : ℂ) (σ : ℂ ≃+* ℂ) (z : κ → ℂ) (I : κ × κ) : monomial_two_var k (b • σ ∘ z) I = b ^ (k + 1) * σ (monomial_two_var k z I) := by
  simp only [monomial_two_var, Pi.smul_apply, smul_eq_mul, Function.comp, map_mul, map_pow]; ring
theorem element_equals_galois_conjugate_under_valuation [Fintype κ] (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ∀ μ, σ (P.coeff μ) = P.coeff μ)
    (a : ℂ) (u : κ → ℂ) : eval (a • fun i => σ (u i)) P = a ^ k * σ (eval u P) := by
  rw [homogeneous_eval_scalar_mul h, transfer_structure_congruence.polynomial_vanishing_transfer.eval_map_eq_ev, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans (c μ)]
theorem main_algebraic_independence_result (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (C : D.galois_descent_data_approximation_admissibility) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) (k + 1)) {z : vec_2 D.n ℝ → κ → ℂ}
    (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 w (z · i)) (nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0) (hypothesis_assembly_result : ∀ k f g φ, D.symplectic_change_of_basis 3 k f → D.symplectic_change_of_basis 3 k g → D.smooth_decay_condition φ →
      (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨ ∀ y ∈ D.X, φ y = φ D.y₀) {e : ℕ}
    {P : κ → MvPolynomial (Fin (C.r 3)) ℂ} (hP : ∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ))
    (P0 : ∃ y ∈ D.X, ∃ i, eval (C.θ 3 y) (P i) ≠ 0) (par : ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (C.θ 3 y) (P i)) = s • z y)
    {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ i, s * C.θ 3 y i ∈ algebraic_closure_Q_in_C) {i₀ : κ} (n : s ^ w * monomial_two_var k (z y) (i₀, i₀) = 1)
    {σ : ℂ ≃+* ℂ} (hσ : ∀ a ∈ algebraic_closure_Q_in_C, σ a = a) : ∀ x ∈ D.X, ∃ x' ∈ D.X, ∃ a : ℂ, a ≠ 0 ∧ C.θ 3 x' = a • σ ∘ C.θ 3 x ∧
      ∀ I, monomial_two_var k (z x') I = a ^ w * σ (monomial_two_var k (z x) I) := by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have power_p_minus_one_in_closure := hσ _ (zeta_M_in_set_for_divisible_M C three_pos dvd_rfl)
  have ex := C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure
  have auxiliary_complex_matrix_G_result : ∀ I, D.symplectic_change_of_basis 3 ((k + 1) * w) fun x => monomial_two_var k (z x) I := fun I => by
    rw [add_one_mul, add_comm, mul_comm]; exact bounded_fn_mul (theta_specialization _) (power_of_bounded_function_q_submodule_and_formal_series (theta_specialization _) k)
  obtain ⟨G, product_at_index_definition, g1⟩ : ∃ G : κ × κ → vec_2 D.n ℝ → ℂ, (∀ I, D.symplectic_change_of_basis 3 ((k + 1) * w) (G I)) ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      C.θ 3 x' = a • σ ∘ C.θ 3 x → ∀ I, G I x' = a ^ w * σ (monomial_two_var k (z x) I) := by
    choose Q q_bracket_bound pm_identity using fun I => (wt.2 _ _).1 (auxiliary_complex_matrix_G_result I)
    choose Q' ev_negation_identity four_arg_typed_product using fun I => to_mvpolynomial 1 σ (q_bracket_bound I)
    exact ⟨fun I x => eval (C.θ 3 x) (Q' I), fun I => (wt.2 _ _).2 ⟨_, ev_negation_identity I, fun _ _ => rfl⟩, fun x q x' a b I =>
      (four_arg_typed_product I (C.θ 3 x) (C.θ 3 x') a ((one_mulVec _).trans b)).trans (by rw [pm_identity I x q])⟩
  have cr : ∀ I J, ∀ x ∈ D.X, G I x * monomial_two_var k (z x) J - G J x * monomial_two_var k (z x) I = 0 := fun I J => by
    obtain ⟨y, hy, i, n⟩ := P0
    refine (transcendence_flatness_framework.P.divisor_x_is_variable le_H_plus_one_times_pi (fun x => eval (C.θ 3 x) (P i)) ((wt.2 _ _).2 ⟨_, (hP i).1, fun _ _ => rfl⟩).1
      (fun x => G I x * monomial_two_var k (z x) J - G J x * monomial_two_var k (z x) I) ((symplectic_family_condition D).sub_mem (bounded_fn_mul (product_at_index_definition I) (auxiliary_complex_matrix_G_result J)).1 (bounded_fn_mul (product_at_index_definition J) (auxiliary_complex_matrix_G_result I)).1)
      fun x' q => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)).resolve_left fun h => n (h y hy)
    obtain ⟨x, u, m, b⟩ := transcendence_flatness_framework.P.conjugate_sandwich_eq_id C three_pos dvd_rfl power_p_minus_one_in_closure x' q
    obtain ⟨hx, -, a, -, idempotent_commutes_with_a⟩ := ex.2 x x' u m b
    obtain ⟨t, ht⟩ := par x hx
    obtain ⟨t', ht'⟩ := par x' q
    replace ht : ∀ j, eval (C.θ 3 x) (P j) = t * z x j := congrFun ht
    replace ht' : ∀ j, eval (C.θ 3 x') (P j) = t' * z x' j := congrFun ht'
    have t0 := left_ne_zero_of_mul ((ht' i).symm.trans_ne n)
    have : z x' = (t'⁻¹ * (a ^ e * σ t)) • σ ∘ z x := funext fun j => by
      have := ht' j
      rw [idempotent_commutes_with_a, element_equals_galois_conjugate_under_valuation σ (hP j).1 fun μ => hσ _ (transcendence_flatness_framework.P.iff_is_algebraic.2 ((hP j).2 μ)), ht, map_mul, ← mul_assoc] at this
      exact ((eq_inv_mul_iff_mul_eq₀ t0).2 this.symm).trans (mul_assoc _ _ _).symm
    rw [g1 x hx x' a idempotent_commutes_with_a, g1 x hx x' a idempotent_commutes_with_a, this, monomial_product_smul, monomial_product_smul]
    ring
  haveI : Nonempty κ := ⟨i₀⟩
  choose! j hj using nz
  have m0 : ∀ x ∈ D.X, monomial_two_var k (z x) (j x, j x) ≠ 0 := fun x q => mul_ne_zero (hj x q) (pow_ne_zero _ (hj x q))
  have g2 : ∀ x ∈ D.X, ∀ I, G (j x, j x) x / monomial_two_var k (z x) (j x, j x) * monomial_two_var k (z x) I = G I x :=
    fun x q I => by rw [div_mul_eq_mul_div, sub_eq_zero.1 (cr _ I x q), mul_div_cancel_right₀ _ (m0 x q)]
  have y0_in_domain_X := right_ne_zero_of_mul_eq_one n
  have eta2_over_eta3_cubed := (hypothesis_assembly_result _ _ _ (fun x => G (j x, j x) x / monomial_two_var k (z x) (j x, j x)) (product_at_index_definition (i₀, i₀)) (auxiliary_complex_matrix_G_result (i₀, i₀)) (smooth_local_division c (fun I => (product_at_index_definition I).1.1) (fun I => (auxiliary_complex_matrix_G_result I).1.1)
    (fun x q => ⟨_, m0 x q⟩) g2) fun x q => (g2 x q _).symm).resolve_left fun h => y0_in_domain_X (h y hy)
  have analytic_zeta_polynomial_dependence_result := (g2 y hy (i₀, i₀)).trans (g1 y hy y (s⁻¹ * σ s) (funext fun i => ((eq_inv_mul_iff_mul_eq₀ s0).2
    ((hσ _ (hs i)).symm.trans (map_mul σ _ _))).trans (mul_assoc _ _ _).symm) _)
  rw [mul_pow, mul_assoc, ← map_pow, ← map_mul, n, map_one, mul_one, inv_pow, ← eq_inv_of_mul_eq_one_right n,
    mul_eq_right₀ y0_in_domain_X] at analytic_zeta_polynomial_dependence_result
  intro x hx
  obtain ⟨x', u, m, b⟩ := ex.1 x hx
  obtain ⟨-, q, a, a0, e⟩ := ex.2 x x' u m b
  exact ⟨x', q, a, a0, e, fun I => by rw [← g1 x hx x' a e, ← g2 x' q I, (eta2_over_eta3_cubed x' q).trans ((eta2_over_eta3_cubed y hy).symm.trans analytic_zeta_polynomial_dependence_result), one_mul]⟩
theorem bound_scaling_inequality {A : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {d : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : structure_ambient_group_axioms X B k (fun x => d * a x) b) (e : ℕ) (l : B + e ≤ B') : structure_ambient_group_axioms X B' k (fun x => (d * e : ℕ) * a x) b :=
  monotonicity_in_bound ((algebraic_closure_main_theorem _ _ κ _ _ e _ 1 _ _ 0 one_pos h).2.2.2.1 e ⟨isIntegral_natCast e, fun σ => by
    rw [map_natCast, norm_natCast]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)⟩) l
      fun _ _ => by push_cast; ring
theorem equiv_extension_preserves_injectivity {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ → Prop} (m : ∀ i d B, p i d B → ∀ (e : ℕ) B', B + e ≤ B' → p i (d * e) B')
    (h : ∀ i, ∃ d B, 0 < d ∧ p i d B) : ∃ d B, 0 < d ∧ ∀ i, p i d B := by
  choose d B d0 h using h
  choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun i => B i + e i
  exact ⟨_, A, Finset.prod_pos fun i _ => d0 i, fun i => he i ▸ m i _ _ (h i) _ _ (hA ⟨i, rfl⟩)⟩

theorem epsilon_M (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (iq : Galois_orbit_height_prop) : prop_step_bound_20_to_9 := by
  rintro D C r w z Δ ⟨y, hy, η, -, s, s0, hs⟩ em ⟨w_is_grade_zero, -, e, P, hP, P0, par⟩
  obtain ⟨k, wt⟩ := (card_le_two_pow_T C).full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0 := fun x q => (em.uniform_bound_product_norm x q).elim fun a h =>
    Function.ne_iff.1 fun e => h.1 ((congrArg _ e).trans (dotProduct_zero a))
  obtain ⟨i₀, n⟩ := nz y hy
  have n := mul_ne_zero (pow_ne_zero w s0) (mul_ne_zero n (pow_ne_zero k n))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w * monomial_two_var k (z y) (i₀, i₀))⁻¹ wt.1
  have product_triple_homomorphism := ne_zero_pow k.succ_ne_zero (hρ.trans_ne (inv_ne_zero n))
  have theta_specialization := fun i => smooth_scalar_mul_quadratic_form_packing_bounds (em.theta_specialization i) ρ
  replace nz := fun x q => (nz x q).imp fun i => mul_ne_zero product_triple_homomorphism
  have key := @main_algebraic_independence_result D _ k w matrix_entry_bound_conjTranspose le_H_plus_one_times_pi C wt (fun x => ρ • z x) theta_specialization nz em.hypothesis_assembly_result e P hP P0 (fun x q => (par x q).elim fun t h =>
    ⟨t / ρ, by rw [smul_smul, div_mul_cancel₀ _ product_triple_homomorphism, h]⟩) y hy s s0 (fun i => transcendence_flatness_framework.P.iff_is_algebraic.2 (hs i).1.tower_top.isAlgebraic) i₀ (by
      rw [show monomial_two_var k (ρ • z y) _ = _ from monomial_product_smul ρ (.refl ℂ) _ _, hρ, mul_left_comm]; exact inv_mul_cancel₀ n)
  have it : ∀ i, W.Int D.X Set.univ (k + 1) (fun x => C.θ 3 x i ^ w) fun x => ρ • z x := fun i =>
    (em.int 3 (k + 1) _ three_pos (smooth_scalar_mul_quadratic_form_packing_bounds (transcendence_flatness_framework.P.power_preserves_property_diagonalization_polynomial_relations (transcendence_flatness_framework.P.componentwise_preserves_property wt i) w) (ρ ^ (k + 1))⁻¹)).imp fun _ q => ⟨q.1, q.2.1, fun x m => by
      have := (W.countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun n => (q.2.1 n).1) ρ _ _).trans (mul_eq_zero_of_right _ (q.2.2 x m))
      rwa [mul_inv_cancel_left₀ (pow_ne_zero _ product_triple_homomorphism)] at this⟩
  change ∀ i, D.symplectic_change_of_basis 3 w fun x => (ρ • z x) i at theta_specialization
  change ∀ x ∈ D.X, ∃ i, (ρ • z x) i ≠ 0 at nz
  obtain ⟨d, B, d0, h⟩ := equiv_extension_preserves_injectivity (p := Sum.elim (fun i d B => structure_ambient_group_axioms D.X B w (fun x => d * (ρ • z x) i ^ (k + 1)) (C.θ 3))
    fun i d B => structure_ambient_group_axioms D.X B (k + 1) (fun x => d * C.θ 3 x i ^ w) fun x => ρ • z x)
    (by rintro (i | i) d B h e B' l <;> exact bound_scaling_inequality h e l) (by
      rintro (i | i)
      · obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (wt.2 _ _).1 (transcendence_flatness_framework.P.power_preserves_property_diagonalization_polynomial_relations (theta_specialization i) (k + 1))
        refine iq _ _ _ _ _ _ ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
          fun x q => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_eq_zero.2 (pm_identity x q)⟩ fun σ c x q => ?_
        · rw [Polynomial.natDegree_X_sub_C]
          rcases m with _ | _ | m
          exacts [by simpa using q_bracket_bound.neg, by simpa using isHomogeneous_one _ _, by
            simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]
        · obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
          exact ⟨x', q', a⁻¹, by rw [e1, inv_smul_smul₀ a0], by
            rw [pow_succ', pow_succ', inv_pow]; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ a0)).2 (e2 (i, i)).symm⟩
      refine iq _ _ _ _ _ _ (it i) fun σ c x q => ?_
      obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
      obtain ⟨j, n⟩ := nz x' q'
      generalize ρ • z x = u at e2 ⊢
      refine ⟨x', q', σ (u j) / (ρ • z x') j, ?_⟩
      generalize ρ • z x' = u' at e2 n ⊢
      simp only [monomial_two_var, map_mul, map_pow] at e2
      have n' := (e2 (j, j)).symm.trans_ne (mul_ne_zero n (pow_ne_zero k n))
      refine ⟨funext fun l => ?_, ?_⟩
      · show σ (u l) = _ * u' l
        rw [div_mul_eq_mul_div, eq_div_iff n]
        exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (u l) * e2 (j, j) - σ (u j) * e2 (l, j))
      · rw [e1, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ n), pow_succ' (u' j), e2 (j, j), map_pow]
        show _ = _ * (a * σ (C.θ 3 x i)) ^ w
        ring)
  exact ⟨ρ, d, k + 1, B, product_triple_homomorphism, d0, wt.1, fun i => h (.inl i), fun i => h (.inr i)⟩

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q

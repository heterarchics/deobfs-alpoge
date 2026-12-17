import Proofs.homogeneous_ideal_approximation
import Proofs.nonvanishing_integrability
import Proofs.torsion_lift_propagation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
open almost_complex_lattice_automorphic Matrix MvPolynomial almost_complex_lattice_automorphic.W almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density almost_complex_lattice_automorphic.smoothness_elimination_density.A almost_complex_lattice_automorphic.smoothness_elimination_density.K Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

theorem p_in_unit_ball_from_condition {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : vanishing_on_ideal X s p) : p ∈ polynomial_closure X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (scaled_power_adjoin_integral.scaling (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} {σ : Type} [Fintype σ] {u : vec_2 D.n ℝ → σ → ℂ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}
theorem extend_v_to_sum_type (w_is_grade_zero : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} {k : ℕ} (h_fintype : ∀ i, D.symplectic_change_of_basis M (k * 1) (θ · i)) {v : σ → ℂ} (boolean_component_weight : v ∈ polynomial_closure D.X 1 u) :
    ∃ v' ∈ polynomial_closure D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => boolean_component_weight F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine homogeneity_natural hT w_is_grade_zero ?_
      rw [← map_pow (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X _ _)]
      refine special_set_implies_condition (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := power_of_bounded_function_q_submodule_and_formal_series (h_fintype i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l w_is_grade_zero
    have := cayley_transform_equation.1 hF _ ⟨y, hy, l, rfl⟩
    rw [aeval_evaluation_formula] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem g_S_bound (c : local_chart_structure_nonvanishing_interpolation D β cd) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) {r' : ℕ} {θ : vec_2 D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (w_is_grade_zero : 0 < w) (theta_specialization : ∀ o, D.symplectic_change_of_basis M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    polynomial_closure D.X 1 u ⊆ closure (differential_matrix_data D.X 1 u) := by
  classical
  intro v boolean_component_weight
  obtain ⟨k, kappa_injective, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  have h_fintype : ∀ i, D.symplectic_change_of_basis M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : smoothness_elimination_density.K.automorphic_data_structure_automorphic_equivariance_bounds M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ theta_specialization o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : vec_2 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.affine_set (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.theta_specialization _
    · rw [mul_comm]; exact h_fintype _
  obtain ⟨v', v1, v2⟩ := extend_v_to_sum_type w_is_grade_zero it h_fintype boolean_component_weight
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨T, t1, t2⟩ := b.model.Z_F_family _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  have h1 := bounded_of_succ _ _ (RingHom.ker_isPrime (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cayley_transform_equation.1 h _ ⟨_, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cayley_transform_equation.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact nonvanishing_component_inl S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cayley_transform_equation.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem eval_at_o : main_theorem_hypotheses_conjunction_approximation_hypotheses_valuation_definitions := fun bs bounded_of_succ commutator_x f1 D M w κ _ s M0 d3 w_is_grade_zero ⟨theta_specialization, good_dim⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := ex commutator_x hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, kappa_injective, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := good_dim k _ (mul_one k ▸ power_of_bounded_function_q_submodule_and_formal_series ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow kappa_injective.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 w_is_grade_zero (fun _ => theta_specialization _) fun k f h => (good_dim k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 choice_q_H_pi_bound
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K matrix_right_inverse matrix_left_inverse unit_shift_lemma hp e0 => ?_⟩
  have matrix_entry_bound_conjTranspose : ContinuousOn s K := (continuousOn_pi.2 fun i => c.matrix_content (theta_specialization i).1.1).mono matrix_right_inverse
  obtain ⟨δ, δ0, hδ⟩ := matrix_left_inverse.exists_forall_le' matrix_entry_bound_conjTranspose.norm fun k hk => norm_pos_iff.2 (nz k (matrix_right_inverse hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (matrix_left_inverse.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (matrix_entry_bound_conjTranspose.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ jet_universe_contains_special_set (D.tag_of M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (unit_shift_lemma y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (multiplicative_action_instance γ x) = D.twisted_determinant (γ.1.map Int.cast) x ^ w • s x from funext fun o => (theta_specialization o).2 γ hγ x (matrix_right_inverse hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        g_S_bound c bounded_of_succ b w_is_grade_zero theta_specialization (fun k f h => choice_q_H_pi_bound _ _ k f (descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family M0 d3) (descent_approximation_framework.filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation.2 h)) (nz _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) (p_in_unit_ball_from_condition hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties

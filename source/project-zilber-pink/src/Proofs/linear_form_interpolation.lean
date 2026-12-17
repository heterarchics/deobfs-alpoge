import Proofs.open_embedding_covering
import Proofs.poly_bounded_nonvanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.K
open Matrix MvPolynomial W W.weighted_homogeneous_constructions A Filter Topology

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ Y : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : vec_2 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (derivation_as_end D + 1) → Fin r → ℂ}
def height_inv_real_le_two (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev sc_from_ack_two (z : vec_2 D.n ℝ → Fin r → ℂ) (A : Fin (derivation_as_end D + 1) → Fin r → ℂ) (x : vec_2 D.n ℝ) (j : Fin (derivation_as_end D + 1)) : ℂ := ∑ i, A j i * z x i
def symmetric_matrix_def (z : vec_2 D.n ℝ → Fin r → ℂ) (A : Fin (derivation_as_end D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (sc_from_ack_two z A)
theorem eval_comp_matrix_hom (a : Fin r → ℂ) (v : σ → ℂ) : eval v (height_inv_real_le_two ι a) = ∑ i, a i * v (ι i) := by
  simp [height_inv_real_le_two]
theorem linear_form_is_homogeneous_nonvanishing_interpolation (ι : Fin r → σ) (a : Fin r → ℂ) : (height_inv_real_le_two ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem automorphic_data_structure_automorphic_equivariance_bounds.x (S : automorphic_data_structure_automorphic_equivariance_bounds M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem automorphic_data_structure_automorphic_equivariance_bounds.height_inv_real_le_two (S : automorphic_data_structure_automorphic_equivariance_bounds M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (height_inv_real_le_two ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem frobenius_lift_one (E : embedding_data_automorphic_transfer_framework D M w z Δ) : automorphic_data_structure_automorphic_equivariance_bounds M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.theta_specialization i, fun _ => rfl, fun _ _ => rfl⟩
theorem linear_map_component_symplectic_property (E : embedding_data_automorphic_transfer_framework D M w z Δ) (A : Fin (derivation_as_end D + 1) → Fin r → ℂ) (j : Fin (derivation_as_end D + 1)) : D.symplectic_change_of_basis M w (sc_from_ack_two z A · j) := by
  exact bounded_fn_sum _ fun i _ => bounded_fn_smul _ (E.theta_specialization i)
theorem composed_map_symplectic_at_scaled_weight (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (hβ : cartan_matrix_condition D β) (A : Fin (derivation_as_end D + 1) → Fin r → ℂ) :
    D.symplectic_change_of_basis M (w * (derivation_as_end D + 1) + 1) (taylor_determinant D β (sc_from_ack_two z A)) := by
  exact (pr D M w _ (sc_from_ack_two z A) β id E.pos.2.1 E.pos.2.2.1 (linear_map_component_symplectic_property E A) hβ).1
theorem subalgebra_containment {M' : ℕ} (E : embedding_data_automorphic_transfer_framework D M w z Δ) (M0 : 0 < M') (S : automorphic_data_structure_automorphic_equivariance_bounds M' w z wt u ι) (h : symmetric_matrix_def z A) (T : Subalgebra ℂ (PerfectoidData D.X wt u))
    (hT : compatible_subring_structure T) (hs : ∀ j, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X wt u (height_inv_real_le_two ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => special_set_implies_condition (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    special_set_implies_condition (a := 1) (k := 1) (fun j => S.height_inv_real_le_two (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.theta_specialization o)
  · simpa only [eval_X, S.eq, eval_comp_matrix_hom] using h i
variable (c : local_chart_structure_nonvanishing_interpolation D β cd) (E : embedding_data_automorphic_transfer_framework D M w z Δ)
include c E
theorem local_chart_structure_nonvanishing_interpolation.base_case_zero_index {M' : ℕ} (S : automorphic_data_structure_automorphic_equivariance_bounds M' w z wt u ι) (hd : filtered_ring_structure_witt_verschiebung_filtration D.X wt u (derivation_as_end D) Y)
    (h : ∀ T, compatible_subring_structure T → (∀ j, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X wt u (height_inv_real_le_two ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (derivation_as_end D + 1) ^ derivation_as_end D, ∃ H, monic_weighted_homogeneous_structure k n H ∧
      (∀ F, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X wt u (aeval (fun o : Option _ => o.elim f fun j => height_inv_real_le_two ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (option_degree_weight k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (sc_from_ack_two z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ polynomial_closure D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.affine_set S.theta_specialization
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β c.bs _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  have hg : ∀ o : Option (Fin (derivation_as_end D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => height_inv_real_le_two ι (A j)) (option_degree_weight k o) := fun o => by
    cases o
    exacts [hf, S.height_inv_real_le_two _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := smoothness_elimination_density.A.base_case_zero_index hd _ ((alg_indep_iff_poly_vanishes fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.lift_equiv (fun j => (E.theta_specialization (J j)).1.1) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V left_kernel_of_one_minus_eps)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, weighted_homogeneous_kernel_iff_vanishes_on_u (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (aeval_evaluation_formula _ _ F).symm)
    cases o <;> simp only [Option.elim, eval_comp_matrix_hom, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (eval_comp_matrix_hom _ _).symm.trans (v2 (some j))⟩
theorem local_chart_structure_nonvanishing_interpolation.proper_subgroup_existence (h : ∀ T, compatible_subring_structure T → (∀ j, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (height_inv_real_le_two id (A j)) ∈ T) → ∀ x, x ∈ T) : symmetric_matrix_def z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.base_case_zero_index E (frobenius_lift_one E) (degree_2 E E.pos.2.1 E.pos.2.2.2.1 (frobenius_lift_one E).theta_specialization le_rfl) h ((frobenius_lift_one E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem local_chart_structure_nonvanishing_interpolation.interpolation_exists : ∃ A, symmetric_matrix_def z A := by
  have := c.affine_set (frobenius_lift_one E).theta_specialization
  have e : ∀ (N : Fin (derivation_as_end D + 1) → Fin r → ℤ) j, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (height_inv_real_le_two id fun i => N j i) = p_lifts_to_ring N (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (X i)) j :=
    fun N j => by simp [height_inv_real_le_two, p_lifts_to_ring]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (derivation_as_end D + 1)) (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f (degree_2 E E.pos.2.1 E.pos.2.2.2.1 (frobenius_lift_one E).theta_specialization le_rfl) 1
      (fun o => o.elim (X i) fun j => height_inv_real_le_two id fun i => N j i) fun o => by
        cases o
        exacts [(frobenius_lift_one E).x i, (frobenius_lift_one E).height_inv_real_le_two _]
    rw [show (fun o : Option (Fin (derivation_as_end D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, f_i_nonzero, f1, by simpa only [e] using alg_hom_aeval_option_commute _ (height_ratio_of_proportional.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.proper_subgroup_existence E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem local_chart_structure_nonvanishing_interpolation.nonvanishing_polynomial_existence_nonvanishing_interpolation (hY : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ Y) (h : symmetric_matrix_def z A) : ∃ q : MvPolynomial (Fin (derivation_as_end D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (derivation_as_end D + 1) ^ derivation_as_end D) + 1 + 1) ^ derivation_as_end D * 1 ∧
      ∀ A' : Fin (derivation_as_end D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → symmetric_matrix_def z A' := by
  have := c.affine_set (frobenius_lift_one E).theta_specialization
  have hd := degree_2 E E.pos.2.1 E.pos.2.2.2.1 (frobenius_lift_one E).theta_specialization hY
  have h1 : ∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (X i) ^ (Y * (derivation_as_end D + 1) ^ derivation_as_end D) ∈ Ideal.span (Set.range fun j => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (height_inv_real_le_two id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.base_case_zero_index E (frobenius_lift_one E) hd (subalgebra_containment E E.pos.2.1 (frobenius_lift_one E) h) ((frobenius_lift_one E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.nat_poly_bound_growth_bound_predicates one_pos _ _ (alg_hom_aeval_option_commute _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (derivation_as_end D + 1) ^ derivation_as_end D = n at h1
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := cocycle_ray_open hd (fun a j => height_inv_real_le_two id (a.curry j)) (fun _ => 1) (fun _ _ => (frobenius_lift_one E).height_inv_real_le_two _) 1 (fun y _ j =>
    ⟨height_inv_real_le_two (Prod.mk j) (z y), (linear_form_is_homogeneous_nonvanishing_interpolation _ _).totalDegree_le, fun a => by simp [eval_comp_matrix_hom, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (adic_cover_finite_subcover _ n _ h1 (by simp))
  exact ⟨q, q_bracket_bound, pm_identity, fun A' h' => c.proper_subgroup_existence E (finite_dim_intermediate_field (g := fun j => height_inv_real_le_two id (A' j)) (fun _ => (frobenius_lift_one E).height_inv_real_le_two _) (r * n) (ev_negation_identity A'.uncurry h'))⟩
theorem local_chart_structure_nonvanishing_interpolation.exists_extension_with_orthogonal_complement (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (derivation_as_end D) → Fin r → ℂ,
    symmetric_matrix_def z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.affine_set (frobenius_lift_one E).theta_specialization
  obtain ⟨A, hA⟩ := c.interpolation_exists E
  have h0 := subalgebra_containment E E.pos.2.1 (frobenius_lift_one E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.base_case_zero_index E (frobenius_lift_one E) (degree_2 E E.pos.2.1 E.pos.2.2.2.1 (frobenius_lift_one E).theta_specialization le_rfl) h0 ((frobenius_lift_one E).height_inv_real_le_two a)
  obtain ⟨p, -, hp⟩ := scaled_product_sum _ (mul_ne_zero (X_ne_zero 0) (optionEquivLeft_coeff_zero_nonzero
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (weighted_homogeneous_kernel_iff_vanishes_on_u ((frobenius_lift_one E).height_inv_real_le_two a)).1 e y hy
      rw [eval_comp_matrix_hom] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, eval_optionEquivLeft_coeff_zero] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] PerfectoidData D.X 1 z := Fintype.linearCombination ℂ fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (X i)
  have hL : ∀ a, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (height_inv_real_le_two id a) = L a := fun a => by simp [height_inv_real_le_two, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show option_degree_weight 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.proper_subgroup_existence E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine one_2 h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have reduction_coordinate_height_dichotomy := scaled_power_adjoin_integral.linear_bound_by_E (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X 1 z (o.elim (height_inv_real_le_two id a) fun j => height_inv_real_le_two id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at reduction_coordinate_height_dichotomy
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) reduction_coordinate_height_dichotomy
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => integrally_closed_scalar_div T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem local_chart_structure_nonvanishing_interpolation.exists_matrix_with_nonvanishing_diagonal (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (sd : dense_nondegenerate_coefficients_smoothness_elimination_density_2) (hy : y ∈ D.X) : ∃ A, symmetric_matrix_def z A ∧ sc_from_ack_two z A y = Fin.cons 1 0 ∧ asymptotic_decay_condition M z 1 (sc_from_ack_two z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (derivation_as_end D), sc_from_ack_two z A x j.succ = 0) → sc_from_ack_two z A x 0 ≠ 0 → taylor_determinant D β (sc_from_ack_two z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ asymptotic_decay_condition M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.uniform_bound_product_norm y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, matrix_right_inverse, matrix_left_inverse, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact unit_shift_lemma x hx
  have int_to_rat_matrix_ring_hom := fun i => (E.theta_specialization i).1.1
  let B : (Fin (derivation_as_end D) → Fin r → ℂ) → Fin (derivation_as_end D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : vec_2 D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (derivation_as_end D)), sc_from_ack_two z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h_cell_distance_bound : ∀ i, D.smooth_decay_condition (ζ · i) := fun i => (theta_submodule D).sub_mem (int_to_rat_matrix_ring_hom i) ((theta_submodule D).mul_mem (linear_map_component_symplectic_property E (B 0) 0).1.1 ((theta_submodule D).algebraMap_mem _))
  have zeta_vanishes : ζ y = 0 := by simp [ζ, ha]
  have proj_second_component : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (derivation_as_end D), sc_from_ack_two z (B l) x j.succ = 0) → sc_from_ack_two z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (scaled_y0 D β v)) (cd x) ξ = 0 → ξ = 0) → taylor_determinant D β (sc_from_ack_two z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (nonvanishing_iff_trivial_solution _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.directional_deriv_linear_combination h_cell_distance_bound _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.fderiv_composition_formula h_cell_distance_bound hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have shift_le_out : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.exists_extension_with_orthogonal_complement E hy a ha
  obtain ⟨q, q_bracket_bound, -, pm_identity⟩ := c.nonvanishing_polynomial_existence_nonvanishing_interpolation E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, taylor_determinant D β (sc_from_ack_two z (B l)) y ≠ 0 := by
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (scaled_y0 D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((nonvanishing_iff_trivial_solution _ _).1 left_kernel_of_one_minus_eps (-∑ i, prime_span_is_prime D (β i) (sc_from_ack_two z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.fderiv_composition_formula h_cell_distance_bound hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, prime_span_is_prime D (β i) (ζ · (J j)) y = prime_span_is_prime D (β i) (z · (J j)) y - prime_span_is_prime D (β i) (sc_from_ack_two z (B 0) · 0) y * z y (J j) := fun i =>
          (c.over_preserves_membership (h_cell_distance_bound _) hy i).unique ((c.over_preserves_membership (int_to_rat_matrix_ring_hom _) hy i).sub ((c.over_preserves_membership (linear_map_component_symplectic_property E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, proj_second_component _ y hy (fun j => (e1 _ y j).trans (by simp [zeta_vanishes])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => taylor_determinant D β (sc_from_ack_two z (B l)) y := by
    simp only [c.determinant_expansion_of_linear_combination int_to_rat_matrix_ring_hom _ hy]
    fun_prop
  obtain ⟨l, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := (sd _ _ _ (fun v => ζ (scaled_y0 D β v)) c.op (differentiableOn_pi.2 fun i => c.jet_implies.1 (h_cell_distance_bound i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 q_bracket_bound h1)
  refine ⟨B l, pm_identity _ choice_q_H_pi_bound, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [zeta_vanishes])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(composed_map_symplectic_at_scaled_weight pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.twisted_determinant E hγ).1 y hy))) m_divisible_by_three
  · refine proj_second_component l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end almost_complex_lattice_automorphic.smoothness_elimination_density.K

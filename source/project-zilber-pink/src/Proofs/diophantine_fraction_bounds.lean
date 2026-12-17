import Proofs.approximation_data_valuation
import Proofs.integral_element_ackermann
import Proofs.fraction_ring_rationalization
import Proofs.automorphic_equivariance
import Proofs.nonvanishing_integrability
import Proofs.algebraic_independence_zero_locus
import Proofs.torsion_lift_propagation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial Matrix almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density.A almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P Filter Topology
open W (Int is_good_basis derivation_as_end)
open matrix_determinant_diophantine_approximation.U (finite_module_rationalization eval_rename_weight_one)
theorem zero_set_degree_bound_degree_bounds_and_linear_dependence : schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework := by
  intro e Δ A κ _ Y z V divisor_x_is_variable hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (PerfectoidData Y 1 z) := weighted_eval_range_is_domain divisor_x_is_variable (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.seminorm_structure.existence_of_approximation_integral_element_scaling_ackermann (Y := Y) (z := z) hd
  refine vanishing_iff_on_variety.1 ((weighted_homogeneous_kernel_iff_vanishes_on_u hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.box_sum_over_finite_set (linear_map_lift a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, monomial_to_poly, dvd_map⟩ := base_case_zero_index hd _ ((alg_indep_iff_poly_vanishes (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (linear_form_is_homogeneous_one_algebraic_dependence_evaluation _)).2 (by
    simp only [eval_linear_form_eq_linear_form_eval]; exact ind)) 1 (L (rho_of_Dw a b)) (fun o => by rw [option_tau_card_one]; exact linear_form_is_homogeneous_one_algebraic_dependence_evaluation _ o) nn
  have hH := aeval_preserves_homogeneity_algebraic_dependence_evaluation (rho_of_Dw a b) (show H.IsHomogeneous n by simpa only [option_tau_card_one, mul_one, IsHomogeneous] using monomial_to_poly.hom)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := up (L (rho_of_Dw a b)) (fun T t s => nn T t fun j => s (some j)) (linear_map_lift (rho_of_Dw a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (dvd_map F).1 hF
    rw [map_mul, ← aeval_linear_form_commutes, hx n n1 _ hH ((weighted_homogeneous_kernel_iff_vanishes_on_u hH).1 ((dvd_map H).2 dvd_rfl)), zero_mul]
  simp only [eval_linear_form_eq_linear_form_eval] at w_of_WEx_identity
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨w_of_EE_identity, funext fun j => w_of_WEx_identity (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (w_of_WEx_identity none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem none_variable_rationalization {u : A → Option κ → ℂ} [IsDomain (PerfectoidData Y (option_degree_weight k) u)] (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some R) ≠ 0 → ∃ x ∈ differential_matrix_data Y (option_degree_weight k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ polynomial_closure Y (option_degree_weight k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some Q) ≠ 0 ∧
        approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X none) * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some Q) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u := ⟨_, rfl⟩
  have trace_zero_sl2_subalgebra : Function.Surjective Φ.toRingHom := hΦ ▸ weighted_eval_alg_hom_surjective
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ differential_matrix_data Y (option_degree_weight k) u, eval x P = 0 := fun P => hΦ ▸ cayley_transform_equation
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (PerfectoidData Y (option_degree_weight k) u) := ⟨integrally_closed_implies_integral _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (PerfectoidData Y (option_degree_weight k) u) := .of_surjective Φ trace_zero_sl2_subalgebra
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (PerfectoidData Y (option_degree_weight k) u)
  haveI : Module.Finite S (PerfectoidData Y (option_degree_weight k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, height_zero_real, H⟩ := finite_module_rationalization S (PerfectoidData Y (option_degree_weight k) u)
  obtain ⟨x, x1, c0_prime_bound, relation_B_unique⟩ := pt R (by rw [← hΦ]; exact fun z => height_zero_real (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PerfectoidData Y (option_degree_weight k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective trace_zero_sl2_subalgebra
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne c0_prime_bound) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have g_inverse_lipschitz : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := relation_B_unique (fun o => ψ' (Φ (X o))) (fun P z => by rw [← g_inverse_lipschitz, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (trace_zero_sl2_subalgebra.forall.2 fun P => (g_inverse_lipschitz P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem coeff_is_integral {u : A → Option κ → ℂ} [IsDomain (PerfectoidData Y (option_degree_weight k) u)] (all : ∀ T, compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight k) u (rename some R) ≠ 0 → ∃ x ∈ differential_matrix_data Y (option_degree_weight k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ polynomial_closure Y (option_degree_weight k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := none_variable_rationalization all pt
  have fin_n_vector := eval_rename_weight_one (Y := Y) (w := option_degree_weight k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, height_ratio_of_proportional, map_sub, map_mul, sub_eq_zero, fin_n_vector, fin_n_vector] at e
  rw [Ne, height_ratio_of_proportional, fin_n_vector] at q0
  obtain ⟨i, -, y, hy⟩ := exists_bounded_degree_nonzero_coeff Y 1 (u · ∘ some) Q q0
  rw [co_set_is_cone] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, aeval_homogeneous_X_substitution Y (option_degree_weight k) u (j := k) (isWeightedHomogeneous_X ℂ (option_degree_weight k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, co_set_is_cone, co_set_is_cone] at this
omit [Fintype κ] in
theorem algebra_map_factorization_diophantine_homogeneous_fraction_bounds {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (trace_zero_sl2_subalgebra : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, compatible_subring_structure T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (integrally_closed_implies_integral _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := trace_zero_sl2_subalgebra q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem matrix_vector_int_bound {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (aeval_linear_form_commutes _ _))).trans (two_pow_le_ack_three y m)
theorem norm_bound_from_int (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h
  obtain ⟨C, c⟩ := smoothness_elimination_density.V.bounded_on P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (two_pow_le_ack_three y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem cauchy_seq_rat_is_int {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine descent_approximation_framework.filtered_ring_approximation.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [homogeneous_eval_scalar_mul (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r j d δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {f g : vec_2 D.n ℝ → ℂ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}
variable (D M w z) in
structure diophantine_approximation_data_diophantine_homogeneous_fraction_bounds : Prop where
  m0 : 0 < M
  ad_J_is_idempotent_cubed : 3 ∣ M
  w_is_grade_zero : 0 < w
  theta_specialization : ∀ i, D.symplectic_change_of_basis M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  extract_witness_from_existential_bounded_field_degree_framework : ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (z x) (z x') → ∃ γ ∈ D.tag_of M, x' = multiplicative_action_instance γ x
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.ev (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.symplectic_change_of_basis M (w * j) fun y => eval (z y) P := by
  exact bounded_fn_weighted_homogeneous_eval (wt := 1) (by simpa using S.theta_specialization) h
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.witt_trunc_lift (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (hf : D.symplectic_change_of_basis M (w * j) f) : smoothness_elimination_density.K.automorphic_data_structure_automorphic_equivariance_bounds M w z (option_degree_weight j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.theta_specialization _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem nat_cast_le_pow_of_ge_two {a b : vec_2 D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.smooth_decay_condition g) (g_at_base : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, c0_prime_bound⟩ := g_at_base
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : vec_2 D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (smoothness_elimination_density.scaled_y0 D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => c0_prime_bound ?_
  rw [← (c.inv x x1).2]
  refine (c.analytic hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.matrix_map_subtype.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.lifted_char_poly_eval (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (reflection_fixes_v : descent_approximation_framework.holomorphic_division_lemma_descent_approximation_framework_2) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (h_lambda_decay : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.symplectic_change_of_basis M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := norm_bound_from_int h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev h_lambda_decay
  have cast_vec_int_to_rat : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.matrix_content (S.theta_specialization i).1.1).norm.pow d)
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := reflection_fixes_v _ _ _ _ c.op c.matrix_map_subtype.isPreconnected (c.jet_implies.1 a.1.1) (c.jet_implies.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((cast_vec_int_to_rat.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (nat_cast_le_pow_of_ge_two c (c.matrix_content a.1.1).norm (cast_vec_int_to_rat.mul (c.matrix_content b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using pm_identity _ (c.inv y m).1
  have ho : D.smooth_decay_condition fun y => q (cd y) := c.jet_implies.2 (q_bracket_bound.congr fun v m => by rw [(c.mem v m).2])
  have product_height : (fun y => q (cd y)) ∈ D.tempered_analytic_functions := by
    choose K k hk using fun i => (S.theta_specialization i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (nat_cast_le_pow_of_ge_two c (c.matrix_content ho).norm cast_vec_int_to_rat b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨product_height, fun γ m y x => ?_⟩, e⟩
  have property_N := matrix_determinant_diophantine_approximation.strong_group_action_data.gamma_in_level3_implies_L_property ((descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family S.m0 S.ad_J_is_idempotent_cubed).1 m)
  refine (div_eq_iff (pow_ne_zero _ (vector_x cn property_N x).1)).1 (sub_eq_zero.1 ((c.minimal_primes_degree_bound ((symplectic_family_condition D).sub_mem (((h_algebra_closure_prop D).2.2 γ (w * d) _ property_N).1 product_height) product_height).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have ring_int_embedding := (vector_x cn property_N x).1
  have e1 := e _ (group_action_preserves_subset property_N x)
  rw [show eval _ R = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ ring_int_embedding) e1)
omit c in
theorem ideal_membership_from_derivations {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (witt_trunc_lift : smoothness_elimination_density.K.automorphic_data_structure_automorphic_equivariance_bounds M w z (option_degree_weight j) u some) (w_is_grade_zero : 0 < w)
    (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f z) (h_fintype : ∀ i, D.symplectic_change_of_basis M k (θ · i)) (T) (t : compatible_subring_structure T)
    (s : ∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X (Sum.elim (fun o => w * option_degree_weight j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have scaled_card_term := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * option_degree_weight j o) fun _ : Fin r' => k)
  have x1 := fun i => scaled_card_term (.inl (some i))
  simp only [Sum.elim_inl, witt_trunc_lift.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine special_set_implies_condition (a := w) (k := option_degree_weight j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := scaled_card_term (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, witt_trunc_lift.eq]
      exact it _ _ (witt_trunc_lift.theta_specialization o)
  | inr i =>
    refine homogeneity_natural t w_is_grade_zero ?_
    rw [← map_pow (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X _ _)]
    refine special_set_implies_condition (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (scaled_card_term (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, witt_trunc_lift.eq]
      exact it _ _ (power_of_bounded_function_q_submodule_and_formal_series (h_fintype i) w)
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.identity_lift_in_equivalence_class (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (mul_e2_eq_self : divisibility_base_property) (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (witt_trunc_lift : smoothness_elimination_density.K.automorphic_data_structure_automorphic_equivariance_bounds M w z (option_degree_weight j) u some) : ∃ h i, (∃ x ∈ differential_matrix_data D.X (option_degree_weight j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ polynomial_closure D.X (option_degree_weight j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ differential_matrix_data D.X (option_degree_weight j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := mul_e2_eq_self D M S.m0 S.ad_J_is_idempotent_cubed
  obtain ⟨k, kappa_injective, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  have h_fintype : ∀ i, D.symplectic_change_of_basis M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.affine_set (k := 1) (wt := Sum.elim (fun o => w * option_degree_weight j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [witt_trunc_lift.theta_specialization _, h_fintype _]
  have al := ideal_membership_from_derivations witt_trunc_lift S.w_is_grade_zero it h_fintype
  obtain ⟨T, t1, t2⟩ := b.model.Z_F_family _ zero_mem_V
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ zero_mem_V)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ zero_mem_V)
  obtain ⟨h, q, h0, hq⟩ := algebra_map_factorization_diophantine_homogeneous_fraction_bounds (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X (Sum.elim (fun o => w * option_degree_weight j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) weighted_eval_alg_hom_surjective
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := cayley_transform_equation.1 e _ ⟨_, zero_mem_V, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, witt_trunc_lift.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [cayley_transform_equation] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (cayley_transform_equation.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * option_degree_weight j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.w_is_grade_zero
    have := cayley_transform_equation.1 hF _ ⟨y, hy, l, rfl⟩
    rw [aeval_evaluation_formula] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have g_inverse_lipschitz := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at g_inverse_lipschitz
  exact ⟨nonvanishing_component_inl witt_trunc_lift b.model (fun j f a => (hk j f).1 a) v1 g_inverse_lipschitz.1.1 (Function.ne_iff.2 ⟨i₀, g_inverse_lipschitz.1.2.1⟩) ⟨T, t1, g_inverse_lipschitz.1.2.2⟩, g_inverse_lipschitz.1.1⟩
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.existence_homogeneous_ratio_for_option_function (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (mul_e2_eq_self : divisibility_base_property) (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (witt_trunc_lift : smoothness_elimination_density.K.automorphic_data_structure_automorphic_equivariance_bounds M w z (option_degree_weight j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (witt_trunc_lift.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, c0_prime_bound⟩, hh⟩ := S.identity_lift_in_equivalence_class c mul_e2_eq_self it witt_trunc_lift
  have := c.affine_set witt_trunc_lift.theta_specialization
  refine coeff_is_integral (fun T t s => gen T fun o => special_set_implies_condition (a := 1) (k := option_degree_weight j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (option_degree_weight j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (option_degree_weight j) o)
    (by simpa only [eval_X, witt_trunc_lift.eq] using it _ _ (witt_trunc_lift.theta_specialization o)) t s) fun R height_zero_real => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ differential_matrix_data D.X (option_degree_weight j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← cayley_transform_equation, map_mul] at n
    exact mul_ne_zero height_zero_real (fun e => c0_prime_bound (by rw [← eval_rename]; exact cayley_transform_equation.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have bounded_height_and_index_main_implication := congrFun e
  simp only [Function.comp, witt_trunc_lift.one, witt_trunc_lift.eq, pow_one] at bounded_height_and_index_main_implication n1
  have shift_two := mul_ne_zero_iff.1 ((bounded_height_and_index_main_implication i₁).symm.trans_ne n1)
  have degree_triple := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero shift_two.1 degree_triple,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← bounded_height_and_index_main_implication, mul_div_cancel_left₀ _ degree_triple]⟩
  have nonzero_weight_existence_main_implication_chains_2 := bounded_height_and_index_main_implication i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.theta_specialization i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' shift_two.2] at nonzero_weight_existence_main_implication_chains_2
  exact funext fun o => by rw [show u _ o = _ * u y o from (witt_trunc_lift.theta_specialization o).2 γ a1 y m, ← nonzero_weight_existence_main_implication_chains_2, mul_pow, pow_mul, mul_assoc]
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.tower_existence_from_integrality (S : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z) (mul_e2_eq_self : divisibility_base_property) (it : ∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f z) (hf : D.symplectic_change_of_basis M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.existence_homogeneous_ratio_for_option_function c mul_e2_eq_self it (S.witt_trunc_lift hf)

end fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds

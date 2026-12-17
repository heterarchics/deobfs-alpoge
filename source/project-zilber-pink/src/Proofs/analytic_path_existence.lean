import Proofs.residue_existence_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.analytic_path_existence
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt almost_complex_lattice_automorphic.N.linear_combination_adjoint Metric MvPolynomial
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map projection_pair_data bezout_coprime_data linear_combination_of_evaluations Germ main_subspace_theorem_statement)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
variable {D : data_bundle_almost_complex_lattice_automorphic}

def approximation_data_structure_inner_product_convergence (V : Set (vec_2 D.n ℝ)) (p : vec_2 D.n ℝ) (v : sq_matrix D.n ℤ) : Prop := ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
  D.is_good_embedding_p_adic_galois_framework y ∧ matrix_quadratic_form_bounds.smooth_decay_condition (matrix_quadratic_form_bounds.matrix_eq_entrywise w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ matrix_quadratic_form_bounds.is_algebraically_dependent 1 (matrix_quadratic_form_bounds.matrix_eq_entrywise w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def good_element_structure_graded_factorization_step (V : Set (vec_2 D.n ℝ)) (T : ℝ) (p : vec_2 D.n ℝ) (v : sq_matrix D.n ℤ) : Prop :=
  p ∈ V ∧ D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def separable_element (a : D.cone_data_approximation_admissibility) (B : ℝ) (s : Set (vec_2 D.n ℝ)) : Set (vec_2 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.structure_morphism_data (a.cone_vector fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def scaled_y0 (g : sq_matrix D.n ℂ) (x : vec_2 D.n ℝ) : vec_2 D.n ℝ := Classical.epsilon fun y => is_fixed_point_condition D g x y
theorem y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem matrix_entry_bound_analytic_path_existence (a : D.cone_data_approximation_admissibility) {k M : ℕ} {v : sq_matrix D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.embed_right_real y = D.embed_right_real y * v.map (Int.cast : ℤ → ℂ) → ‖linear_combination_of_evaluations (localization_at_prime_derivation_existence_localization a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(localization_at_prime_derivation_existence_localization a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [ad_map_eq, ad_eq_linear_map, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [linear_combination_of_evaluations, Pi.single_apply] using this

variable (property_N : structural_axioms) {x₀ y₁ : vec_2 D.n ℝ} (h₀ : x₀ ∈ D.X)
include property_N h₀
theorem eq_scaled_up {g : sq_matrix D.n ℂ} (u : is_good_transform D g) (t : is_fixed_point_condition D g x₀ y₁) : scaled_y0 g x₀ = y₁ :=
  (((property_N D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => is_fixed_point_condition D g x₀ y) ⟨_, t⟩)
theorem monotone_sub {v : sq_matrix D.n ℤ} (h : D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.embed_right_real x₀ = D.embed_right_real x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((property_N D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [ad_map_eq]
  exact this

theorem perturbed_matrix (jet_universe_contains_special_set : spectral_data_statement) {g : ℂ → sq_matrix D.n ℂ} (analytic : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt 0) g) (component_x : ∀ s, is_good_transform D (g s)) (t : is_fixed_point_condition D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (scaled_y0 (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, is_fixed_point_condition D (g s) x₀ (scaled_y0 (g s) x₀) := by
  obtain ⟨Φ, phi_is_analytic, -, phi_equiv_frame⟩ := jet_universe_contains_special_set D _ y0_in_domain_X y₁ t.1
  have i := hi_expand (component_x 0)
  have h_gaussian_bound : AnalyticAt ℂ (F := bracket_structure D.n) (fun s => g s * h_lift_zmod (g 0)) 0 := (analytic.mul (matrix_entrywise_polynomial_growth_bound.const _)).analytic
  have T : Tendsto (fun s => g s * h_lift_zmod (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact h_gaussian_bound.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, is_fixed_point_condition D (g s) x₀ (scaled_y0 (g s) x₀) ∧ Φ (g s * h_lift_zmod (g 0)) = D.co D.y₀ (scaled_y0 (g s) x₀) :=
    (T.eventually (phi_equiv_frame _ univ_mem)).mono fun s e => by
      have u := unit_product (component_x s) (stability_inverse (component_x 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((property_N D).2.2 x₀ h₀).2.2.2 _ _ (component_x 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [eq_scaled_up property_N h₀ (component_x s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(phi_is_analytic.comp_of_eq h_gaussian_bound i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.cone_data_approximation_admissibility} {k M : ℕ} {ξ : Fin k → vec_2 D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (vec_2 D.n ℝ)}
include hξ
theorem coprimality_of_Z_up {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : is_fixed_point_condition D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : vec_2 D.n ℝ) :
    D.structure_morphism_data (a.cone_vector z) y₁ y ↔ is_fixed_point_condition D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [g_additive_in_gamma a ξ property_N]
  exact (((property_N D).2.2 x₀ h₀).2.2.2 _ _ (G_is_in_domain a property_N h₀ hξ p) t).2.1 _ _ (e2_satisfies_linear_combination_adjoint a property_N z)

theorem lift_zmod_equidistribution_approximation (jet_universe_contains_special_set : spectral_data_statement) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : sq_matrix D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : is_fixed_point_condition D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.good_matrix_predicate (of_entries d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : approximation_data_structure_inner_product_convergence V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := perturbed_matrix property_N h₀ jet_universe_contains_special_set (g := fun s => G a ξ (P M r (ζ s)))
    (G_measurable_or_analytic a ξ (P_preserves_subalgebra_membership M r (analytic_at_iff_subalgebra_membership.2 h2)).1 (P_preserves_subalgebra_membership M r (analytic_at_iff_subalgebra_membership.2 h2)).2) (fun s => G_is_in_domain a property_N h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := bounded_power_scalar_mul (bound_iterated.eventually_analyticAt.and (h1.eventually_analyticAt.and (k_leq_R_bound.and
    ((h2.continuousAt.eventually hQ).and (reduction_coordinate_height_dichotomy.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : scaled_y0 (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact eq_scaled_up property_N h₀ (G_is_in_domain a property_N h₀ hξ _) t
  refine ⟨fun t => scaled_y0 (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => of_entries (d (ρ * t)), ⟨jet_implies fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    jet_implies (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : scaled_y0 (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change of_entries (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem equiv_extension_pointwise_iff {v : sq_matrix D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : linear_combination_of_evaluations (localization_at_prime_derivation_existence_localization a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.cone_vector ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [exponential_linearity, map_smul, ad_eq_linear_map, map_smul, ← ad_eq_linear_map]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (commutator_map_inl_eval a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.cone_vector ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [P_additive_on_kernel M r ζ fun i => (commutator_map_inr_eval a v s i).symm.trans (congrFun h _), g_additive_in_gamma a ξ property_N, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (e2_satisfies_linear_combination_adjoint a property_N _).1, mul_assoc]

variable (jet_universe_contains_special_set : spectral_data_statement) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} (hV : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V) {η : ℝ}
  (eta_pos : 0 < η) {Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → κ → ℂ}
  (analytic : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (entropy_bound_m : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.structure_morphism_data (a.cone_vector z) x y →
    matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (Θ (fun j => matrix_quadratic_form_bounds.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include jet_universe_contains_special_set eta_pos in
theorem min_gap_nnreal {W : Set (vec_2 D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → vec_2 D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, is_fixed_point_condition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, phi_is_analytic, -, phi_equiv_frame⟩ := jet_universe_contains_special_set D _ y0_in_domain_X x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have det_and_pred : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (phi_is_analytic.comp_of_eq (G_analytic_at a ξ 0) (G_at_zero_vanishes a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, is_fixed_point_condition D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((G_tendsto_zero_to_one a ξ).comp i.continuousAt).eventually (phi_equiv_frame W hW)).mono fun u e => e (G_is_in_domain a property_N h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from G_at_zero_vanishes a ξ] at t
  rw [(((property_N D).2.2 x₀ h₀).2.2.2 _ _ one_is_in_domain (unit_one_diagonal h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (det_and_pred.eventually_analyticAt.and
    ((det_and_pred.continuousAt.eventually_mem (ball_mem_nhds _ eta_pos)).and ev))⟩

include jet_universe_contains_special_set hM hV eta_pos analytic entropy_bound_m
theorem p_adic_lift_bound : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (root_of_unity_map '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (root_of_unity_map ζ) = 0) := by
  obtain ⟨ψ, r₁, height_zero_real, hψ⟩ := min_gap_nnreal property_N h₀ hξ jet_universe_contains_special_set eta_pos (a := a) entropy_bound_m
  obtain ⟨n, Q, hQ⟩ := lt_def_2 hV
  clear entropy_bound_m hV jet_universe_contains_special_set
  refine ⟨min r₁ η, lt_min height_zero_real eta_pos, fun r height_zero_real r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => theta_log_map (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨q_bracket_bound, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, root_of_unity_map, sub_add_cancel]⟩
      rw [root_of_unity_map, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at q_bracket_bound hu
    have l := fun i => inverse_exp_shift_near_identity (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := analytic_at_iff_subalgebra_membership.2 analyticAt_id
    have e' : (fun i => theta_log_map (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => theta_log_map (q (Fin.natAdd a.m i))) q :=
      analytic_at_iff_subalgebra_membership.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      analytic_at_iff_subalgebra_membership.1 fun j => analyticAt_const.mul (c _)
    refine matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.analyticAt_eval_mv_polynomial _ q (analytic_at_iff_subalgebra_membership.2 ((analytic _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (bound_iterated.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans q_bracket_bound)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at k_leq_R_bound
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((coprimality_of_Z_up property_N h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * root_of_unity_map ζ (Fin.castAdd k j)) =
        fun j => matrix_quadratic_form_bounds.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [matrix_quadratic_form_bounds.ex, root_of_unity_map, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (galois_analytic_division_framework hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => theta_log_map (root_of_unity_map ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, root_of_unity_map, sub_add_cancel] using (inverse_exp_shift_near_identity (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem unit_avoidance_subset (h0 : main_subspace_theorem_statement) (sl : local_uniqueness_decomposition) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, nat_le_mul_bound ε (good_element_structure_graded_factorization_step V) (approximation_data_structure_inner_product_convergence V) (separable_element a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, is_fixed_point_condition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, is_fixed_point_condition D (G a ξ p) x₀ x → is_fixed_point_condition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, height_zero_real, hr⟩ := p_adic_lift_bound property_N h₀ hξ jet_universe_contains_special_set hM hV eta_pos analytic entropy_bound_m
  obtain ⟨r, height_zero_real, r1⟩ := exists_between (lt_min height_zero_real (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, solve_linear_system, zmod_two⟩ := hr r height_zero_real r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := commutator_uniform_bound a (k := k) M hM B
  clear hr entropy_bound_m analytic hV sl
  have component_x := G_is_in_domain a property_N h₀ hξ
  simp only [fun p => (inv_eq_right_inv (hi_expand (component_x p))).symm] at hR
  have iterate_f_bound : ∀ {ζ y} d, is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y → (projection_pair_data R d ζ ↔ D.good_matrix_predicate (of_entries d) y) := fun d t =>
    (hR d _).trans ((((property_N D).2.2 x₀ h₀).2.2.2 _ _ (component_x _) t).2.2 _).symm
  have hE : ∀ ζ, bezout_coprime_data F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (root_of_unity_map ζ) = 0 := fun ζ => by simp [bezout_coprime_data]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, is_fixed_point_condition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ (scaled_y0 (G a ξ (P M r ζ)) x₀) ∧
      ‖scaled_y0 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e height_zero_real r1.2.2.le ht).1 j).1, (Z_satisfies_relation hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e height_zero_real r1.2.2.le ht).1) (fun q hq => solve_linear_system q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 height_zero_real), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => scaled_y0 (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := map_P_is_surjective r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (coprimality_of_Z_up property_N h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := eq_scaled_up property_N h₀ (component_x _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have val_D_L : ∀ (v : sq_matrix D.n ℤ) ζ, projection_pair_data R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.good_matrix_predicate ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have real_inner_product_compatibility : ∀ {ζ y} (v : sq_matrix D.n ℤ), is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y →
      (projection_pair_data R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) y) := fun v => iterate_f_bound _
  have key : ∀ v : sq_matrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(localization_at_prime_derivation_existence_localization a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, linear_combination_of_evaluations (localization_at_prime_derivation_existence_localization a v) s = 0 → projection_pair_data R (fun e => (v e.1 e.2 : ℂ)) ζ → projection_pair_data R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', projection_pair_data R (fun e => (v e.1 e.2 : ℂ)) p → ‖linear_combination_of_evaluations (localization_at_prime_derivation_existence_localization a v) p‖ ≤ c * T := fun v b => by
    refine ⟨matrix_entry_bound_analytic_path_existence a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [val_D_L, equiv_extension_pointwise_iff property_N h₀ hξ hs ζ, ← val_D_L]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e height_zero_real r1.2.2.le ht).2.1 (box hM e height_zero_real r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (monotone_sub property_N w.1 ((real_inner_product_compatibility v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (scaled_y0 (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((zmod_two _ _ (box hM e height_zero_real r1.2.2.le ht).2.2.2 (Z_satisfies_relation hM e).2 w).1 (hS2 p hp).1),
        (real_inner_product_compatibility (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (map_P_is_continuous M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', lift_zmod_equidistribution_approximation property_N h₀ hξ jet_universe_contains_special_set
    (Q := fun d ζ => bezout_coprime_data F (fun i j => if i = j then 1 else 0) ζ ∧ projection_pair_data R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => map_P_is_injective r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((coprimality_of_Z_up property_N h₀ hξ w' _ x).1 ((coprimality_of_Z_up property_N h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(zmod_two _ _ (box hM e' height_zero_real r1.2.2.le ht).2.2.2 (Z_satisfies_relation hM e').2 w').2 ((hE ζ).1 q.1), (iterate_f_bound _ w').1 q.2⟩⟩) hG⟩

omit property_N h₀ jet_universe_contains_special_set hM hV eta_pos analytic entropy_bound_m
theorem floor_log_theta_inverse_over_f : main_theorem_18 := fun h0 _ property_N jet_universe_contains_special_set sl extract_witness_from_existential_bounded_field_degree_framework entropy_bound_m D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := extract_witness_from_existential_bounded_field_degree_framework D a
  obtain ⟨C, hC⟩ := a.annihilator_is_zero.1.induction_on (p := fun s => nat_le_mul_bound ε (good_element_structure_graded_factorization_step V) (approximation_data_structure_inner_product_convergence V) (separable_element a B s))
    (nat_le_mul_bound.integrable_zero_2 fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.add_union_x h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.add_union_x k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, eta_pos, Θ, analytic, m⟩ := entropy_bound_m D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := unit_avoidance_subset property_N (a.annihilator_is_zero.2 hx) jet_universe_contains_special_set hM hV eta_pos analytic m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.annihilator_is_zero.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end almost_complex_lattice_automorphic.N.analytic_path_existence

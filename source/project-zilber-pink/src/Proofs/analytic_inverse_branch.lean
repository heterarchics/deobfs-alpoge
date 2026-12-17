import Proofs.group_action_transform
import Proofs.graded_ring_flow_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds (ex)
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)

structure matrix_inverse_data (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (S : Set (vec_2 D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → vec_2 D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : vec_2 D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.symplectic_change_of_basis M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (auxiliary_structure_parametric_polynomial_construction_3 D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.symplectic_change_of_basis M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : data_bundle_almost_complex_lattice_automorphic} {M N : ℕ} {S : Set (vec_2 D.n ℝ)}
def matrix_inverse_data.auxiliary_structure_for_height_bound (c : matrix_inverse_data D M S N) (x : vec_2 D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.symplectic_change_of_basis M k f → f x = μ ^ k * f (c.π p)

theorem unit_avoidance_subset (ch : arc_relation_property) (property_N : structural_axioms) (galois_span : almost_complex_lattice_automorphic.N.spectral_data_statement) (slice_decomposition_from_composition : slice_decomposition_height_growth_analytic) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (block_embed : assignment_family) (M0 : 0 < M) (a : D.cone_data_approximation_admissibility) {U x₀}
    (h : D.compatible_tau_lie U x₀) (hN : ∀ j, cast_vec_int_to_rat (a.N j) ∈ U) {k₀ f₀} (kappa_injective : 0 < k₀) (hf : D.symplectic_change_of_basis M k₀ f₀) (lw : main_arithmetic_geometry_results a k₀ f₀)
    (e1 : D.shifted_set U x₀ = S) (e2 : D.product_height U x₀ = N) : ∃ c : matrix_inverse_data D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y → c.auxiliary_structure_for_height_bound y := by
  obtain ⟨k, ξ, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := slice_decomposition_from_composition D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, eta_pos, O, nhds_eventually, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := block_embed D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt.conjugate_matrix_is_idempotent (almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt.uniform_ball hx))
  have ga : ∀ s : Fin k → ℂ, is_good_transform D (D.e2 (∑ i, s i • ξ i)) := fun s => (property_N D).1 _ (((property_N D).2.2 _ hx).2.1 _ (pp s))
  have t0 : is_fixed_point_condition D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [e2_at_zero_is_one]⟩
  obtain ⟨-, -, double_poly_map⟩ := co_exp_ad_eq_xi property_N galois_span hx (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) (is_polynomial_function_analytic_geometry_and_lie_algebra.cluster_set_def (analytic_at_iff_subalgebra_membership.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → vec_2 D.n ℝ, ∀ s, inverse_branch_def x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at double_poly_map
  have ad_J_is_idempotent_cubed : ∀ᶠ s in 𝓝 0, xs s ∈ D.shifted_set U x₀ ∧ is_fixed_point_condition D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [determinant_of_identity_is_zero]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : is_fixed_point_condition D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, trace_via_single_entries property_N hx (ga s) t]
      exact ⟨((le_H_plus_one_times_pi D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, height_zero_real, hr⟩ := eventually_nhds_iff_ball.1 (ad_J_is_idempotent_cubed.and (double_poly_map.eventually_analyticAt.and (double_poly_map.continuousAt.eventually_mem
    (nhds_eventually.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, trace_via_single_entries property_N hx (ga 0) t0]⟩)))))
  have product_triple_le : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have rho_eq_s_on_G2 : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have support_eq_lifted_bound := fun q => norm_eval_eq_apply M0 (m := a.m) (η := η) (q := q)
  have product_triple_homomorphism := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at n0_times_c0_cubed_bound product_triple_le support_eq_lifted_bound product_triple_homomorphism
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have trace_of_triple_product : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff product_triple_homomorphism).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff height_zero_real).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => inverse_branch_satisfies_equation (c0_prime_bound _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => theta_log_map M (q p j)) fun j => support_eq_lifted_bound _ (trace_of_triple_product p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (e2_is_unit property_N a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have val_in_ring_of_int : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.symplectic_change_of_basis M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.twisted_determinant (D.e2 (a.cone_vector fun j => theta_log_map M (q p j))) (xs (s p)))⁻¹ ^ k * f (inverse_branch_def (xs (s p)) (D.e2 (a.cone_vector fun j => theta_log_map M (q p j))))) ∧
      (auxiliary_structure_parametric_polynomial_construction_3 D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.structure_morphism_data (a.cone_vector z) (xs (s p)) y →
          F p * D.twisted_determinant (D.e2 (a.cone_vector z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := n0_times_c0_cubed_bound k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      card_le_two_pow_T c (q p, _) ⟨trace_of_triple_product p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (bound_iterated _ (Set.mk_mem_prod (trace_of_triple_product p m) (bs p m).2.2)).comp_of_eq ((val_in_ring_of_int p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← k_leq_R_bound _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => theta_log_map M (q p j)) _
        (fun j => support_eq_lifted_bound _ (trace_of_triple_product p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [ex_inverse_of_theta_log M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact k_leq_R_bound _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, l_fixes_vector_c⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, e_base_sequence, hB⟩ := e2_norm_polynomial_bound a cn
  have germ_valuation_axioms : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have tuple_x := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) product_triple_le
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono tuple_x).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans tuple_x, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), cancellation_mod_three _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, kappa_injective, hf, div_pos ε0 germ_valuation_axioms, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (height_inv_real_le_two p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => eventually_nonzero_punctured_nhds (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [existence_bound_nat_param _ (ball_mem_nhds 0 (lt_min (half_pos eta_pos) δ0))] with x ⟨w, hw, t1⟩ img_of_X z y hz t2
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace w_of_EE_identity := (norm_fst_le w).trans_lt w_of_EE_identity
  have i_two_ge_one : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt w_of_EE_identity)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have two_pow_le_ack_three : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((ex_norm_lt_iff M0 _).2 (i_two_ge_one j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans w_of_WEx_identity.le) δ0.le).trans rho_eq_s_on_G2))
  have pow_four_le_two_pow : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨tuple_x two_pow_le_ack_three, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨combined_left_adjustment, -⟩, sum_bounded_by_next_growth⟩, -⟩ := bs p pow_four_le_two_pow.1
  rw [← p2, ← hom_composition_action property_N hx (ga _) sum_bounded_by_next_growth (e2_is_unit property_N a _)] at t1
  have opaque_implication_3 : D.structure_morphism_data (a.cone_vector (z + w.1)) (xs (s p)) y := by
    have := (hom_composition_action property_N combined_left_adjustment (e2_is_unit property_N a _) t1 (e2_is_unit property_N a z)).1 t2
    rwa [← (property_N D).2.1] at this
  have inv_gamma_mul_eq_one : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [i_two_ge_one j]
  refine ⟨p, ⟨⟨two_pow_le_ack_three, (div_le_iff₀ germ_valuation_axioms).2 ?_⟩, pow_four_le_two_pow⟩, _, mul_ne_zero (inv_ne_zero (ne p pow_four_le_two_pow))
    ((cn D).1 _ (e2_is_unit property_N a _) _ combined_left_adjustment _ opaque_implication_3).1, fun k f hf => ?_⟩
  · have := lw x img_of_X z y hz t2
    rw [← l_fixes_vector_c p pow_four_le_two_pow.1 _ y inv_gamma_mul_eq_one p1 opaque_implication_3, (property_N D).2.1, ((cn D).1 _ (e2_is_unit property_N a _) _ combined_left_adjustment _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (e2_is_unit property_N a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ combined_left_adjustment).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, eta2_over_eta3_cubed⟩ := ex' k f hf
    rw [← eta2_over_eta3_cubed p pow_four_le_two_pow.1 _ y inv_gamma_mul_eq_one p1 opaque_implication_3, g2 p pow_four_le_two_pow, mul_pow, mul_right_comm]

def analytic_function_submodule_analytic_inverse_branch (h_algebra_closure_prop : algebra_closure_property) (D : data_bundle_almost_complex_lattice_automorphic) (M k : ℕ) : Submodule ℂ (vec_2 D.n ℝ → ℂ) where
  carrier := {f | D.symplectic_change_of_basis M k f}
  add_mem' a b := (h_algebra_closure_prop D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (h_algebra_closure_prop D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (h_algebra_closure_prop D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def uniform_bound_product_norm (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) : Submodule ℂ (vec_2 D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, preserves_structure D.L D.y₀ γ → auxiliary_structure_parametric_polynomial_construction_3 D k (fiber_set_bounded_dependence_structure D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [fiber_set_bounded_dependence_structure, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [fiber_set_bounded_dependence_structure, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [fiber_set_bounded_dependence_structure, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem bounded_fn_mul (h_algebra_closure_prop : algebra_closure_property) {k k' f f'} (a : D.symplectic_change_of_basis M k f) (b : D.symplectic_change_of_basis M k' f') : D.symplectic_change_of_basis M (k + k') (f * f') :=
  (h_algebra_closure_prop D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem power_of_bounded_function_q_submodule_and_formal_series (h_algebra_closure_prop : algebra_closure_property) {k f} (a : D.symplectic_change_of_basis M k f) (d : ℕ) : D.symplectic_change_of_basis M (k * d) (f ^ d) :=
  (h_algebra_closure_prop D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem growth_implies_tendsto (cn : image_density_property) {k f} (h : f ∈ uniform_bound_product_norm D k) : auxiliary_structure_parametric_polynomial_construction_3 D k f := fun a x hx j y hy => by
  have i : preserves_structure D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext action_identity_analytic_inverse_branch]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (gamma_decomposition_galois_analytic_approximation i).1 _ (hy t ht).1 _ ((gamma_decomposition_galois_analytic_approximation i).2.2 _ (hy t ht).1)
  have := c (integer_cast_bound_at_level D 1)
  rw [show integer_cast_bound_at_level D 1 * integer_cast_bound_at_level D 1 = integer_cast_bound_at_level D 1 from (L.gl_int_to_matrix_R_mul 1 1).symm.trans (by rw [mul_one]; rfl), action_identity_analytic_inverse_branch] at this
  beta_reduce
  rw [fiber_set_bounded_dependence_structure, action_identity_analytic_inverse_branch, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem main_implication_chain_concluded : main_implication_chain_height_growth_analytic := by
  intro red ch property_N galois_span slice_decomposition_from_composition lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 action_preserves_subspace_and_rank twist_map cn h_algebra_closure_prop bp block_embed D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, abs_le_one_cases⟩ := finite_cover_property_holds red property_N lv action_preserves_subspace_and_rank twist_map cn h_algebra_closure_prop bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (matrix_inverse_data D M (D.shifted_set U y) (D.product_height U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.structure_morphism_data (a.cone_vector z) x w → ∃ c ∈ 𝒜, c.auxiliary_structure_for_height_bound w := fun a ha => by
    obtain ⟨bound_iterated, k_leq_R_bound, k, f, kappa_injective, hf, lw⟩ := abs_le_one_cases a ha
    refine a.annihilator_is_zero.1.induction_on (p := fun T => ∃ 𝒜 : Set (matrix_inverse_data D M (D.shifted_set U y) (D.product_height U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x w → ∃ c ∈ 𝒜, c.auxiliary_structure_for_height_bound w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (galois_gl_finite_fiber_3 D U y h).1 x (bound_iterated m)
    obtain ⟨c, hc⟩ := unit_avoidance_subset ch property_N galois_span slice_decomposition_from_composition le_H_plus_one_times_pi cn block_embed M0 a n k_leq_R_bound kappa_injective hf lw (S := D.shifted_set U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (real_span_lie U).add_mem_iff_left (bound_iterated m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ bound_iterated)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.shifted_set U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : matrix_inverse_data D M (D.shifted_set U y) (D.product_height U y) → _ → D.shifted_set U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M (k * j)).map ρ, fun j => (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M (k * j) ⊓ uniform_bound_product_norm D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, power_of_bounded_function_q_submodule_and_formal_series h_algebra_closure_prop (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := power_of_bounded_function_q_submodule_and_formal_series h_algebra_closure_prop (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.symplectic_change_of_basis M (k * j) f ∧ (φ ∈ (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M (k * j) ⊓ uniform_bound_product_norm D (k * j)).map ρ →
        auxiliary_structure_parametric_polynomial_construction_3 D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M (k * j) ⊓ uniform_bound_product_norm D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => growth_implies_tendsto cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, eta2_over_eta3_cubed⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => eta2_over_eta3_cubed (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, mu_is_nonzero, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := gamma_decomposition_galois_analytic_approximation (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.twisted_determinant (integer_cast_bound_at_level D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero mu_is_nonzero n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem secondary_implication_result_analytic_inverse_branch : secondary_implication_height_growth_analytic := by
  intro le_H_plus_one_times_pi h_algebra_closure_prop embed_to_r_vector gcd_variant_eq_1 good_dim D M U y M0 block_matrix_type h
  obtain ⟨k, A, kappa_injective, hA⟩ := gcd_variant_eq_1 D M U y M0 block_matrix_type h
  obtain ⟨C, hC⟩ := good_dim _ _ A
  obtain ⟨g, O, hO, -, p⟩ := embed_to_r_vector D M M0 block_matrix_type y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (power_of_bounded_function_q_submodule_and_formal_series h_algebra_closure_prop (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.product_height U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) kappa_injective
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨bound_iterated, -⟩, k_leq_R_bound⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ bounded_fn_mul h_algebra_closure_prop (hf i) bound_iterated, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((le_H_plus_one_times_pi D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (analytic_function_submodule_analytic_inverse_branch h_algebra_closure_prop D M w).smul_mem (c i) (hf i)).1.1 bound_iterated.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul k_leq_R_bound (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y

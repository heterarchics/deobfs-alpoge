import Proofs.smooth_intertwining_complex_linear
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open smooth_coefficients_and_intertwining

theorem existence_smooth_function_expansion (H : full_hypotheses) (iterated_tower_bounds : orthogonal_complement_density) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.matrix_submodule_retraction b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (sym_implies : good_configuration_coupling_entropy_bounds (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : self_matrix_representation b (K.a_component μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, schanuel_constants μ c W x ∧ local_smooth_frame_condition (pull_map Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, power_basis_from_adjoin k φ y = ∑ j, W y j * pull_map Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complex_differentiable_chart c → x ∈ c.source → schanuel_constants μ c (pullback_vector_field w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, power_basis_from_adjoin k (f ∘ c.symm) (c x) = ∑ j, pullback_vector_field w c (c x) j * pull_map Z.g c (c x) j k := by
  have a_component : connection_exists_locally μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ a_component
  obtain ⟨h_smoothness_4, -, monomial_eval_polynomial_representation_degree, -⟩ := H.complex_real_smoothness_bridge n V G Z K Ω sym_implies
  obtain ⟨-, -, A_j_le_F, -, -, -, -, scaled_square_minus_one, -, zero_constant_coeff_in_span_vars, -⟩ := H.polynomial_structure_invariance K.S K.P ((H.ideal_witness_finite_set_property n V G Z).2 K).1 r b hb
  obtain ⟨eval_shift_hom, -, -, -, -, -, -, -, -, -, cyclic_shift_option, lin, -⟩ := H.field_torsion_bound n V G
  obtain ⟨-, -, -, h_nonvanishing_13, h_bound_53, h_comm_bound_2, h_comm_bound, -⟩ := H.derivation_commutator_bounds n V G
  have term_inv := fun w => (eval_shift_hom 0 w).2.2.2
  generalize K.top Ω = t at h_smoothness_4 monomial_eval_polynomial_representation_degree hm
  have h_kappa_eq : ∀ x, K.ι t x = Ω x • G.top := congrFun h_smoothness_4
  have nb : ∀ {c : refined_local_solution_data n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have addition_is_invariant : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.a_component μ t)) c y = G.a_component (pullback_endomorphism μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_via_intertwining_operator K H hc hy _ (ac t), (((H.ring_hom_valuation_descend n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, probability_x n 1 (G.N - G.h) (K.ι (K.a_component μ t) x) = K.ι (K.a_component μ t) x ∧
      probability_x n 1 (G.N + G.h) (K.ι (K.a_component μ t) x) = K.ι (K.a_component μ t) x := fun x => by
    have : K.ι (K.a_component μ t) x = Ω x • G.a_component (μ x) G.top := (ac t x).trans (by rw [h_kappa_eq]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (h_comm_bound _).1, (h_comm_bound _).2.1]
    exact ⟨rfl, rfl⟩
  have integral_closure_via_factorization : ∀ x, ∃ (c : refined_local_solution_data n Z.M) (f : E n → V), complex_differentiable_chart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.b_evaluation f y = G.rep (K.ι (K.a_component μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := a_component x
    refine ⟨c, fun z => G.term_inv (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨sigma_mem_W_iff, scaled_height⟩ hy
    refine ⟨cont_diff_bilinear_pairing G term_inv sigma_mem_W_iff (sum_is_type_fn K H hc hy t), fun j => ?_, ?_⟩
    · rw [rep_top_section_is_scalar_top K H hc hy h_smoothness_4, map_smul, map_smul, (h_comm_bound_2 _ j).2, smul_zero]
    · rw [of_composed_smooth_map K H hc hy monomial_eval_polynomial_representation_degree sigma_mem_W_iff, addition_is_invariant hc hy, well_defined_smooth_coefficients_and_intertwining G scaled_height]
  obtain ⟨s, twisted_eval_teichmuller_eval_continuity, bs, ty⟩ := iterated_tower_bounds n V G Z K 1 (K.a_component μ t)
    ((scaled_square_minus_one _).2.2.1 (((zero_constant_coeff_in_span_vars _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm monomial_eval_polynomial_representation_degree).trans hm)) ty1 integral_closure_via_factorization
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.term_inv w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (h_bound_53 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [h_kappa_eq, map_smul, smul_linear_smooth_coefficients_and_intertwining G term_inv]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have real_span_lie : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.term_inv (pullback_vector_field w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_via_intertwining_operator K H hc hy (fun x => G.term_inv (w x)) hw, ((H.ring_hom_valuation_descend n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have swap_flag : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (pullback_vector_field w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => basis_enum K H hc hy h_smoothness_4 h0 (G.a j) s fun z hz => by
      rw [real_span_lie hc hz, rep_top_section_is_scalar_top K H hc hz h_smoothness_4, map_smul, map_smul, (h_comm_bound_2 _ j).1, smul_comm]
  have alpha_mul_w_zero : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → ∀ {y}, y ∈ c.target →
      P_monotone_decreasing (pullback_endomorphism μ c y) = P_monotone_decreasing (fderiv ℝ (pullback_vector_field w c) y) := fun {c} hc {y} hy => by
    have e : G.a_component (pullback_endomorphism μ c y) (G.rep (K.ι t) c y) = G.a_component (fderiv ℝ (pullback_vector_field w c) y) (G.rep (K.ι t) c y) := by
      rw [← of_composed_smooth_map K H hc hy monomial_eval_polynomial_representation_degree (swap_flag hc hy), ← addition_is_invariant hc hy, ← bs, ← eq_rep_composed K H hc hy]
      exact well_defined_ae G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => real_span_lie hc hz)
    rw [rep_top_section_is_scalar_top K H hc hy h_smoothness_4, map_smul, map_smul] at e
    have e' := (Ne.isUnit (nonvanishing_scalar_function H hc hy h0)).smul_left_cancel.1 e
    have := (h_comm_bound (pullback_endomorphism μ c y - fderiv ℝ (pullback_vector_field w c) y)).2.2 (by rw [sub_linear_smooth_coefficients_and_intertwining_3]; exact sub_eq_zero.2 e')
    rwa [sub_chart_transition_complex_linear_maps, sub_eq_zero] at this
  have false_paired_element_from_galois : K.commutes_with_family K.P.L fun x => G.L (Z.g x) :=
    (H.operator_lift_algebra n V G Z K).1 _ ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← operator_L_expansion G H.derivation_commutator_bounds, ← h_kappa_eq, ← hw]
    exact congrArg (I • ·) (false_paired_element_from_galois s x)
  have r2 : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, pullback_vector_field w c y j * pull_map Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, rep_via_intertwining_operator K H hc hy _ (false_paired_element_from_galois s), ((H.ring_hom_valuation_descend n V G Z).2.2.1 c hc y hy).2.2.2.1, real_span_lie hc hy, rep_top_section_is_scalar_top K H hc hy h_smoothness_4, operator_L_expansion G H.derivation_commutator_bounds]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.joint_orthogonal_complementᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((scaled_square_minus_one _).2.2.1 ?_)
    have := (A_j_le_F K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(scaled_square_minus_one _).2.2.2 twisted_eval_teichmuller_eval_continuity, mulVec_zero] at this
    simpa using this
  have valuation_power_representation : ∀ x, ∃ (c : refined_local_solution_data n Z.M) (f : E n → V), complex_differentiable_chart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.b_evaluation f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, h_phi_compat⟩ := loc x
    unfold local_smooth_frame_condition at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - pullback_vector_field w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, h_phi_compat] with y ⟨sigma_mem_W_iff, scaled_height⟩ hy ⟨h_sigma_mem_w, h_scaled_height⟩ ⟨h_cont_diff_eventually, h_vanishing_factor⟩
    have coeff_map_sum : ContDiffAt ℝ ∞ (fun z => W z - pullback_vector_field w c z) y := sigma_mem_W_iff.sub (swap_flag hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - pullback_vector_field w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (coeff_map_sum.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - pullback_vector_field w c z) y = fderiv ℝ W y - fderiv ℝ (pullback_vector_field w c) y :=
        ((sigma_mem_W_iff.differentiableAt (by simp)).hasFDerivAt.sub ((swap_flag hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, sub_chart_transition_complex_linear_maps, ← scaled_height, ← alpha_mul_w_zero hc hy, sub_self]
    have h_cont_diff_residual : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - pullback_vector_field w c z) j) y :=
      h_cont_diff_eventually.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h_sigma_mem_w j).mul (contDiffAt_pi.1 coeff_map_sum j))
    refine ⟨h_cont_diff_residual.smul (sum_is_type_fn K H hc hy t), fun j => ?_, (of_scalar_multiple K H hc hy monomial_eval_polynomial_representation_degree h_cont_diff_residual).trans ?_⟩
    · rw [rep_top_section_is_scalar_top K H hc hy h_smoothness_4, map_smul, map_smul, (cyclic_shift_option j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (complex_derivative_product_rule_smooth_coefficients_and_intertwining (h_cont_diff_eventually.differentiableAt (by simp)) (h_sigma_mem_w.differentiableAt (by simp)) du k).trans ?_
    rw [h_vanishing_factor, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h_scaled_height j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := iterated_tower_bounds n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact linear_combination_in_basis_span G H.A1 H.field_torsion_bound H.derivation_commutator_bounds _ _) valuation_power_representation
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(h_nonvanishing_13 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, h_kappa_eq, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have zeta_norm_bounds : ∀ c : refined_local_solution_data n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold clifford_module_structure.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := basis_enum K H hc hy h_smoothness_4 h0 1 s₂ fun z _ => congrFun (zeta_norm_bounds c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨swap_flag hc hy, alpha_mul_w_zero hc hy⟩⟩, sf, fun k => ?_⟩
  have e := eq_rep_composed K H hc hy s₂
  rw [zeta_norm_bounds, of_scalar_multiple K H hc hy monomial_eval_polynomial_representation_degree sf, bs₂, r2 hc hy, rep_top_section_is_scalar_top K H hc hy h_smoothness_4] at e
  exact is_unit_of_is_unit_submodule G H.field_torsion_bound (u := fun k => power_basis_from_adjoin k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, pullback_vector_field w c (c x) j * pull_map Z.g c (c x) j k)
    (nonvanishing_scalar_function H hc hy h0) e k

theorem main_implication_6 : full_hypotheses → orthogonal_complement_density → vanishing_implies_expansion := fun H iterated_tower_bounds _ _ _ _ _ _ _ K _ _ hb _ _ sym_implies h0 hm loc =>
  existence_smooth_function_expansion H iterated_tower_bounds K hb sym_implies h0 (by rw [hm, zero_mulVec]) loc

end ideal_saturation_main_theorems.spectral_sl2_analytic

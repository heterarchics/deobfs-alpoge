import Proofs.germ_theta_series_lie_algebra

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def apply_group_element_at_index {G : ℕ} (F : matrix_over G ℂ) (A B : triplet_structure G) : Matrix (fin_g_coproduct G) (Fin G) ℂ := F * (fromRows A B : Matrix (fin_g_coproduct G) (Fin G) ℂ)
theorem integrality_sum {G n : ℕ} (F : matrix_over G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → triplet_structure G) (a : fin_g_coproduct G) (j : Fin G) :
    apply_group_element_at_index F 1 (∑ s, t s • Ξ s) a j = apply_group_element_at_index F 1 0 a j + ∑ s, t s * apply_group_element_at_index F 0 (Ξ s) a j := by
  have : fromRows (1 : triplet_structure G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [apply_group_element_at_index, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, apply_group_element_at_index]
theorem block_matrix_product_entries {G : ℕ} (T k : triplet_structure G) (i j : Fin G) :
    (extract_row_from_torus T * k) (inl i) j = (T * k) i j ∧ (extract_row_from_torus T * k) (inr i) j = k i j := by simp [extract_row_from_torus, fromRows_mul]
theorem single_is_coordinate {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] complex_matrix_GxG G) (Λ : triplet_structure G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem analytic_extension_with_derivative_constraints (l : symplectic_orbit_axioms_bundle) {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {𝔮 : Lie (g + r)} (hu : pair_well_formed g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → neighborhood_structure r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (extended_structure_polynomial_ring_hom_triangulation : ∀ a : Fin u → ℂ, ∑ i, a i • real_cast_bound_at_level (map_to_real_x (S i)) = 0 → ∀ i, a i = 0)
    {p : triplet_structure (g + r)} {β : (Fin z → ℂ) → triplet_structure (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (bound_iterated : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (k_leq_R_bound : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, good_sequence_properties 𝔮 (β w) ∧ β w ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ idempotent_trace_decomposition (pair_well_formed g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → complex_matrix_GxG (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (good_sequence_properties 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x (S i))) := by
  let S' : Fin u → triplet_structure r := fun i => (Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] complex_matrix_GxG (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => corner_pair g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = corner_pair g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (block_embedding_linear_map_theta_series_lie_algebra g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → complex_matrix_GxG (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have analytic_at_ball : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    pi_analytic fun i j => bound_iterated i j _ (hR w hw)
  have mem_bot_filter : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((analytic_at_ball w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have spec_inclusion_to_invertible_subalgebra : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((analytic_at_ball w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have power_bound_formula : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, good_sequence_properties 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C p :=
    fun w hw => by
      obtain ⟨x1, c0_prime_bound, -⟩ := k_leq_R_bound _ (hR w hw)
      have y : Matrix.of (B w) ∈ shifted_set (pair_well_formed g 𝔲) (β (R w)) := by
        rw [(((l.orbit_stabilizer_axioms_2 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [real_cast_bound_at_level, map_to_real_x]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset hu _ y), y.1, fun f hf h0 =>
        (relation_at_zero hf ((D.sep _ x1.1 _ y.1).2 (element_in_closure _ y))).2 (c0_prime_bound.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨mem_bot_filter w hw, power_bound_formula w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (spec_inclusion_to_invertible_subalgebra w hw a).symm.trans e
    have g_inverse_lipschitz : R a = 0 := (k_leq_R_bound _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change block_embedding_linear_map_theta_series_lie_algebra g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (g_embedding_in_transformed_subspace (S1 i) _)))
    rw [g_inverse_lipschitz, map_zero, zero_add] at e2
    have eventually_property_c_at_top := corner_map_injective ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have bounded_height_and_index_main_implication := extended_structure_polynomial_ring_hom_triangulation (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using eventually_property_c_at_top)
    exact Fin.addCases (fun i => congrFun g_inverse_lipschitz i) fun i => (mul_eq_zero.1 (bounded_height_and_index_main_implication i)).resolve_right hp
  · change _ = corner_pair g (S' i)
    have height_zero_real : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (castAdd_ne_natAdd_theta_series_lie_algebra a i) _
    rw [spec_inclusion_to_invertible_subalgebra w hw, height_zero_real, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem bounded_span_representation_theta_series_lie_algebra (l : symplectic_orbit_axioms_bundle) {ι : Type} {B : ι → triplet_structure (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, good_sequence_properties 𝔮 (B w)) : ∃ (ω : ℕ) (period_domain_seminorm_axiom_bundle : matrix_over (g + r) ℂ) (Ξ : Fin ω → triplet_structure (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (ceil_t_pow : triplet_structure (g + r)), ceil_t_pow.det ≠ 0 ∧ extract_row_from_torus (B w) * ceil_t_pow = apply_group_element_at_index period_domain_seminorm_axiom_bundle 1 (∑ s, t s • Ξ s)) ∧
    ∀ coset_elem T, compatible_tau_lie coset_elem T → (∀ w ∈ O, B w ∈ shifted_set coset_elem T) → ω ≤ product_height coset_elem T := by
  classical
  have ex : ∃ n, ∃ 𝔩, compatible_tau_lie 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ shifted_set 𝔩 (B o)) ∧ product_height 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).top_divides_y0 l, fun w hw => (h o ho).kernel_membership_iff_stability.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, shift_two, degree_triple⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.chart_existence g r 𝔩 _ n1
  refine ⟨_, lifted_char_poly_eval (B o), Ξ, fun w hw => ?_, fun coset_elem T x y => ?_⟩
  · have := shift_two w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, etale_and_subring⟩ := this
    obtain ⟨ceil_t_pow, matrix_right_inverse, matrix_left_inverse⟩ := ch.rat t ht
    rw [etale_and_subring] at matrix_left_inverse
    exact ⟨t, ceil_t_pow, matrix_right_inverse, matrix_left_inverse⟩
  · obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := (l.orbit_topology g r coset_elem T x).2.1 _ (y o ho)
    rw [degree_triple]; exact Nat.find_min' ex ⟨coset_elem, x1, by rw [c0_prime_bound]; exact y, n0_times_c0_cubed_bound⟩

theorem eta_coeval_compatibility {M : ℕ} (𝒥 : local_chart_data_theta_series_lie_algebra g r M) (T Δ : triplet_structure (g + r)) (k : coefficient_sum_type g r M) :
    one_point_from_gamma 𝒥.η T Δ (inr (inl k)) = one_point_from_gamma (F.proportional_entries_from (co M) 𝒥.c₀) T Δ k := rfl
theorem eta_single_arg_compatibility {M : ℕ} (𝒥 : local_chart_data_theta_series_lie_algebra g r M) (T : triplet_structure (g + r)) (k : coefficient_sum_type g r M) : 𝒥.η T (inr (inl k)) = F.proportional_entries_from (co M) 𝒥.c₀ T k := rfl
theorem basis_coefficient_extraction {G ω : ℕ} (period_domain_seminorm_axiom_bundle : matrix_over G ℂ) (Ξ : Fin ω → triplet_structure G) : ∃ ring_hom_agreement_on_vanishing_elements : natural_params_struct G ω → ℂ, ∀ ε i j,
    ring_hom_agreement_on_vanishing_elements (ε, none, (i, j)) = apply_group_element_at_index period_domain_seminorm_axiom_bundle 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, ring_hom_agreement_on_vanishing_elements (ε, some s, (i, j)) = apply_group_element_at_index period_domain_seminorm_axiom_bundle 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (apply_group_element_at_index period_domain_seminorm_axiom_bundle 1 0) (fun s => apply_group_element_at_index period_domain_seminorm_axiom_bundle 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem polynomial_representation_via_evaluation {M ω : ℕ} (𝒥 : local_chart_data_theta_series_lie_algebra g r M) (ring_hom_agreement_on_vanishing_elements : natural_params_struct (g + r) ω → ℂ) {f : (coefficient_sum_type g r M → ℂ) → ℂ} (h : is_bounded_degree_poly_eval 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.proportional_entries_from (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) ring_hom_agreement_on_vanishing_elements) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, over_k_q, modular_e4⟩ := is_bounded_degree_poly_eval.ev o (e := fun (x : index_type_sum_decomposition 𝒥 ⊕ natural_params_struct (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => is_bounded_degree_poly_eval.projection_2 _
  refine ⟨Q, over_k_q, fun T => ?_⟩
  rw [e, ← modular_e4]
  simp only [Sum.elim_inl, eta_single_arg_compatibility]
theorem flat_refinement_exists (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (finite_selection_bound : analytic_parametrization_property_theta_series_lie_algebra) : germ_existence_statement := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 block_to_move_alt u S S1 extended_structure_polynomial_ring_hom_triangulation p hp
  obtain ⟨β, ρ, hρ, bound_iterated, k_leq_R_bound⟩ := finite_selection_bound g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.height_of_evaluation p = z at β bound_iterated k_leq_R_bound ⊢
  obtain ⟨B, hB⟩ := analytic_extension_with_derivative_constraints l D hu S1 extended_structure_polynomial_ring_hom_triangulation hρ bound_iterated k_leq_R_bound
  have mem_bot_filter := fun w hw => (hB w hw).1
  have power_bound_formula := fun w hw => (hB w hw).2.1
  clear bound_iterated k_leq_R_bound β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, jacket_instance, m0⟩ := block_to_move_alt _ (power_bound_formula 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[extended_siegel_domain g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(mem_bot_filter 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (power_bound_formula s hs).1.1⟩
  obtain ⟨ρ', h_one_le_rho_2, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have h_z'_nonzero := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) h_one_le_rho_2
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, h_z'_nonzero⟩
  have idempotent_commutes_with_a := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => analytic_eta_and_derivative b.hB1 𝒥 (mem_bot_filter w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, period_domain_seminorm_axiom_bundle, Ξ, ch, square_cubic_bound⟩ := bounded_span_representation_theta_series_lie_algebra l (B := fun s => Matrix.of (B s)) h_z'_nonzero fun w hw => (power_bound_formula w (hb hw).2).1
  obtain ⟨ring_hom_agreement_on_vanishing_elements, hc⟩ := basis_coefficient_extraction period_domain_seminorm_axiom_bundle Ξ
  have := 𝒥.finsupp_of_tuple.1
  obtain ⟨w, hw, gen⟩ := k.identity_theorem_countable _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) ring_hom_agreement_on_vanishing_elements) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((over_set_countable _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact analyticAt_eval_mvPolynomial (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (idempotent_commutes_with_a s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, ceil_t_pow, matrix_right_inverse, unit_shift_lemma⟩ := ch w hw
  obtain ⟨one_le_I_one, one_le_two_pow_nat, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, choice_q_H_pi_bound⟩ := existence_of_nondegenerate_linear_form b.hB1 (b.ps_val_galois g r M c 𝒯 hg) one_le_I_one one_le_two_pow_nat
  have witt_trunc_lift := fderiv_preserves_symmetry (mem_bot_filter w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := linear_independent_iff_dual_exists.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (choice_q_H_pi_bound _ (witt_trunc_lift a) ((single_is_coordinate _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have weight_div_mul_left := fun 𝒳 x1 c0_prime_bound n0_times_c0_cubed_bound => l.analytic_range_containment_2 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (mem_bot_filter s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 c0_prime_bound (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) n0_times_c0_cubed_bound⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, is_bounded_degree_poly_eval 𝒥.k₀ f → f (F.proportional_entries_from (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.proportional_entries_from (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, over_k_q, modular_e4⟩ := polynomial_representation_via_evaluation 𝒥 ring_hom_agreement_on_vanishing_elements hf
    rw [modular_e4] at h0 ⊢
    exact gen _ ⟨Q, over_k_q, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ shifted_set (combined_lie_algebra 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := weight_div_mul_left ((fun γ : multiplicative_submultiplicative (g + r) => multiplicative_action_instance γ.1 '' shifted_set (combined_lie_algebra 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (star_preserves_lie_bracket g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (orbit_image_containment G l D.symm (bounded_element_satisfies_condition l hγ) one_le_I_one).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, c0_prime_bound⟩ := ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.algebraic_closure_Q_in_C inferInstance _ one_le_I_one).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.1 F.algebraic_closure_Q_in_C).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.finsupp_of_tuple.2 (h2 m), fun _ => rfl⟩ (by
              rw [is_rat_int_smul, hom_preserves_smul h1]; exact mul_eq_zero_of_right _ h0)
            rw [is_rat_int_smul, hom_preserves_smul h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, c0_prime_bound.symm⟩
    exact fun s hs => (orbit_image_containment G l D.symm (bounded_element_satisfies_condition l hγ) one_le_I_one).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, bound_g_by_beta_J⟩ : ∃ x : growth_param_conditions 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) ring_hom_agreement_on_vanishing_elements k) ∧
      (∀ j k, x (inr (inl (j, k))) = one_point_from_gamma 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) ring_hom_agreement_on_vanishing_elements)
      (Sum.elim (fun e => one_point_from_gamma 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, linear_combination_of_evaluations x ε i j = (extract_row_from_torus (Matrix.of (B w)) * ceil_t_pow) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [unit_shift_lemma, integrality_sum]
    simp only [linear_combination_of_evaluations, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : linear_combination_of_evaluations x true = ceil_t_pow := by ext i j; exact (el _ i j).trans (block_matrix_product_entries _ _ i j).2
  have e2 : linear_combination_of_evaluations x false = Matrix.of (B w) * ceil_t_pow := by ext i j; exact (el _ i j).trans (block_matrix_product_entries _ _ i j).1
  refine ⟨𝒥, jacket_instance, ω, square_cubic_bound 𝔮 p (hp.top_divides_y0 l) fun s hs => hp.kernel_membership_iff_stability.2 (power_bound_formula s (hb hs).2).1, Matrix.of (B w), x,
    (power_bound_formula w (hb hw).2).1, (hb hw).1, (power_bound_formula w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, witt_trunc_lift _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 c0_prime_bound n0_times_c0_cubed_bound => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := deriv_eval_mvPoly_zero (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) ring_hom_agreement_on_vanishing_elements)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (idempotent_commutes_with_a w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, eta_coeval_compatibility, (hB w (hb hw).2).2.2.2 i, f_evaluation_formula l b.hB1 one_le_I_one _ (D.symm _ (S1 i)), Sum.elim_inl, eta_single_arg_compatibility]
  · simp only [bound_g_by_beta_J, v2, eta_coeval_compatibility, l1]; exact hl j j'
  · obtain ⟨X, one_le_y_x, y2⟩ := weight_div_mul_left 𝒳 x1 c0_prime_bound fun s hs => n0_times_c0_cubed_bound _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, one_le_y_x, y2 ⟨w, hw, rfl⟩, fun coset_elem h_zero_set_cover def_delta_weighted_term => ?_⟩
    obtain ⟨h_self_of_nhds_2, h_pred, -⟩ := (l.orbit_topology g r coset_elem _ h_zero_set_cover).2.2.2.1 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ one_le_I_one).2.2.2.2.2 𝔲 D.symm).1.top_divides_y0 l)
    exact square_cubic_bound _ _ h_self_of_nhds_2 fun s hs => by rw [h_pred]; exact ⟨def_delta_weighted_term (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end theta_series_lie_algebra

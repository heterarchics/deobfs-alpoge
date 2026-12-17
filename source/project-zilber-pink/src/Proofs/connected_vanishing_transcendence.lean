import Proofs.block_matrix_valuation
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
theorem identity_theorem_zeros (hC : good_uniformization_hypotheses.lattice_fundamental_domain_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (hc : good_set_conditions h S Γ) (hS : IsConnected S) : IsDomain (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := (eval_general ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (matrix_entrywise_analytic_complex_structure_analytic_matrices S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, lift_upper_half_plane⟩ := a.2
    obtain ⟨G', hG, gb_result⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => analytic_subring_evaluation_injective fun q => (gb_result q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (analytic_subring_evaluation_injective fun p => (lift_upper_half_plane p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, bound_iterated, k_leq_R_bound⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := k_leq_R_bound _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((bound_iterated s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => fiber_action_on_point γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := extend_action γ) (f := fun w => (s w).1)
        ((group_action_cocycle G _).2 γ ((hc.mem _ ((bound_iterated s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, fiber_action_on_point γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.u_range_countable γ hγ _ ((bound_iterated s hs').2 w h1)
    have := congrArg (eval_general ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (gb_result ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((lift_upper_half_plane ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem countable_vanishing_implies_global_vanishing (hC : good_uniformization_hypotheses.lattice_fundamental_domain_bound) (hc : good_set_conditions h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → matrix_entrywise_analytic_complex_structure_analytic_matrices S)
    (hF : ∀ p : S, ∃ i, eval_general p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, bound_iterated, k_leq_R_bound⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := k_leq_R_bound _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := bound_iterated s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have bounded_of_succ := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := bounded_of_succ.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, analytic_subring_evaluation_injective fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : extended_configuration_data g r M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))}
  {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)}
theorem existence_of_special_prime_in_basis (zariski_dense_ext : analytic_zariski_dense_extension) (hP1 : F.poly_q) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (weight_div_mul_left : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) (hA : special_element_action_statement) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ integral_closure_with_rationals T) (block_to_move_alt : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (G : TransferData g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, bounded_strip_region l a → T 0 ^ e * G.U l a ∈ integral_closure_with_rationals T ∧ T 0 ^ e * G.U' l a ∈ integral_closure_with_rationals T)
    (root : ∀ k, G.j (G.ζ l k) = complex_exponential_at_rational (2 * l) k) (exists_integer_valued_element_sharing_kernel : ∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, submodule_extension_structure G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[kernel_sub T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, submodule_extension_structure G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := lw_implies_positive_valuation_height_approximation lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : lie_algebra_basis_structure (g + r) // bounded_strip_region l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m) → Fin m ⊕ Bool × {a : lie_algebra_basis_structure (g + r) // bounded_strip_region l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * units_map_matrix l c₀ (coordinate_growth_bound k.1 q.1) k.2
  have hx : ∀ k, x k ∈ integral_closure_with_rationals T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → matrix_over (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have aeval_gen_zero : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (fiber_action_on_point γ.1 p.2) = f w (fiber_action_on_point δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, fiber_action_on_point]
    · have hq := block_to_move_alt.matrix_map_subtype.block_to_move_alt.u_range_countable δ.1 δ.2 p hp
      have hp' := membership_and_nonvanishing_from_structure block_to_move_alt b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (block_to_move_alt.st b _).1 (norm_bound_four block_to_move_alt b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact mod_congruence_implies_trivial_action (congrFun e' b))
      have h3 := transform_mul_action group_action_cocycle block_to_move_alt (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * units_map_matrix l c₀ (coordinate_growth_bound b (fiber_action_on_point γ.1 p.2).1) a = w ^ e * units_map_matrix l c₀ (coordinate_growth_bound b (fiber_action_on_point δ.1 p.2).1) a
      rw [h3, eval_index_commute group_action_cocycle weight_div_mul_left block_to_move_alt (γ * δ⁻¹) hq b, h2]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor is_isomorphism_data))) =
      eval (matrix_to_complex w) (int_to_complex_polynomial (rename_polynomial_with_factor is_isomorphism_data)) := fun w => eval_rename _ _ _
  have h_aeval_eq_submodule : ∀ w : Option (Fin n) → ℂ, matrix_to_complex (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_fin_extension_iff.2 fun _ => rfl).symm
  let φ' : integral_closure_with_rationals T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (integral_closure_with_rationals T).subtype
  have boolean_component_weight : ∀ a ∈ integral_closure_with_rationals T, val φ' a = G.j (s a) := fun a ha => linear_recurrence_and_polynomial_bounds.for_all_F_S φ' ha
  obtain ⟨q, hq, e'⟩ := analytic_continuation_membership zariski_dense_ext hP1 x hx G.j (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor is_isomorphism_data)))
    {a | ∃ q, (matrix_to_complex a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := block_to_move_alt.matrix_map_subtype.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [h_aeval_eq_submodule], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact (block_to_move_alt.matrix_map_subtype.block_to_move_alt.mem _ hq).1)
    (fun w_is_grade_zero h0 => by
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at h0
      obtain ⟨r', hr, 𝓑, index_three, b_ge_one, k_leq_R_bound⟩ := block_to_move_alt.matrix_map_subtype.block_to_move_alt.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (fiber_action_on_point (Function.invFun cls c).1 (t (matrix_to_complex w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ index_three, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (b_ge_one t ht).2 (matrix_to_complex w) (morphism_preserves_ball hr hw)
        have hm' := fun w hw => block_to_move_alt.matrix_map_subtype.block_to_move_alt.u_range_countable _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (matrix_to_complex (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (matrix_to_complex w)) w :=
          ((b_ge_one t ht).1 _ (morphism_preserves_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => extend_action (Function.invFun cls c).1 (t (matrix_to_complex w)).1) w :=
          DifferentiableAt.comp (g := extend_action (Function.invFun cls c).1) (f := fun w => (t (matrix_to_complex w)).1) w
            ((group_action_cocycle _ _).2 _ ((block_to_move_alt.matrix_map_subtype.block_to_move_alt.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => units_map_matrix l c₀ (coordinate_growth_bound b (extend_action (Function.invFun cls c).1 (t (matrix_to_complex w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => units_map_matrix l c₀ (coordinate_growth_bound b v) a)
              (f := fun w => extend_action (Function.invFun cls c).1 (t (matrix_to_complex w)).1) w
              (analytic_at_coefficient_function bound_iterated b (membership_and_nonvanishing_from_structure block_to_move_alt b (hm' w hw)).1 (membership_and_nonvanishing_from_structure block_to_move_alt b (hm' w hw)).2.1 l a).differentiableAt d2
          have D4_vec_mul_injective : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, fiber_action_on_point]
          exact D4_vec_mul_injective.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := k_leq_R_bound _ hq (morphism_preserves_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = fiber_action_on_point γ (t (matrix_to_complex a.1)) from e']
        exact aeval_gen_zero ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (matrix_to_complex a.1, t (matrix_to_complex a.1)) ((b_ge_one t ht).2 _ (morphism_preserves_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, double_submodule_via_product, -, u4⟩, hφ⟩ := exists_integer_valued_element_sharing_kernel _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (option_fin_extension_iff.1 (rfl : matrix_to_complex a.1 = matrix_to_complex a.1) i).trans (option_fin_extension_iff.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [double_submodule_via_product i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [boolean_component_weight b (algebraic_element_in_integral_closure_analytic_subring_integrality hb), hs b hb])
    (by
      have e1 : (eval (matrix_to_complex fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [matrix_to_complex, eval_ring_hom_transcendence_valuation_bounds_3, boolean_component_weight _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T]
      rw [homogeneous_form_eval_diophantine_approximation_main_2]
      have j_squared_eq_neg_one : is_isomorphism_data ≠ 0 := fun j_squared_eq_neg_one => block_to_move_alt.nd (by rw [j_squared_eq_neg_one]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) j_squared_eq_neg_one ?_
      refine linear_recurrence_and_polynomial_bounds.alg_indep_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * is_isomorphism_data)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact complex_exponential_at_rational_is_algebraic (by omega) k)
  have e0 := boolean_component_weight _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T 0)
  refine ⟨_, hq, congrArg matrix_to_complex (funext fun i => boolean_component_weight _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (boolean_component_weight _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (boolean_component_weight _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (boolean_component_weight _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem main_result_90 (hC : good_uniformization_hypotheses.lattice_fundamental_domain_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (hE : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (zariski_dense_ext : analytic_zariski_dense_extension) (hP1 : F.poly_q) (weight_div_mul_left : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) (hA : special_element_action_statement)
    (hi : exists_uniform_exponent_bound_height_bounds_and_theta_series_approximation) : existence_of_special_galois_object := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y is_isomorphism_data 𝒮 Γ ρ D block_to_move_alt p₀ hp₀ hind
  classical
  haveI := identity_theorem_zeros hC group_action_cocycle block_to_move_alt.matrix_map_subtype.block_to_move_alt block_to_move_alt.matrix_map_subtype.conn
  have hT := D.mod.basis
  have hξ := xi_in_range D
  obtain ⟨e₀, he₀⟩ := existence_of_exponent_bound_valuation_equivalence_asymptotics hi lw D block_to_move_alt
  let W : Fin (n + 1) → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let option_eval_selector : MvPolynomial (Fin (n + 1)) ℚ →+* matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := eval₂Hom ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_nilpotent : ∀ p : 𝒮, (eval_general p).comp option_eval_selector = mvPolynomial_eval_ring_hom fun i => p.1.1 (finSuccEquiv n i) := fun p => adic_complete_ring_hom_unique fun i => by
    rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮, (∀ p : 𝒮, eval_general p b ∈ integral_closure_with_rationals p.1.1) → option_eval_selector.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := countable_vanishing_implies_global_vanishing hC block_to_move_alt.matrix_map_subtype.block_to_move_alt block_to_move_alt.matrix_map_subtype.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ option_eval_selector b) fun p => by
        obtain ⟨P, h1, h2⟩ := integral_iff_is_integral_elem.1 (linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : eval_general p b ∈ integral_closure_with_rationals fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, h_nilpotent, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have ring_homomorphism_composition_special_vectors_and_weights : ∀ i, option_eval_selector.IsIntegralElem (W i) := fun i => int _ fun p => linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → option_eval_selector.IsIntegralElem (ring_hom_agreement_on_vanishing_elements 𝒮 z) := fun z hz => int _ fun _ => algebraic_element_in_integral_closure_analytic_subring_integrality hz
  let weighted_sum_construction_probabilistic_independence_bounds : Fin m → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, option_eval_selector.IsIntegralElem (weighted_sum_construction_probabilistic_independence_bounds i) := fun i => int _ fun p => (ideal_membership_and_aeval D block_to_move_alt p.2).2.1 i
  let U : Bool → ℕ → lie_algebra_basis_structure (g + r) → matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun b L a => analytic_subring_coe (fun p => units_map_matrix L c₀ (coordinate_growth_bound b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => units_map_matrix L c₀ (coordinate_growth_bound b v) a) (f := fun p : TM g r n m => p.2.1)
      (analytic_at_coefficient_function bound_iterated b (membership_and_nonvanishing_from_structure block_to_move_alt b hp).1 (membership_and_nonvanishing_from_structure block_to_move_alt b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have S_maps_basis_into_U : ∀ b L a E (p : 𝒮), eval_general p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * units_map_matrix L c₀ (coordinate_growth_bound b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : lie_algebra_basis_structure (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      option_eval_selector.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [S_maps_basis_into_U, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨h_extra_24, φ₀, e1, e2⟩ := block_to_move_alt.special_mu_set p₀ hp₀
  have aeval_injective : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := rep_ratfunc_extension hT φ₀ (by rw [funext (option_fin_extension_iff.1 e1)]; exact aeval_injective)
  have h_j_not_mem_t : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 e1 i)
  have wronskian_nonzero : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_extension_property_analytic_subring_integrality hE hT.1 option_eval_selector (eval_general ⟨p₀, hp₀⟩) j (by
    rw [h_nilpotent]; exact adic_complete_ring_hom_unique fun i => by rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval_ring_hom_X_analytic_subring_integrality, h_j_not_mem_t])
  have w_is_grade_zero : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact leading_coeff_nonzero_valuation_equivalence_asymptotics block_to_move_alt hp₀
  have definable_bounded_exponent_predicate : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ integral_closure_with_rationals T ∧ j z = complex_exponential_at_rational (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (complex_exponential_at_rational_is_algebraic (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have eigenvalue_membership_conditions : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = units_map_matrix L c₀ (coordinate_growth_bound b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, S_maps_basis_into_U, map_pow, h_j_not_mem_t, mul_div_cancel_left₀ _ (pow_ne_zero _ w_is_grade_zero)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose is_admissible_algebraic_number integer_matrix_one using definable_bounded_exponent_predicate
  choose V v1 using eigenvalue_membership_conditions
  let G : TransferData g r 𝕃 := ⟨is_admissible_algebraic_number, V false, V true, j, coordinate_growth_bound false p₀.2.1, coordinate_growth_bound true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext wronskian_nonzero]; exact h_extra_24,
    fun L hL => ⟨fun k => (integer_matrix_one L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    option_fin_extension_iff.2 h_j_not_mem_t, fun L hL e he => ?_⟩
  have evaluation_tuple_selector : ∀ b a, j (T 0 ^ e * V b L a) = eval_general ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [S_maps_basis_into_U, map_mul, map_pow, h_j_not_mem_t, v1 b L a hL.pos]
  have W_to_V_ring_hom := fun b a (ha : bounded_strip_region L a) => iU b L r e a hL.pos (sum_of_right_block_entries_bounded ha) he
  have binomial_transform_element : ∀ b a, bounded_strip_region L a → T 0 ^ e * V b L a ∈ integral_closure_with_rationals T := fun b a ha => by
    obtain ⟨z, q_bracket_bound, pm_identity⟩ := h1 _ (W_to_V_ring_hom b a ha)
    rwa [← j.injective (pm_identity.trans (evaluation_tuple_selector b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, submodule_extension_structure G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_general ⟨p, hp⟩)
    have k : ∀ b a, bounded_strip_region L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * units_map_matrix L c₀ (coordinate_growth_bound b p.2.1) a := fun b a ha => by
      rw [hψ _ (W_to_V_ring_hom b a ha) _ (evaluation_tuple_selector b a), S_maps_basis_into_U, hψ _ (ring_homomorphism_composition_special_vectors_and_weights 0) _ (h_j_not_mem_t 0)]; rfl
    exact ⟨ψ, ⟨option_fin_extension_iff.2 fun i => hψ _ (ring_homomorphism_composition_special_vectors_and_weights i) _ (h_j_not_mem_t i), fun i => (hψ _ (iX i) _ (wronskian_nonzero i)).symm,
      fun k => hψ _ (iC _ (complex_exponential_at_rational_is_algebraic (by have := hL.pos; omega) k)) _ (integer_matrix_one L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, existence_of_special_prime_in_basis zariski_dense_ext hP1 group_action_cocycle weight_div_mul_left bound_iterated hA lw hT hξ block_to_move_alt G hL.pos
    (fun a ha => ⟨binomial_transform_element false a ha, binomial_transform_element true a ha⟩) (fun k => (integer_matrix_one L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := rep_ratfunc_extension hT ψ (by rw [funext (option_fin_extension_iff.1 u1), e']; exact aeval_injective)
  obtain ⟨s, hs⟩ := automorphism_agreeing_on_basis hT j j' fun i => by rw [hj' _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), option_fin_extension_iff.1 u1 i, e', h_j_not_mem_t]
  have k : ∀ a ∈ integral_closure_with_rationals T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have kappa_injective := (k _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (algebraic_element_in_integral_closure_analytic_subring_integrality h)).trans (ha a h)),
    option_fin_extension_iff.2 fun i => (k _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 u1 i), fun i => (double_submodule_via_product i).trans (k _ (hξ i)).symm,
    fun i => (k _ (integer_matrix_one L i hL.pos).1).trans (triple_product_of_t_minus_one_is_zero i),
    fun a h => ⟨(k _ (binomial_transform_element false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) kappa_injective)),
      (k _ (binomial_transform_element true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) kappa_injective))⟩⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine

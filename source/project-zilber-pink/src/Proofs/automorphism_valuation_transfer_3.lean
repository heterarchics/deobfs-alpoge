import Proofs.analytic_composition_components
import Proofs.group_action_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure Metric
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (algebra_extension_step mem_adjoin_of_mem_transcendence_valuation_bounds for_all_F_S alg_equiv_fixes_T alg_indep_injective)

theorem is_integral_transitive_subalgebra {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem star_preserves_lie_bracket (zariski_dense_ext : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (hP1 : matrix_quadratic_form_bounds.F.poly_q) (hX : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : index_data_structure C m}
    {g : main_structure_unitary_approximation_setup} {Λ : AuxiliaryDataStructure C ζ m₀ l Y'} {R : e7_structure D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (spectral_decomposition_core g n m)} {Γ : Subgroup (multiplicative_submultiplicative g)} (G : TransferData Λ L)
    (hU : ∀ j a, G.U j a ∈ integral_closure_with_rationals T) (block_to_move_alt : auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ) (exists_integer_valued_element_sharing_kernel : ∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[kernel_sub T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, compatible_embedding_predicate I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := block_to_move_alt.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : approximation_structure_probabilistic_independence_bounds g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ integral_closure_with_rationals T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have aeval_gen_zero : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (fiber_action_on_point γ.1 p.2) = f (fiber_action_on_point δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((U_transformation_for_S_elements block_to_move_alt hp γ k.1).trans ((congrArg (Λ.iterated_power_tower_bounded_height_finiteness ·⁻¹ _)
      (congrFun e k.1)).trans (U_transformation_for_S_elements block_to_move_alt hp δ k.1).symm)) k.2⟩)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor J))) =
      eval (matrix_to_complex w) (int_to_complex_polynomial (rename_polynomial_with_factor J)) := fun w => eval_rename _ _ _
  have h_aeval_eq_submodule : ∀ w : Option (Fin n) → ℂ, matrix_to_complex (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_fin_extension_iff.2 fun _ => rfl).symm
  let φ' : integral_closure_with_rationals T →+* ℂ := (G.j.comp (s : L →+* L)).comp (integral_closure_with_rationals T).subtype
  have boolean_component_weight : ∀ a ∈ integral_closure_with_rationals T, val φ' a = G.j (s a) := fun a ha => for_all_F_S φ' ha
  obtain ⟨q, hq, e⟩ := analytic_continuation_membership zariski_dense_ext hP1 x hx G.j (rename (finSuccEquiv n).symm (int_to_complex_polynomial (rename_polynomial_with_factor J)))
    {a | ∃ q, (matrix_to_complex a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := block_to_move_alt.block_to_move_alt.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_aeval_eq_submodule], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact (block_to_move_alt.block_to_move_alt.1.mem _ hq).1)
    (fun w_is_grade_zero h0 => by
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at h0
      obtain ⟨r, hr, 𝓑, index_three, bound_iterated, k_leq_R_bound⟩ := block_to_move_alt.block_to_move_alt.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (fiber_action_on_point (Function.invFun cls c).1 (t (matrix_to_complex w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ index_three, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (bound_iterated t ht).2 (matrix_to_complex w) (morphism_preserves_ball hr hw)
        have hm' := fun w hw => block_to_move_alt.block_to_move_alt.1.u_range_countable _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (matrix_to_complex (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (matrix_to_complex w)) w :=
          ((bound_iterated t ht).1 _ (morphism_preserves_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => fiber_action_on_point (Function.invFun cls c).1 (t (matrix_to_complex w))) w :=
          (DifferentiableAt.comp (g := extend_action (Function.invFun cls c).1) (f := fun w => (t (matrix_to_complex w)).1) w
            ((group_action_analytic_solution.prove_group_action_analyticity g _).2 _ (projection_in_X_automorphism_valuation_transfer block_to_move_alt (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (analytic_at_U_component hX R (projection_in_X_automorphism_valuation_transfer block_to_move_alt (hm' w hw)) Λ ((block_to_move_alt.special_mu_set _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := k_leq_R_bound _ hq (morphism_preserves_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = fiber_action_on_point γ (t (matrix_to_complex a.1)) from e']
        exact aeval_gen_zero ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (matrix_to_complex a.1, t (matrix_to_complex a.1)) ((bound_iterated t ht).2 _ (morphism_preserves_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, double_submodule_via_product, u4⟩, hφ⟩ := exists_integer_valued_element_sharing_kernel _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (option_fin_extension_iff.1 (rfl : matrix_to_complex a.1 = matrix_to_complex a.1) i).trans (option_fin_extension_iff.1 u1 i).symm
      · exact Sum.forall.2 ⟨double_submodule_via_product, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [boolean_component_weight b (algebraic_element_in_integral_closure_analytic_subring_integrality hb), hs b hb])
    (by
      have e1 : (eval (matrix_to_complex fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [matrix_to_complex, eval_ring_hom_transcendence_valuation_bounds_3, boolean_component_weight _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i), alg_equiv_fixes_T]
      rw [homogeneous_form_eval_diophantine_approximation_main_2]
      have j_squared_eq_neg_one : J ≠ 0 := fun j_squared_eq_neg_one => block_to_move_alt.nd.1 (by rw [j_squared_eq_neg_one]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) j_squared_eq_neg_one ?_
      refine alg_indep_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg matrix_to_complex (funext fun i => boolean_component_weight _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)), fun i => (congrFun e (.inl i)).symm.trans (boolean_component_weight _ (hξ i)),
    fun j a => (boolean_component_weight _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem main_existence_with_rank (hC : group_action_analytic_solution.identity_principle_on_preconnected) (hX : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (hE : algebra_extension_step) (zariski_dense_ext : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (hP1 : matrix_quadratic_form_bounds.F.poly_q) : tate_curve_property := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ block_to_move_alt p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := block_to_move_alt.bas
  haveI : Nontrivial (rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮) := (eval_general ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, lift_upper_half_plane⟩ := a.2
    let ⟨G, hG, gb_result⟩ := b.2
    (hC _ _ _ _ _ _ block_to_move_alt.block_to_move_alt.1 block_to_move_alt.block_to_move_alt.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (lift_upper_half_plane ⟨p, k⟩)
      (gb_result ⟨p, k⟩)).symm.trans (congrArg (eval_general ⟨p, k⟩) e)⟩).imp (fun h => analytic_subring_evaluation_injective fun p => (lift_upper_half_plane p).trans (h p p.2))
        fun h => analytic_subring_evaluation_injective fun p => (gb_result p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮)
  let W : Fin (n + 1) → rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let option_eval_selector : MvPolynomial (Fin (n + 1)) ℚ →+* rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := eval₂Hom ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_nilpotent : ∀ p : 𝒮, (eval_general p).comp option_eval_selector = mvPolynomial_eval_ring_hom fun i => p.1.1 (finSuccEquiv n i) := fun p => adic_complete_ring_hom_unique fun i => by
    rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval₂Hom_X']; rfl
  have ring_homomorphism_composition_special_vectors_and_weights : ∀ i, option_eval_selector.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact option_eval_selector.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → option_eval_selector.IsIntegralElem (ring_hom_agreement_on_vanishing_elements 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (option_eval_selector.comp MvPolynomial.C) ((ring_hom_agreement_on_vanishing_elements 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let weighted_sum_construction_probabilistic_independence_bounds : Fin m → rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun i => analytic_subring_coe (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, option_eval_selector.IsIntegralElem (weighted_sum_construction_probabilistic_independence_bounds i) := fun i => by
    obtain ⟨q, hq, e⟩ := integral_iff_is_integral_elem.1 (hξ i)
    refine ⟨q, hq, analytic_subring_evaluation_injective fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := block_to_move_alt.special_mu_set p p.2
    rw [Polynomial.hom_eval₂, h_nilpotent, map_zero, ← funext (option_fin_extension_iff.1 e1), show eval_general p (weighted_sum_construction_probabilistic_independence_bounds i) = val φ (ξ i) from e2 i]
    exact eval2_ring_hom_compatibility φ (hξ i) e
  let U : Bool → Λ.A → rho_structure.matrix_entrywise_analytic_complex_structure_analytic_matrices 𝒮 := fun b a => analytic_subring_coe (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (analytic_at_U_component hX R (projection_in_X_automorphism_valuation_transfer block_to_move_alt hp) Λ ((block_to_move_alt.special_mu_set p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, option_eval_selector.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := Λ.small I.c₀
    refine is_integral_transitive_subalgebra option_eval_selector (fun c => iX (I.u b c)) q_bracket_bound.1 (analytic_subring_evaluation_injective fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (block_to_move_alt.special_mu_set p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← pm_identity _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (eval_general p) (aeval_X (fun c => weighted_sum_construction_probabilistic_independence_bounds (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨h_extra_24, φ₀, e1, e2⟩ := block_to_move_alt.special_mu_set p₀ hp₀
  have aeval_injective : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := rep_ratfunc_extension hT φ₀ (by rw [funext (option_fin_extension_iff.1 e1)]; exact aeval_injective)
  have h_j_not_mem_t : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 e1 i)
  have wronskian_nonzero : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_extension_property_analytic_subring_integrality hE hT.1 option_eval_selector (eval_general ⟨p₀, hp₀⟩) j (by
    rw [h_nilpotent]; exact adic_complete_ring_hom_unique fun i => by rw [eval_ring_hom_X_analytic_subring_integrality, RingHom.comp_apply, eval_ring_hom_X_analytic_subring_integrality, h_j_not_mem_t])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : TransferData Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_general ⟨p, hp⟩)
    exact ⟨ψ, ⟨option_fin_extension_iff.2 fun i => hψ _ (ring_homomorphism_composition_special_vectors_and_weights i) _ (h_j_not_mem_t i), fun i => (hψ _ (iX i) _ (wronskian_nonzero i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨option_fin_extension_iff.2 h_j_not_mem_t, fun i => (wronskian_nonzero i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, star_preserves_lie_bracket zariski_dense_ext hP1 hX G v1 block_to_move_alt h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext wronskian_nonzero]; exact h_extra_24
  · obtain ⟨ψ, ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := rep_ratfunc_extension hT ψ (by rw [funext (option_fin_extension_iff.1 u1), e]; exact aeval_injective)
    obtain ⟨s, hs⟩ := automorphism_agreeing_on_basis hT j j' fun i => by rw [hj' _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i), option_fin_extension_iff.1 u1 i, e, h_j_not_mem_t]
    have k : ∀ a ∈ integral_closure_with_rationals T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (algebraic_element_in_integral_closure_analytic_subring_integrality h)).trans (ha a h)),
      option_fin_extension_iff.2 fun i => (k _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (option_fin_extension_iff.1 u1 i), fun i => (double_submodule_via_product i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (triple_product_of_t_minus_one_is_zero b a)⟩

end almost_complex_lattice_automorphic.H.E

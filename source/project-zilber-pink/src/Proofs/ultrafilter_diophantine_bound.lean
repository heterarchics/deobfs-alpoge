import Proofs.analytic_composition_components
import Proofs.gauss_sum_multiplicativity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (iff_analytic_integral ring_hom_preserves_algebraic_set pred_tendsto_exists decay_positive_tendsto_zero imaginary_axis_tendsto_imag eventually_in_set_gauss_sum_identities)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : index_data_structure C m} {g : main_structure_unitary_approximation_setup} {R : e7_structure D g}

theorem product_norm_inequality_automorphism_valuation_transfer {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : vec_2 D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ product_norm_ratio_sum D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (spectral_decomposition_core g n m)} {Γ : Subgroup (multiplicative_submultiplicative g)} (hX : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (h : auxiliary_structure_for_height_bound I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → approximation_structure_probabilistic_independence_bounds g (Fin m)} (B : analytic_section_into_set S r y β)
include h B

theorem componentwise_property (i : Fin m) : analytic_function_algebraic_dependence r y fun u => (β u).2 i := iff_analytic_integral.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.special_mu_set _ (B.2 u hu)
    rw [show zero_t r y u = _ from a, show (β u).2 i = _ from b i]
    exact matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O k k' => matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (ring_hom_preserves_algebraic_set φ (h.bas.2 i)) O
      (fun c => by simpa only [fin_succ_equiv_apply] using k (finSuccEquiv n c)) k'⟩
include hX
theorem structure_map_satisfaction (Λ : AuxiliaryDataStructure C ζ m₀ l Y') (j : Bool) (a : Λ.A) : analytic_function_algebraic_dependence r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := Λ.small I.c₀
  have k := fun u hu => (h.special_mu_set _ (B.2 u hu)).1.2 j
  exact iff_analytic_integral.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (analytic_at_U_component hX R (projection_in_X_automorphism_valuation_transfer h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.monic_poly_root_in_integral_closure (q_bracket_bound.1.map (eval_ring_hom_transcendence_valuation_bounds_3 _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ (fun c => (k u hu).2.2 c ▸ (iff_analytic_integral.1 (componentwise_property h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (pm_identity _ (k u hu).1 (k u hu).2.1 a))⟩
theorem tendsto_composed_path_at_boundary {j : Bool} {b : vec_2 D.n ℝ} (hb : structure_good_function D (fun u => R.pt j (β u).1) b) {f : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (imaginary_axis_tendsto_imag.eventually eventually_in_set_gauss_sum_identities).mono fun _ u =>
    ((h.special_mu_set _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem ultralimit (weight_div_mul_left : trivial_function_construction) (pu : matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence) : parametric_extension_lemma := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β affine_transform M ⟨⟨T₀, hT, A, _, mem_A_zero_iff, h1⟩, h2, h3⟩ h P i =>
    ⟨componentwise_property h (P.commutator_x i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => pred_tendsto_exists pu (componentwise_property h (P.commutator_x i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (decay_positive_tendsto_zero hz hs)
  have pt := (imaginary_axis_tendsto_imag.eventually eventually_in_set_gauss_sum_identities).mono fun x u => h.special_mu_set _ ((P.commutator_x i).2 _ u)
  have submonoid_element_is_nonsingular : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_aeval φ h.bas.2, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_aeval φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, structure_good_function D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ proportional_entries_from (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_composed_path_at_boundary hX h (P.commutator_x i) hb ((base_three_property_automorphism_valuation_transfer C).jet_implies c)) ((ha _).mul (tendsto_composed_path_at_boundary hX h (P.commutator_x i) hb ((base_three_property_automorphism_valuation_transfer C).jet_implies _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (base_three_property_automorphism_valuation_transfer C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := weight_div_mul_left D C
    have : ∀ j, ∃ b, structure_good_function D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.one_point_determinant_nonzero i j (by
      have e := submonoid_element_is_nonsingular (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [mem_A_zero_iff t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (product_norm_inequality_automorphism_valuation_transfer hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := inverse_smul (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (submonoid_element_is_nonsingular (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (base_three_property_automorphism_valuation_transfer C).model.Z_F_family b hb.1
  obtain ⟨c, a3, a_le_t_minus_invR_times_J_with_Q⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using submonoid_element_is_nonsingular (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans a_le_t_minus_invR_times_J_with_Q)

end almost_complex_lattice_automorphic.H.E

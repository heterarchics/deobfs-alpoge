import Proofs.davenport_construction
import Proofs.normalized_height_bounds
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem algebraic_element_over_subfield {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem summability_iff_tendsto_ratio {S : number_field_growth_data} {z : is_real_vector S} :
    germ_eval_ring_hom S z ∈ S.o ↔ Tendsto (fun m => @recursive_sequence_def _ (S.product_sum_eval m) (z m) / S.h m) S.𝒰 (𝓝 0) := germ_in_ideal_iff_tendsto_zero
theorem bounded_by_implies_big_O {S : number_field_growth_data} {z : is_real_vector S} {C : ℝ} (h : ∀ m, @recursive_sequence_def _ (S.product_sum_eval m) (z m) ≤ C * S.h m) : germ_eval_ring_hom S z ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2 :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem main_result_assembled_ultrametric_germ_davenport (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (par : auxiliary_system_transfer) (Z_F_family : bijective_exponent_construction) : full_main_implication := by
  classical
  intro h0 sz u1 intro_hypothesis_12 flow cons_vector matrix_factorization_bound_theta_galois_valuation_bounds tan valuation_root_prop exists_valuation _ g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (sz g) (tan g)) (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (valuation_root_prop g) (good g))
    (show chain_threshold_structure fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨algebraic_element, sz⟩, tan⟩, ⟨valuation_root_prop, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : subspace_data_structure D E V θ, ht p.y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⟨s, c, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ ackermann_bound_by_A iterate_ack_four_le_ack_six => ?_⟩
    choose c' hc' using ((graded_alg_hom_iterated g r M _ 𝒯 hg).off T a_le_t_minus_invR_times_J_with_Q.1).2
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := height_module_rank_nonneg k iterate_ack_four_le_ack_six
    refine (hC (s, fun o => if theta_series_lie_algebra.co M T (o, c o) = 0 then c' o else c o, {j | theta_series_lie_algebra.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, bound_iterated, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg k_leq_R_bound, if_neg ((card_le_two_pow_T μ hμ).trans_ne k_leq_R_bound), card_le_two_pow_T μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have ev_negation_identity := fun m => height_module_rank_nonneg _ (p m).wt
  have q0 : ∀ m, 0 < normalized_log_discriminant_height_bounds_and_theta_series_approximation (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(ev_negation_identity m).1, (ev_negation_identity m).2.1, (ev_negation_identity m).2.2]
  have height_of_evaluation := fun a C a0 ha => analytic_vanishing_tendsto (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : number_field_growth_data := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).product_sum_eval, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    height_of_evaluation _ 1 (fun m => add_nonneg (ev_negation_identity m).1 (ev_negation_identity m).2.2.le) fun m => by linarith [(ev_negation_identity m).2.1]⟩
  obtain ⟨k₀, k₁, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := Z_F_family r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, eigenvector_equation 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ extended_siegel_domain g r := fun m => (p m).special_mu_set.1
  have integrable_fderiv_smul := fun m c => constructed_element_in_field (fun e => (valuation_root_prop r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => co_none_eq (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : coefficient_sum_type g r M ⊕ (algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = combined_gauge_map c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, integrable_fderiv_smul m c₀ j⟩, fun _ _ => rfl⟩
  have variable_radius_two : ∀ o c m, (z (.inl (o, c)) m : ℂ) = theta_series_lie_algebra.co M (p m).T (o, c) / theta_series_lie_algebra.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, combined_gauge_map, Sum.elim_inl]
  have root_of_unity_or_theta : ∀ c m, (z (.inl (none, c)) m : ℂ) = growth_factor_growth_sequence_moments M (c₀ none) (delta_i (p m).T) c := fun c m => by
    rw [variable_radius_two, cn, cn, growth_factor_growth_sequence_moments]
  have trace_zero_sl2_subalgebra : ∀ c, germ_eval_ring_hom S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (summability_iff_tendsto_ratio.2 (height_of_evaluation (fun m => recursive_sequence_def (z (.inl (none, c)) m)) |algebraic_element| (fun m => normalized_log_height_nonneg_ultrametric_germ_davenport _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : separating_model_data g M × separating_model_data g M → (p m).k,
        ∀ c, (y c : ℂ) = rational_theta_series M (delta_i (p m).T) c.1 / rational_theta_series M (delta_i (p m).T) c.2 :=
      ⟨fun c => ⟨rational_theta_series M (delta_i (p m).T) c.1 / rational_theta_series M (delta_i (p m).T) c.2, by
        have := integrable_fderiv_smul m (fun _ => c.2) (.inl (none, c.1))
        rwa [combined_gauge_map, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [root_of_unity_or_theta, hy, growth_factor_growth_sequence_moments])]
    exact (component_height_bounded_by_tuple_height y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(ev_negation_identity m).2.1]) (add_nonneg (ev_negation_identity m).1 (ev_negation_identity m).2.2.le) (abs_nonneg _)))
  have ring_hom_agreement_on_vanishing_elements : ∀ a (h : ∀ m, a ∈ (p m).k), germ_eval_ring_hom S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (algebraic_element_over_subfield k₀ (((degree_sequence S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have mk_indexed_function : ∀ m o, poly_size_bound M (delta_i (p m).T) (c₀ o) (cross_block_apply (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (co_gaussian_formula (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := matrix_factorization_bound_theta_galois_valuation_bounds g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (delta_i (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (cross_block_apply (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (mk_indexed_function m o)
    (fun c => ⟨root_of_unity_or_theta c m, by rw [variable_radius_two, co_gaussian_formula (hT m).1, co_gaussian_formula (hT m).1, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W left_kernel_of_one_minus_eps using cons_vector g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let data_bundle_almost_complex_lattice_automorphic : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) (algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => toroidal_decomposition_data M 𝔲 (p m).T,
    fun m => (p m).t, fun m => omega_d_existence_definition (c₀ none) (p m).T (p m).k⟩
  have L : germ_data_structure data_bundle_almost_complex_lattice_automorphic (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, root_of_unity_or_theta, hA, fun m c₁ => left_kernel_of_one_minus_eps c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).weight_ker_subgroup (none, c) :))
      fun h => (p m).ne none (((p m).weight_ker_subgroup _).2 h), ring_hom_agreement_on_vanishing_elements _ fun m => (p m).ζ, trace_zero_sl2_subalgebra⟩
  have hg := fun m => schmidt_subspace_height_bound_ultrametric_germ_davenport (c₀ := c₀) h0 (p m).special_mu_set.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, data_bundle_almost_complex_lattice_automorphic.gen j = germ_eval_ring_hom S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (separating_model_data g M) := ⟨c₀ none⟩
  refine L.fin (L.integral_at_top tan matrix_factorization_bound_theta_galois_valuation_bounds h4 hM u1 u4 (fun a ha => double_submodule_via_product.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => triple_product_of_t_minus_one_is_zero x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, height_of_evaluation _ 1 (fun m => (ev_negation_identity m).2.1) fun m => by linarith [(ev_negation_identity m).1, (ev_negation_identity m).2.2]⟩
    (fun j m m' h h' => h (((p m).weight_ker_subgroup j).2 (((p m').weight_ker_subgroup j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 intro_hypothesis_12 exists_valuation flow tan
    E.toSubfield (fun a ha => ring_hom_agreement_on_vanishing_elements a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).perturbed_matrix (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact double_submodule_via_product.ge (bounded_by_implies_big_O fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => recursive_sequence_def (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : data_bundle_almost_complex_lattice_automorphic.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (summability_iff_tendsto_ratio (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, ht_eq_sum (z · m), Finset.sum_div]
  · have e : ∀ T : triplet_structure (g + r), combined_gauge_map c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = combined_gauge_map c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (a_le_t_minus_invR_times_J_with_Q (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport

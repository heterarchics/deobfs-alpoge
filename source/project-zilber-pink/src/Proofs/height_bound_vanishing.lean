import Proofs.automorphic_transfer_hypotheses_3
import Proofs.asymptotic_main_assembly
import Proofs.polynomial_vanishing_invariance

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open Matrix Complex matrix_quadratic_form_bounds Filter Topology theta_series_lie_algebra theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {ι κ : Type}

theorem height_of_finite_family_nonneg [Fintype κ] {k : vector_field_and_frame_conditions} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => normalized_log_height_nonneg_ultrametric_germ_davenport (y i)).trans (ultrametric_germ_davenport.ht_eq_sum y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem iff_decomposition {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : valid_params_probabilistic_independence_bounds x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, hom_preserves_smul p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def constrained_solution_set_height_bound_number_field (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (triplet_structure (g + r)) :=
  {p ∈ extended_siegel_domain g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem existence_of_exponents_and_polynomials (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (c₀ : optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M) {T₀ : triplet_structure (g + r)} (h : T₀ ∈ extended_siegel_domain g r) : ∃ (e : Fin D.n → optional_ordered_pair r → ℤ)
    (φ : Fin D.n → MvPolynomial (coefficient_sum_type g r M ⊕ Fin D.n) ℤ), (∀ i, eigenvector_equation 𝔲 (e i)) ∧ ∀ T, (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) →
      valid_params_probabilistic_independence_bounds (fun i => aeval (combined_gauge_map c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → optional_ordered_pair r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T kernel_nonzero => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [quadratic_form_via_standard_basis, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (kernel_nonzero o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have h_exp_conj_bounds : D.θ T i = ∏ k, theta_series_lie_algebra.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have shift_two : ∏ k : coefficient_sum_type g r M, theta_series_lie_algebra.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (theta_series_lie_algebra.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, combined_gauge_map, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (kernel_nonzero _), zpow_natCast, Finset.prod_div_distrib, h_exp_conj_bounds, shift_two]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem local_constancy_of_coordinates (transfer_integral_closure : orbit_stabilizer_axioms) {D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M}
    {ψ : triplet_structure (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → valid_params_probabilistic_independence_bounds (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : triplet_structure (g + r)}
    (hT : T ∈ constrained_solution_set_height_bound_number_field D 𝒢 a) (ne : ∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) {S : triplet_structure r} (h1 : Δ.IsSymm) (h2 : delta_i Δ = 0) (h3 : S.IsSymm)
    (le_add_dup : local_section_membership_in_twisted 𝔲 (constrained_solution_set_height_bound_number_field D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (perturbed_matrix T Δ S s))) F = 0) {Y : Type}
    {e : Y → optional_ordered_pair r → ℤ} (he : ∀ χ, eigenvector_equation 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map c₀ e (perturbed_matrix T Δ S s) j = combined_gauge_map c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := theta_proportionality transfer_integral_closure g r M 𝔲 D ⊤ (constrained_solution_set_height_bound_number_field D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := perturbed_co_factorization (M := M) hT.1 h1 h2 h3
  have relation_monotone_zero_level : ∀ o c, Differentiable ℂ fun s => theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiable_ultrametric_germ_davenport hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 le_add_dup (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (relation_monotone_zero_level o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [perturbed_at_zero_s]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (iff_decomposition (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem derivation_preserves_vanishing_height_bound_number_field (flow : analytic_ideal_preservation) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (degree_sequence 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (degree_sequence 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ structure_morphism_data δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (col_defect_vanishes : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace col_defect_vanishes : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (col_defect_vanishes m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ structure_morphism_data δ := Sum.rec (fun i => constant_sequence_in_subring (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => subring_membership_gives_germ_deriv (tr j) (.of_forall fun m => hasDerivAt_pi.1 (col_defect_vanishes m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((col_defect_vanishes m).mono
    fun s h => h.differentiableAt)) rfl (col_defect_vanishes m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem iterate_set_finite {Y : Type} [Fintype Y] [Fintype ι] {S : number_field_growth_data} {D : quaternion_structure S (optional_ordered_pair r) (matrix_quadratic_form_bounds.separating_model_data g M) Y} {T : ℕ → triplet_structure (g + r)} {𝒟} (L : germ_data_structure D T 𝒟)
    (hD : D.base_change_data) [Nonempty (matrix_quadratic_form_bounds.separating_model_data g M)] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) (exists_valuation : rank_factorization_dichotomy) (flow : analytic_ideal_preservation) (tan : coefficient_differentiability_property g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), degree_sequence S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, degree_sequence S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : triplet_structure (g + r)) (Z : triplet_structure r), Δ.IsSymm → delta_i Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (coefficient_sum_type g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (combined_gauge_map D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) Δ Z s) j = combined_gauge_map D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.index_type_constructor h0 intro_hypothesis_12 exists_valuation
  obtain ⟨Δ, G⟩ := L.perm_from_sum_elim tan δ
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, tr⟩ := L.main_result_step_one G h1 h2
  have ci := fun m => evaluation_composition_identity_ultrametric_germ_davenport D.c₀ D.e (L.mem m) (G.1 m) (one_point_weighted_sum_probabilistic_independence_bounds m)
  have ev := derivation_preserves_vanishing_height_bound_number_field flow δ (fun a ha => quaternion_structure.derivation_vanishes_on_k0 δ (hK a ha)) (fun i => quaternion_structure.derivation_vanishes_on_k0 δ (ha i)) (x := fun m => matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := shifted_value D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => unit_eigenvalue_nonzero (L.mem m).2 _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (L.ne m o))).mono
      fun s hs => ode_submodule_invariance _ _ (L.mem m) (G.1 m) (one_point_weighted_sum_probabilistic_independence_bounds m) (L.cons_vector_def m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (coefficient_sum_type g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id inv_apply_2) f) = aeval (Sum.elim (a m) (combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have group_action_jet_inverse_transfer : (fun s m => combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) (Δ m) (Z m) s) j) ∈ structure_morphism_data δ := by
    simp only [← ci]
    exact tr (inv_apply_2 j)
  have := subring_membership_gives_germ_deriv (d := 0) group_action_jet_inverse_transfer (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (one_point_weighted_sum_probabilistic_independence_bounds m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [perturbed_at_zero_s, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [perturbed_at_zero_s, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (E_g_eq_algebraMap (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (E_g_eq_algebraMap (L.l χ))).trans this)

theorem uniform_height_bound_for_large_k (𝔞 : main_hypotheses_bundle_automorphic_transfer_framework_3) (sz : ratio_height_bound_height_bounds_and_theta_series_approximation) (u1 : beta_representation_prop) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) (flow : analytic_ideal_preservation) (cons_vector : height_bounds_and_theta_series_approximation.frame_orthogonality_property) (matrix_factorization_bound_theta_galois_valuation_bounds : matrix_factorization_bound_height_bounds_and_theta_series_approximation) (tan : auxiliary_condition_b) (valuation_root_prop : theta_alpha_integrality_condition)
    (exists_valuation : rank_factorization_dichotomy) : height_bound_for_varieties := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.base_data_prop
  have graded_alg_hom_iterated := 𝔞.b.ps_val_galois
  refine theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (sz g) (tan g)) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (valuation_root_prop g) (good g))
    (show chain_threshold_structure fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨algebraic_element, sz⟩, tan⟩, ⟨valuation_root_prop, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : subspace_data_structure D ⊥ (constrained_solution_set_height_bound_number_field D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 a_le_t_minus_invR_times_J_with_Q ⟨s, c, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ ackermann_bound_by_A iterate_ack_four_le_ack_six => ?_⟩
    subst hV
    have pow_four_le_two_pow := height_of_finite_family_nonneg α
    choose c' hc' using ((graded_alg_hom_iterated g r M _ 𝒯 hg).off T a_le_t_minus_invR_times_J_with_Q.1).2
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := height_module_rank_nonneg k iterate_ack_four_le_ack_six
    refine (hC (s, fun o => if theta_series_lie_algebra.co M T (o, c o) = 0 then c' o else c o, {j | theta_series_lie_algebra.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, bound_iterated, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg k_leq_R_bound, if_neg ((card_le_two_pow_T μ hμ).trans_ne k_leq_R_bound), card_le_two_pow_T μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have four_arg_typed_product := fun m => height_of_finite_family_nonneg (α m)
  have ev_negation_identity := fun m => height_module_rank_nonneg _ (p m).wt
  have q0 : ∀ m, 0 < normalized_log_discriminant_height_bounds_and_theta_series_approximation (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(ev_negation_identity m).1, (ev_negation_identity m).2.1, (ev_negation_identity m).2.2, four_arg_typed_product m]
  have height_of_evaluation := fun a C a0 ha => analytic_vanishing_tendsto (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : number_field_growth_data := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).product_sum_eval, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    height_of_evaluation _ 1 (fun m => add_nonneg (ev_negation_identity m).1 (ev_negation_identity m).2.2.le) fun m => by linarith [(ev_negation_identity m).2.1, four_arg_typed_product m]⟩
  obtain ⟨k₀, k₁, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := Z_F_family r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := existence_of_exponents_and_polynomials D c₀ (p 0).special_mu_set.1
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
    obtain ⟨y, hy⟩ : ∃ y : matrix_quadratic_form_bounds.separating_model_data g M × matrix_quadratic_form_bounds.separating_model_data g M → (p m).k,
        ∀ c, (y c : ℂ) = rational_theta_series M (delta_i (p m).T) c.1 / rational_theta_series M (delta_i (p m).T) c.2 :=
      ⟨fun c => ⟨rational_theta_series M (delta_i (p m).T) c.1 / rational_theta_series M (delta_i (p m).T) c.2, by
        have := integrable_fderiv_smul m (fun _ => c.2) (.inl (none, c.1))
        rwa [combined_gauge_map, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [root_of_unity_or_theta, hy, growth_factor_growth_sequence_moments])]
    exact (component_height_bounded_by_tuple_height y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(ev_negation_identity m).2.1, four_arg_typed_product m]) (add_nonneg (ev_negation_identity m).1 (ev_negation_identity m).2.2.le) (abs_nonneg _)))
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
  let data_bundle_almost_complex_lattice_automorphic : quaternion_structure S (optional_ordered_pair r) (matrix_quadratic_form_bounds.separating_model_data g M) (algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => toroidal_decomposition_data M 𝔲 (p m).T,
    fun m => (p m).t, fun m => omega_d_existence_definition (c₀ none) (p m).T (p m).k⟩
  have L : germ_data_structure data_bundle_almost_complex_lattice_automorphic (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, root_of_unity_or_theta, hA, fun m c₁ => left_kernel_of_one_minus_eps c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).weight_ker_subgroup (none, c) :))
      fun h => (p m).ne none (((p m).weight_ker_subgroup _).2 h), ring_hom_agreement_on_vanishing_elements _ fun m => (p m).ζ, trace_zero_sl2_subalgebra⟩
  have hg := fun m => schmidt_subspace_height_bound_ultrametric_germ_davenport (c₀ := c₀) h0 (p m).special_mu_set.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, data_bundle_almost_complex_lattice_automorphic.gen j = germ_eval_ring_hom S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (matrix_quadratic_form_bounds.separating_model_data g M) := ⟨c₀ none⟩
  refine iterate_set_finite L (L.integral_at_top tan matrix_factorization_bound_theta_galois_valuation_bounds h4 hM u1 u4 (fun a ha => double_submodule_via_product.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => triple_product_of_t_minus_one_is_zero x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, height_of_evaluation _ 1 (fun m => (ev_negation_identity m).2.1) fun m => by linarith [(ev_negation_identity m).1, (ev_negation_identity m).2.2, four_arg_typed_product m]⟩
    (fun j m m' h h' => h (((p m).weight_ker_subgroup j).2 (((p m').weight_ker_subgroup j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 intro_hypothesis_12 exists_valuation flow tan
    (fun a ha => ring_hom_agreement_on_vanishing_elements a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => E_g_eq_algebraMap (S := S) (hα · i) ▸ u1.ge (summability_iff_tendsto_ratio.2
      (height_of_evaluation (fun m => recursive_sequence_def (α m i)) 1 (fun m => normalized_log_height_nonneg_ultrametric_germ_davenport _) fun m => by linarith [(ev_negation_identity m).1, (ev_negation_identity m).2.1, (ev_negation_identity m).2.2, component_height_bounded_by_tuple_height (α m) i])))
    fun m Δ Y a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => local_constancy_of_coordinates 𝔞.l.orbit_stabilizer_axioms_2 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).perturbed_matrix (fun f hf => ?_) pp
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
    · rw [mul_div_assoc, mul_div_assoc, ultrametric_germ_davenport.ht_eq_sum (z · m), Finset.sum_div]
  · have e : ∀ a (T : triplet_structure (g + r)), aeval (Sum.elim a (combined_gauge_map c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (combined_gauge_map c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (a_le_t_minus_invR_times_J_with_Q _ fun m => (e _ _).trans ((iff_decomposition (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds

import Proofs.analytic_precomp_derivative
import Proofs.analytic_invariant_measure
import Proofs.local_lie_structure

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Metric MvPolynomial augmented_filter_structure Function
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym restrict_upper matrix_analytic_on matrix_fderiv algebraic_dependence_symmetric_matrix_foundation eval_mod_p)

theorem prop_to_sign (j : six_condition_conjunction_structure) {G : ℕ} {m : Type} [Fintype m] {U : matrix_quadratic_form_bounds.good_uniformization_hypotheses.proper_analytic_action_data G m} {v1} {C : matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_connection_data U v1} (h : theta_series_lie_algebra.good_uniformization_hypotheses.normalization_structure U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.tower_fixed_subgroup (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1 v) = ((ε γ : ℤ) : ℂ) • (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ γ.1 * C.tower_fixed_subgroup v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.tower_fixed_subgroup v = 0
  · exact ⟨1, fun γ v boolean_component_weight => by rw [z _ (U.u_range_countable γ γ.2 v boolean_component_weight).1, z v boolean_component_weight, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, boolean_component_weight, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.tower_fixed_subgroup (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1 v) = ((ε : ℤ) : ℂ) • (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ γ.1 * C.tower_fixed_subgroup v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G, matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ (γ * δ) = matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ γ * matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v boolean_component_weight
  rw [Subgroup.coe_mul, (((j.prove_group_action_analyticity _ _).2 _ (U.unit_sum_preservation_hypothesis_r3 δ δ.2 v boolean_component_weight)).2.2.2 _).2, e γ _ (U.u_range_countable δ δ.2 v boolean_component_weight).1, e δ v boolean_component_weight, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.tower_fixed_subgroup v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem injective_fderiv_sum_elim {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (analyticAt_sum_elim (constant_matrix_analytic _ h) (constant_matrix_analytic _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (fderiv_precomp_composition _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (fderiv_precomp_composition _ (h _) w'))), i' (_root_.funext fun p => (fderiv_precomp_composition _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (fderiv_precomp_composition _ (h' _) w')))]
end
theorem pullback_along_injection {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {index_map_2 : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : algebraic_dependence_symmetric_matrix_foundation W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ index_map_2 v ∘ ι = ξ (v ∘ ι)) : algebraic_dependence_symmetric_matrix_foundation W' index_map_2 fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v boolean_component_weight => by
    rw [← p.2 _ (e v boolean_component_weight).1, eval_mod_p, eval_mod_p, Polynomial.map_map, ← (e v boolean_component_weight).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem zero_function_analytic_functions_and_invariant_measures {E d : Type} {W : Set E} {ξ : E → d → ℂ} : algebraic_dependence_symmetric_matrix_foundation W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [eval_mod_p]⟩

section
variable {g r L M M' : ℕ} {B : augmented_filter_structure g} {G : automorphic_data_structure_automorphic_transfer_framework B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : matrix_quadratic_form_bounds.good_uniformization_hypotheses.proper_analytic_action_data (g + r) m₁} (mu : theta_series_lie_algebra.good_uniformization_hypotheses.is_good_uniformization U₁) (indicator_nnreal_module_map_teichmuller : U₁.Γ = theta_series_lie_algebra.star_preserves_lie_bracket g r L)
  {a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂} (pair_relation_preserves_integrality : group_action_analytic_solution.compatible_polynomial_data G.c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation) {U : group_action_analytic_solution.proper_analytic_action_data ⟨Fin G.c.N, Fin B.D.n, B.D.tag_of M, G.c.Ω, a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, B.D.filter_add_step B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem e_is {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem graph_is_open {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (continuous_linear_map_pi_proj Sum.inl).continuous).inter (h'.preimage (continuous_linear_map_pi_proj Sum.inr).continuous)
include mu pair_relation_preserves_integrality in
theorem ac (γ : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data) {v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    group_action_analytic_solution.extend_action γ v = Sum.elim (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1.1 (v ∘ .inl)) (group_action_analytic_solution.extend_action (g := ⟨_, _, _, _, a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ h.2
  (action_via_norm G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((group_action_analytic_solution.extend_action_on_domain _ m).trans (pair_relation_preserves_integrality.1 _ _).1).symm)
def p_is_unit : group_action_analytic_solution.proper_analytic_action_data G.to_transfer_data (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := graph_is_open U₁.isOpen U.isOpen
  unit_sum_preservation_hypothesis_r3 _ _ v h := ⟨mu.mem _ h.1, U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ h.2⟩
  u_range_countable γ _ v h := by
    rw [ac mu pair_relation_preserves_integrality γ h]
    have bound_iterated := U₁.u_range_countable _ (indicator_nnreal_module_map_teichmuller.ge γ.1.2) _ h.1
    have k_leq_R_bound := U.u_range_countable γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨bound_iterated.1, k_leq_R_bound.1⟩, congrArg₂ Sum.elim bound_iterated.2 k_leq_R_bound.2⟩
  analytic v h := analyticAt_sum_elim (constant_matrix_analytic _ (U₁.analytic _ h.1)) (constant_matrix_analytic _ (U.analytic _ h.2))
  derivative_injectivity v h := (U₁.derivative_injectivity _ h.1).elim fun _ i₁ => (U.derivative_injectivity _ h.2).elim fun _ i₂ => ⟨_, injective_fderiv_sum_elim (U₁.analytic _ h.1) (U.analytic _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := U₁.proper _ (hK.image (continuous_linear_map_pi_proj Sum.inl).continuous)
    obtain ⟨K₂, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := U.proper _ (hK.image (continuous_linear_map_pi_proj Sum.inr).continuous)
    refine ⟨_, ?_, (k_leq_R_bound.prod le_two_pow_T).image e_is, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨bound_iterated hp.1, block_matrix_assembly hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := card_le_two_pow_T _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, abs_le_one_cases⟩ := poly_struct_invariance _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, indicator_nnreal_module_map_teichmuller.le c1⟩, δ), trivial, (_, _), ⟨c2, abs_le_one_cases⟩, (ac mu pair_relation_preserves_integrality (⟨γ, indicator_nnreal_module_map_teichmuller.le c1⟩, δ) h).symm⟩
theorem sum_chart_separated (sep : group_action_analytic_solution.good_element_structure_valuation_integral_closure_convergence U) : group_action_analytic_solution.good_element_structure_valuation_integral_closure_convergence (p_is_unit mu indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, abs_le_one_cases⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, indicator_nnreal_module_map_teichmuller.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 abs_le_one_cases).trans
    (ac mu pair_relation_preserves_integrality (⟨γ, indicator_nnreal_module_map_teichmuller.le c1⟩, δ) h).symm)⟩
theorem sum_chart_preconnected_exists {P₁ P} (hP₁ : theta_series_lie_algebra.good_uniformization_hypotheses.ideal_is_prime_zero_locus U₁ P₁) (hP : group_action_analytic_solution.ideal_is_prime_zero_locus U P) (cn : IsPreconnected U.Ω) (ne : (p_is_unit mu indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ).Ω.Nonempty) : ∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus (p_is_unit mu indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ) P := by
  set V := p_is_unit mu indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v boolean_component_weight =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, boolean_component_weight, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ e_is.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have analytic : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v boolean_component_weight =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.analytic v boolean_component_weight)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, boolean_component_weight, n⟩ := n
    exact (analytic q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc boolean_component_weight ((((analytic p v boolean_component_weight).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds boolean_component_weight)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, bound_iterated, k_leq_R_bound⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, boolean_component_weight.1, rfl⟩ p hp))))
    obtain ⟨v₂, card_le_two_pow_T, block_matrix_assembly⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, boolean_component_weight.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨bound_iterated, card_le_two_pow_T⟩, (congrArg₂ Sum.elim k_leq_R_bound block_matrix_assembly).trans (Sum.elim_comp_inl_inr y)⟩
def approx_const {c₀} (X : theta_series_lie_algebra.good_uniformization_hypotheses.chart_data_structure g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : group_action_analytic_solution.analytic_connection_data U v₂) (h_mu_eq : C.μ = 1) (gb_result : ∀ γ, ∀ v ∈ U.Ω, C.tower_fixed_subgroup (group_action_analytic_solution.extend_action γ v) = group_action_analytic_solution.coord_is_special ℂ γ * C.tower_fixed_subgroup v)
    (hε : ∀ γ : theta_series_lie_algebra.star_preserves_lie_bracket g r L, ∀ v ∈ X.U.Ω, X.C.tower_fixed_subgroup (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ γ.1 * X.C.tower_fixed_subgroup v)) :
    group_action_analytic_solution.analytic_connection_data (p_is_unit X.mu X.indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ) (Sum.elim v₁ v₂) where
  tower_fixed_subgroup v := fromBlocks (X.C.tower_fixed_subgroup (v ∘ .inl)) 0 0 (C.tower_fixed_subgroup (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  matrix_analytic := differentiableOn_fromBlocks (fun i k _ h => constant_matrix_analytic _ (X.C.matrix_analytic i k _ h.1)) fun i k _ h => constant_matrix_analytic _ (C.matrix_analytic i k _ h.2)
  r_equivariance_under_sl2z γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, representation_matrix_fromBlocks, fromBlocks_mul, ac X.mu pair_relation_preserves_integrality γ h, smul_mul_assoc, ← hε _ _ h.1, ← (pair_relation_preserves_integrality.1 γ.2 0).2]
    exact congrArg _ (gb_result _ _ h.2)⟩
  flag v h := by
    have bound_iterated := X.C.flag _ h.1
    have k_leq_R_bound : _ * bounded_degree_condition_witness_weighted_valuation.map _ * _ * _ = _ := C.flag _ h.2
    rw [(pair_relation_preserves_integrality.2 _).2] at k_leq_R_bound
    change (1 - fromBlocks _ 0 0 _) * G.bounded_degree_condition_witness_weighted_valuation.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, one_sub_fromBlocks, one_sub_fromBlocks, fromBlocks_mul, fromBlocks_mul, fromBlocks_mul, k_leq_R_bound, ← fromBlocks_toBlocks (X.C.tower_fixed_subgroup _), bound_iterated]
    simp [fromBlocks_multiply]
  isOpen := graph_is_open X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  p_adic_lift_bound _ h := injective_fderiv_sum_elim (X.U.analytic _ (X.C.sub h.1)) (U.analytic _ (C.sub h.2)) (X.C.p_adic_lift_bound _ h.1) (C.p_adic_lift_bound _ h.2)
  analytic_on_nhd_2 := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  matrix_analytic_on_2 k := k.rec (fun k => differentiableOn_fromBlocks (fun i l _ h => constant_matrix_analytic _ (X.C.matrix_analytic_on_2 k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => differentiableOn_fromBlocks (fun _ _ => analyticOnNhd_const) fun i l _ h => constant_matrix_analytic _ (C.matrix_analytic_on_2 k i l _ h.2)
  conn v h w := by
    have bound_iterated := X.C.conn _ h.1 (w ∘ .inl)
    have k_leq_R_bound := C.conn _ h.2 (w ∘ .inr)
    simp only [h_mu_eq, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at bound_iterated k_leq_R_bound ⊢
    rw [fderiv_fromBlocks, show matrix_fderiv ℂ (fun y => X.C.tower_fixed_subgroup (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => fderiv_precomp_composition _ (X.C.matrix_analytic i k _ (X.C.sub h.1)) w).trans bound_iterated, show matrix_fderiv ℂ (fun y => C.tower_fixed_subgroup (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => fderiv_precomp_composition _ (C.matrix_analytic i k _ (C.sub h.2)) w).trans k_leq_R_bound, ← fromBlocks_mul, Fintype.sum_sum_type]
    simp only [← fderiv_precomp_composition _ (analyticAt_pi_iff.1 (X.U.analytic _ (X.C.sub h.1)) _), ← fderiv_precomp_composition _ (analyticAt_pi_iff.1 (U.analytic _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, p_is_unit]
  etale_nonvanishing_coefficient := by
    rintro (l | l)
    exacts [pullback_along_injection Sum.inl_injective (X.C.etale_nonvanishing_coefficient l) fun _ h => ⟨h.1, rfl⟩, pullback_along_injection Sum.inr_injective (C.etale_nonvanishing_coefficient l) fun _ h => ⟨h.2, rfl⟩]
  alg_dependence := by
    rintro (k | k) (i | i) (l | l)
    exacts [pullback_along_injection Sum.inl_injective (X.C.alg_dependence k i l) fun _ h => ⟨h.1, rfl⟩, zero_function_analytic_functions_and_invariant_measures, zero_function_analytic_functions_and_invariant_measures, zero_function_analytic_functions_and_invariant_measures, zero_function_analytic_functions_and_invariant_measures, zero_function_analytic_functions_and_invariant_measures, zero_function_analytic_functions_and_invariant_measures,
      pullback_along_injection Sum.inr_injective (C.alg_dependence k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem opaque_theorem_analytic_functions_and_invariant_measures (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) : analytic_continuation_property_automorphic_transfer_framework_3 := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := prop_to_sign j X.full X.indicator_nnreal_module_map_teichmuller
  obtain ⟨G, rfl⟩ := character_extension_from_conjunction a x j g r L M B ε
  obtain ⟨a₂, ρ₂, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := distance_on_geodesic_line G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, cancellation_mod_three⟩ := group_action_analytic_solution.support_function_set hB.model hz.2 n0
  obtain ⟨U, hΓ, sym_implies, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have commutator_maps_B_to_L := G.c.bij.2 _ hz.2
  have double_poly_map : G.c.cd z.2 ∈ U.Ω := sym_implies ▸ ⟨commutator_maps_B_to_L.1, by rwa [Set.mem_preimage, commutator_maps_B_to_L.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, double_poly_map⟩
  obtain ⟨f, hf⟩ := im _ double_poly_map
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = matrix_quadratic_form_bounds.F.proportional_entries_from θ k₀ (G.c.pt v) k := fun v boolean_component_weight =>
    ⟨Finset.prod_ne_zero_iff.1 (sym_implies.subset boolean_component_weight).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, inverse_twelve_k_sq, h_mu_eq, gb_result⟩ := existence_of_invariant_measure_C x.ch x.aut j.intertwining_smul x.mod x.growth_rate_existence B.D G.c M a₂ ρ₂ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ double_poly_map hf
  exact ⟨G, p_is_unit X.mu X.indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ, _, approx_const pair_relation_preserves_integrality hΓ X m1 C h_mu_eq gb_result hε, Prod.ext (matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv hz.1.1) commutator_maps_B_to_L.2.1, rfl, sum_chart_separated X.mu X.indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ sep,
    sum_chart_preconnected_exists X.mu X.indicator_nnreal_module_map_teichmuller pair_relation_preserves_integrality hΓ X.zero_set_periodic_point_existence hP cn ⟨Sum.elim (restrict_upper z.1) (G.c.cd z.2), m1, double_poly_map⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun inverse_twelve_k_sq p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end automorphic_transfer_framework.A

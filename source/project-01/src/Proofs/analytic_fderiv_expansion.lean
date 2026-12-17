import Proofs.local_analytic_factorization
import Proofs.schwarz_pick_form_properties
import Proofs.directional_deriv_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace second_order_fderiv_expansion
variable {m n N : ℕ} {J : Type}

theorem F_b_relation {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : nondegenerate_analytic_point p₁ (τ y)) (pt_second_component : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    correction_direction p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      correction_direction p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -correction_direction p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y pt_second_component.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (pt_second_component.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (zero_not_in_domain_I.perm_from_sum_elim i _ _).2 fun u => ?_
  have h1 := (zero_not_in_domain_I.perm_from_sum_elim i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (zero_not_in_domain_I.perm_from_sum_elim i Y₁ _).1 rfl u
  have h3 := zero_not_in_domain_I.schwarz_form_vanishes_at_x (zero_not_in_domain_I.inner_self_pos (zero_not_in_domain_I.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize correction_direction p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize correction_direction p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change zero_not_in_domain_I.tangent_space_structure (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem nilpotent_ideal_membership {G ξ : J → hermitian_complex_structure N} {p Y : E n → E N} {y : E n} (i : nondegenerate_analytic_point p y) (c : p y ∈ span_set G)
    (sp : ∀ w, polynomial_evaluation_pairing G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, polynomial_evaluation_pairing G (p y) (Y y) j + eval (p y) (ξ j) = 0) : joint_kernel_condition G ξ (p y) (Y y - fderiv ℂ p y (correction_direction p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (correction_direction p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [polynomial_evaluation_pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := zero_not_in_domain_I.inv_2 one_ne_zero c.1 (Y y - fderiv ℂ p y (correction_direction p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((zero_not_in_domain_I.perm_from_sum_elim i Y _).1 rfl u)

theorem parametrized_family_existence {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end second_order_fderiv_expansion

open second_order_fderiv_expansion in
theorem push_analyticity_implication_chain : full_hypothesis_bundle_spectral_sl2_analytic → push_analyticity_and_scaling → push_condition_satisfiable → prop_via := by
  intro o pa perm_cond_apply σ J J' _ _ p U G G' P hc G₁ g f₁ component_2 hg y unit_is_type_valued Z ε X ε₁ ψ v μ ν pj h_epsilon_2 mp n_complement hμ hν
  obtain ⟨w, hw⟩ := perm_cond_apply σ J J' p U G G' P hc G₁ g f₁ component_2 hg y unit_is_type_valued Z ε X ε₁ ψ v μ ν pj h_epsilon_2 mp n_complement hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ component_2 hg y unit_is_type_valued
  refine ⟨((o.Box_g6_eval.1 _ _ _ _ _ _ X ε₁ h_epsilon_2).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : refined_local_solution_data (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (tuple_l_a_P_Q_R σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.c_prime_is_valid _).1 (Z.c_prime_is_valid z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.c_prime_is_valid z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, pos_def_preserved⟩ : ∃ (c' : refined_local_solution_data σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (tuple_l_a_P_Q_R σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (h_epsilon_2.c_prime_is_valid _).1 (X.c_prime_is_valid (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.c_prime_is_valid _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ pos_def_preserved, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y unit_is_type_valued).matrix_factorization_consequence ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.trace_product_vanishing_contraction _ _ _ _).1.2 h0.2.1)).1
  have h_intro_68 : local_map_composition_spectral_sl2_analytic (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have bound_card_product_function_space : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (n_complement i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have card_complement_singleton_eq_d : ContinuousAt (local_map_composition_spectral_sl2_analytic (ψ i) c c') (c z) := by
    rw [ContinuousAt, h_intro_68]
    exact (c'.continuousAt pos_def_preserved.2.1.1).tendsto.comp bound_card_product_function_space
  have algebra_extension_property_valuation_approximation_main : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := bound_card_product_function_space.eventually (directional_deriv_poly_homogeneous.normalized_domain_open pos_def_preserved)
  have psi_analytic := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have val_in_ring_of_int : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) psi_analytic.1 a0
  have im : nondegenerate_analytic_point p₁ (local_map_composition_spectral_sl2_analytic (ψ i) c c' (c z)) := by
    rw [h_intro_68]
    exact pos_def_preserved.2.1.2.self_of_nhds.1
  obtain ⟨pt_second_component, s, as, e_operator_linear_combination⟩ := (o.analytic_ratio_divisor _ _ _ p₁ _ _ _ im val_in_ring_of_int).1 card_complement_singleton_eq_d psi_analytic.2.1.1 (by
    filter_upwards [hp.2, algebra_extension_property_valuation_approximation_main, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have matrix_from_vector_analytic_approximation_and_hat_transform : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      psi_analytic.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have coefficient_inl : AnalyticAt ℂ (fun y' => Y₁ (local_map_composition_spectral_sl2_analytic (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [h_intro_68]; exact pos_def_preserved.2.2.1) pt_second_component
  have mem_bot_filter : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (local_map_composition_spectral_sl2_analytic (ψ i) c c' y')) (c z) := ((as.inv e_operator_linear_combination.self_of_nhds.1).smul matrix_from_vector_analytic_approximation_and_hat_transform).sub coefficient_inl
  have property_N := (o.analytic_ratio_divisor _ _ _ p₁ _ _ _ im mem_bot_filter).2 pt_second_component (by
    filter_upwards [hp.2, algebra_extension_property_valuation_approximation_main, e1, e_operator_linear_combination, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (directional_deriv_poly_homogeneous.theta_eq_zero_on_span h_epsilon_2.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (property_N.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, algebra_extension_property_valuation_approximation_main, e1, e_operator_linear_combination.eventually_nhds, hY.2.2.2, pt_second_component.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r pt_second_component as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (nilpotent_ideal_membership a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [parametrized_family_existence (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (F_b_relation (τ := local_map_composition_spectral_sl2_analytic (ψ i) c c') Y₁ (correction_direction p₀ Y y') _ l.2.1.2.self_of_nhds.1 pt_second_component as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (local_map_composition_spectral_sl2_analytic (ψ i) c c') y' (-correction_direction p₀ Y y') + -correction_direction p₁ Y₁ (local_map_composition_spectral_sl2_analytic (ψ i) c c' y')) t.symm

end ideal_saturation_main_theorems.spectral_sl2_analytic

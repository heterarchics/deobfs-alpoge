import Proofs.manifold_chart_structure

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace least_value_vanishing
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) {y : E n}

theorem respects_aeq {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop f' y := by
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin, h.fderiv_eq]

theorem local_invariant_linearity {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.vec_val_eq_is_prop (fun z => f₁ z - f₂ z + f₃ z) y = G.vec_val_eq_is_prop f₁ y - G.vec_val_eq_is_prop f₂ y + G.vec_val_eq_is_prop f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, primrec_list_int_get j (fun z => f₁ z - f₂ z + f₃ z) y = primrec_list_int_get j f₁ y - primrec_list_int_get j f₂ y + primrec_list_int_get j f₃ y := fun j => by
    simp only [primrec_list_int_get, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, power_basis_from_adjoin j (fun z => f₁ z - f₂ z + f₃ z) y = power_basis_from_adjoin j f₁ y - power_basis_from_adjoin j f₂ y + power_basis_from_adjoin j f₃ y := fun j => by
    simp only [power_basis_from_adjoin, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem cont_diff_at_composition_with_e {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem cont_diff_at_pairing_smooth {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((cont_diff_at_composition_with_e G h).prodMk hf)

theorem integral_sum {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem cont_diff_at_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem padic_alg_cl_nat_cast (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (eval_composed_with_w_is_zero j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • eval_composed_with_w_is_zero j) v) := by
  rw [show ∑ j, θ j • (eval_composed_with_w_is_zero j ∘L A) = (∑ j, θ j • eval_composed_with_w_is_zero j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.h_gamma_equivariant A _)).symm

theorem index_type_constructor [FiniteDimensional ℂ V] (e1 : derivative_identities_axioms) (e2 : equivariant_derivative_axiom) (opaque_ten_hypothesis_implication_chain : complex_differentiability_characterization) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → sq_matrix n}
    {θ lattice_height_bound : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : local_smooth_frame_condition g θ (τ y)) (p₀ : local_smooth_frame_condition g₀ lattice_height_bound y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (eval_composed_with_w_is_zero j ∘L fderiv ℝ τ z) - ∑ j, lattice_height_bound z j • eval_composed_with_w_is_zero j + fderiv ℝ ψ z) :
    G.vec_val_eq_is_prop (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.vec_val_eq_is_prop f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (cont_diff_at_pairing_smooth G (integral_sum p.self_of_nhds.1 fun j => contDiffAt_const (c := eval_composed_with_w_is_zero j)) hf')
  have a := ((((opaque_ten_hypothesis_implication_chain n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((opaque_ten_hypothesis_implication_chain n V G).1 g₀ lattice_height_bound _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := local_invariant_linearity G s2 (cont_diff_at_pairing_smooth G (integral_sum p₀.self_of_nhds.1 fun j => contDiffAt_const (c := eval_composed_with_w_is_zero j)) sf) (cont_diff_at_pairing_smooth G (cont_diff_at_fderiv hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (eval_composed_with_w_is_zero j ∘L fderiv ℝ τ y)) (G.vec_val_eq_is_prop f y) = _ := (congrArg _ ((respects_aeq G hf).trans d1)).trans (padic_alg_cl_nat_cast G _ _ _)
  rw [respects_aeq G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← padic_alg_cl_nat_cast, ← h.1]

end least_value_vanishing
open least_value_vanishing

theorem hypothesis_chain_implication_spectral_sl2_analytic : extended_hypotheses_spectral_sl2_analytic_3 → representation_cocycle_condition_under_homeomorphism → derivation_difference_smoothness_under_homeomorphism := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he coroot_commutes_with_other_e ⟨η, hη⟩
  have root_of_mapped_polynomial := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he coroot_commutes_with_other_e).1.right
  have tau : ∀ {c₀ : refined_local_solution_data n Z₀.M} {c : refined_local_solution_data n Z.M} {x}, complex_differentiable_chart c₀ → complex_differentiable_chart c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (lift_2 Φ c ∘ c₀.symm) (c₀ x) ∧ (lift_2 Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.poly_q n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have val_le_sup : locally_smooth_on_charts (G.bundle_endomorphism_rep fun x => G.e (η x)) := (C.ring_hom_valuation_descend n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, lattice_height_bound, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (cont_diff_at_composition_with_e G (((integral_sum (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := eval_composed_with_w_is_zero j)).clm_comp (cont_diff_at_fderiv t1)).sub
      (integral_sum p₀.self_of_nhds.1 fun j => contDiffAt_const (c := eval_composed_with_w_is_zero j))).add (cont_diff_at_fderiv q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.ring_hom_valuation_descend n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) a, locally_smooth_on_charts (G.bundle_endomorphism_rep a) → ∀ s c, smooth_chart_with_positive_determinant c → ∀ z ∈ c.target,
      G.rep (K.ι (K.lift_operator a s)) c z = G.bundle_endomorphism_rep a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.lift_operator a s) = _ from funext ((C.operator_lift_algebra n V G Z K).1 a l s)]
    exact (((C.ring_hom_valuation_descend n V G Z).2.1 c h z m).1 a).2.1 _
  have h_complex_diff_bound : ∀ {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) s c, complex_differentiable_chart c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (pull_map Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.ring_hom_valuation_descend n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have sum_is_type_fn : ∀ {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) s c, smooth_chart_with_positive_determinant c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.vec_val_eq_is_prop (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.lift_operator fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, lattice_height_bound, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (lift_2 Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (lift_2 Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((lift_2 Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (lift_2 Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (lift_2 Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.poly_q n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (pullback_linear_form η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ val_le_sup t c₀ s₀ z a, ((C.ring_hom_valuation_descend n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (pullback_linear_form η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : local_smooth_frame_condition (pull_map Z.g c) θ ((lift_2 Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := index_type_constructor G C.weighted_finsupp_sum_def C.E2 C.E8 (ξ := pullback_linear_form η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (sum_is_type_fn K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← h_complex_diff_bound K _ c h _ y₁, ← (pl _).self_of_nhds, root_of_mapped_polynomial, ← h_complex_diff_bound K₀ s c₀ h₀ _ y₀, ← (sum_is_type_fn K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← respects_aeq G w', ← (sum_is_type_fn K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [clifford_module_structure.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end ideal_saturation_main_theorems.spectral_sl2_analytic

import Proofs.good_valuation_transfer
import Proofs.wronskian_transcendence_2

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology derivation_frame_existence MeasureTheory
open Filter hiding map
namespace ideal_saturation_main_theorems.B

theorem ambient_hypotheses_imply_bounded_valuation_condition : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_valuation_with_parameters_prop := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z _ hp hp₂
  have vanishing_lifting := o.cone_finite_set_vanishing
  have h_denom := o.root_sep_bounds
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, theta_function_transformation_theta_function_analytic_lattice, hT⟩ := o.prop_finite_descent _ _ _ _ _ E _ G' hp.fg_implies_finite_span
  refine ⟨T, theta_function_transformation_theta_function_analytic_lattice, fun A τ₁ y₁ G₁ galois_group_eq P₁ P₃ fg bounded_growth_subalgebra hτ hy _ hG' hP _ => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have sum_is_type_fn := (hT A _ galois_group_eq inj (fun t ht => ⟨⟨t, bounded_growth_subalgebra ht⟩, rfl⟩) hG').2.1
  subst hP hG'
  let j : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp A.val
  have moment_generating_function (f : exponential_map_posdef N' A) : eval₂ (algebraMap E L) z (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) z f := eval₂_map _ _ _ _
  have localization_at_prime_derivation_existence_localization : A₀ ≤ A := hr.gen ▸ Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hy i ▸ (y₁ i).2)
  have h_cross_ratio : IsTranscendenceBasis k (Sum.elim (fun i => algebraMap E L (τ i)) η) := by
    convert (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 (hb.basis.sumElim_comp hg.basis) using 1
    ext (i | i) <;> rfl
  have one' (β : Fin q) (t : Fin (m + 1)) : ∃ c : NNReal, ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (V : ℕ → Set ((Fin p → ℂ) × (Fin r × Fin n → ℂ)))
      (w : ℕ → (Fin p → ℂ) × (Fin r × Fin n → ℂ) → Fin N' → ℂ), valid_local_branch τ₁ U Φ →
      (∀ i, MeasurableSet (V i) ∧ ∀ s ∈ V i, s.1 ∈ U ∧ AnalyticAt ℂ (w i) s ∧ eval₂ (Φ s.1 : A →+* ℂ) (w i s) (P₁.h β) ≠ 0 ∧
        (∀ᶠ s' in 𝓝 s, is_pull_family (gen galois_group_eq) (Φ s'.1 : A →+* ℂ) (w i s')) ∧ ∀ i', ∀ s' ∈ V i', ∀ u : ℂ, s'.1 = s.1 → w i' s' = u • w i s → i' = i ∧ s' = s) →
      ∑' i, ∫⁻ s in V i, ‖P₁.eval_2 (Φ s.1 : A →+* ℂ) β (w i s) (fun a => fderiv ℂ (w i) s (0, Pi.single a 1)) * Φ s.1 (one_2 y₁ t ^ κ)‖ₑ ^ 2 ≤ c := by
    by_cases hz : P₁.h β = 0
    · refine ⟨0, fun U Φ V w _ hV => ?_⟩
      have : ∀ i, V i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun s hs => ((hV i).2 s hs).2.2.1 (by rw [hz, eval₂_zero])
      simp [this]
    obtain ⟨h1, h2, h3⟩ := hp.hom β
    obtain ⟨v1, -, v3⟩ := hp.val β fun u => hz (map_injective _ inj (u.trans (map_zero _).symm))
    have e0 : 0 < e' := hp.pos
    let ψ : Fin r × Fin n → exponential_map_posdef N' A := fun v => P₁.ψ β v.1 (S β v.1 v.2)
    have hh : (P₁.h β).IsHomogeneous e' := .of_map inj h1
    have hgm : ∀ s, (derivation_wronskian_transcendence.block_map e' (P₁.u β) ψ s).IsHomogeneous e' := by
      rintro (s | _ | s)
      · have := (isHomogeneous_X A s.1).mul (isHomogeneous_X_pow (R := A) s.2 (e' - 1))
        rwa [Nat.add_sub_cancel' e0] at this
      · exact .of_map inj h2
      · exact .of_map inj ((h3 s.1).2 _)
    have h0 : eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 := moment_generating_function _ ▸ v1
    let ρ₀ : MvPolynomial _ A →ₐ[k] L := aevalTower j fun s => eval₂ (j : A →+* L) z (derivation_wronskian_transcendence.block_map e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β)
    have tower_hom_comp_constants_is_phi (c : A) : ρ₀ (C c) = j c := aevalTower_C _ _ _
    have tower_hom_on_variables (s) : ρ₀ (X s) = eval₂ (j : A →+* L) z (derivation_wronskian_transcendence.block_map e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β) := aevalTower_X _ _ _
    have sj := ρ₀.rangeRestrict_surjective
    have fr : IsFractionRing ρ₀.range L := by
      refine derivation_wronskian_transcendence.lift_fraction_ring _ (fun u => ?_) _ ?_ hp.top
      · have := hr.lift_fraction_ring
        obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective A₀ u
        exact ⟨_, ⟨_, tower_hom_comp_constants_is_phi ⟨a', localization_at_prime_derivation_existence_localization a'.2⟩⟩, _, ⟨_, tower_hom_comp_constants_is_phi ⟨b', localization_at_prime_derivation_existence_localization b'.2⟩⟩, map_div₀ _ _ _⟩
      · rintro _ ⟨i, i', rfl⟩
        refine ⟨_, ⟨_, tower_hom_on_variables (.inl (i, i'))⟩, _, ⟨_, tower_hom_on_variables (.inl (i', i'))⟩, ?_⟩
        simp only [derivation_wronskian_transcendence.block_map, Sum.elim_inl, eval₂_mul, eval₂_pow, eval₂_X]
        by_cases z0 : z i' = 0
        · simp [z0]
        · field_simp
    have rho0_fg : ρ₀.range.FG := by
      have f1 : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 fg
      have f2 : Algebra.FiniteType k (MvPolynomial (Fin N' × Fin N' ⊕ Option (Fin r × Fin n)) A) := f1.trans inferInstance
      exact (Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ sj)
    let ζ : Fin p ⊕ Fin r × Fin n → ρ₀.range := fun s => ρ₀.rangeRestrict (Sum.elim (fun i => C (τ₁ i)) (fun v => X (.inr (some v))) s)
    have term_one_x (i) : (ζ (.inl i) : L) = algebraMap E L (τ i) := (tower_hom_comp_constants_is_phi _).trans (congrArg _ (hτ i))
    have total_scale (v) : (ζ (.inr v) : L) = (P₁.span_2 (A.val : A →+* E)).scaled_y0 (algebraMap E L) β z v.1 (S β v.1 v.2) := (tower_hom_on_variables _).trans (congrArg₂ _ (moment_generating_function _).symm (moment_generating_function _).symm)
    have dt : ρ₀ (X (.inr none)) * (Matrix.of fun s s' => D s (ζ s')).det = ω := by
      rw [derivation_wronskian_transcendence.main_existence_theorem_homogeneous_approximation_4 _ fun s i => (congrArg (D s) (term_one_x i)).trans (hg.dual s (.inl i)), ← v3]
      exact congrArg₂ _ ((tower_hom_on_variables _).trans (congrArg₂ _ (moment_generating_function _).symm (moment_generating_function _).symm)) (congrArg _ (Matrix.ext fun s s' => congrArg (D _) (total_scale s')))
    have d0 := right_ne_zero_of_mul (dt ▸ hg.ne)
    obtain ⟨D', d1, d2⟩ := derivation_wronskian_transcendence.extend_derivations_to_adjoin D (fun s => ζ s) d0
    have gram_matrix_analysis_matrix_tools : j (one_2 y₁ t) = algebraMap E L (one_2 y t) := by
      refine Fin.cases ((map_one j).trans (map_one _).symm) (fun i => ?_) t
      exact congrArg (algebraMap E L) (hy i)
    obtain ⟨c, hc⟩ := h_denom k L _ ρ₀.range ζ D' (ρ₀.rangeRestrict (X (.inr none) * C (one_2 y₁ t ^ κ))) rho0_fg (derivation_wronskian_transcendence.integrality_gluing (o.derivation_axioms_2 k L).1 D _ _ h_cross_ratio hg.dual d0) d1 fun O hO => by
      obtain ⟨u, u1, primrec_snd_unpair⟩ := hg.reg t O hO
      refine ⟨u, u1, ?_⟩
      rw [← d2, ← dt, mul_right_comm, map_mul, map_mul O.valuation (Matrix.det _)] at primrec_snd_unpair
      refine le_of_eq_of_le (congrArg _ ?_) (le_of_mul_le_mul_right primrec_snd_unpair (zero_lt_iff.2 ((map_ne_zero _).2 d0)))
      change ρ₀ _ = _
      rw [map_mul, tower_hom_comp_constants_is_phi, map_pow, gram_matrix_analysis_matrix_tools]
    refine ⟨c, derivation_wronskian_transcendence.index_type_constructor (e := e') (P₁.h β) (P₁.u β) ψ τ₁ _ (is_pull_family (gen galois_group_eq)) (fun _ _ g => g.1) _ sj (fun φ w g kronecker_delta_index Q elliptic_curve_axioms => ?_) c hc⟩
    obtain ⟨s, f, f1, f2⟩ := derivation_wronskian_transcendence.scaled_polynomial hh hgm Q
    have pair_three_eq_not : eval₂ (j : A →+* L) z f = 0 := (f2 L _ z h0).symm.trans (mul_eq_zero_of_left (congrArg Subtype.val elliptic_curve_axioms) _)
    have pair_four_eq_and := vanishing_lifting _ _ A E _ _ galois_group_eq f inj sum_is_type_fn ((hp.build_monic_poly.2 _ _ (f1.map _)).2 ((moment_generating_function f).trans pair_three_eq_not)) ℂ φ w g
    exact (mul_eq_zero.1 ((f2 ℂ φ w kronecker_delta_index).trans pair_four_eq_and)).resolve_right (pow_ne_zero _ kronecker_delta_index)
  choose c hc using one'
  obtain ⟨B, hB⟩ := derivation_wronskian_transcendence.lift_concat (X := (Fin p → ℂ) × (Fin r × Fin n → ℂ)) κ c
  refine ⟨B, fun U Φ V w β hU hV => le_of_eq_of_le ?_ (hB V β (fun b i s => P₁.eval_2 (Φ s.1 : A →+* ℂ) b (w i s) fun a => fderiv ℂ (w i) s (0, Pi.single a 1))
    (fun t s => Φ s.1 (one_2 y₁ t)) (fun i t => ?_) fun b t => ?_)⟩
  · simp only [one_2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, norm_one, one_pow]
  · refine (ContinuousOn.aemeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) (hV i).1).enorm.pow_const 2
    obtain ⟨a1, a2, a3, -⟩ := (hV i).2 s hs
    have phi_is_analytic (c : A) : AnalyticAt ℂ (fun u : (Fin p → ℂ) × (Fin r × Fin n → ℂ) => (Φ u.1 : A →+* ℂ) c) s :=
      AnalyticAt.comp (g := fun u => Φ u c) (hU.2.1 c _ a1) analyticAt_fst
    exact (derivation_wronskian_transcendence.jacobian_ratio_continuous phi_is_analytic a2 _ _ _ a3 _).mul ((phi_is_analytic _).continuousAt.pow κ)
  · simp only [← map_pow]
    refine hc b t U Φ (fun i => {s ∈ V i | β i = b}) w hU fun i => ⟨(hV i).1.inter (.const _), fun s hs => ?_⟩
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := (hV i).2 s hs.1
    exact ⟨a1, a2, hs.2 ▸ a3, a_le_t_minus_invR_times_J_with_Q, fun i' s' h' => iterated_double_bound_ackermann_five i' s' h'.1⟩

end ideal_saturation_main_theorems.B

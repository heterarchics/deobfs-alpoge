import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.analytic_vanishing_selection_2
import Proofs.period_matrix_proportionality

namespace transcendence_period_bounds.B.G

open Filter Topology Matrix MvPolynomial transcendence_period_bounds.quadratic_form_identities
variable {I ν ι A : Type} [Fintype I] [Fintype ν] [Fintype ι] [AddCommGroup A] {π : (ν → ℂ) →+ A}
  {f : (ν → ℂ) → ι → ℂ}

omit [Fintype ι] in
theorem preimage_finite_countable_analytic_vanishing_selection (d : nonvanishing_near_zero_period_matrix_proportionality π) {T : Set A} (t : T.Finite) : (π ⁻¹' T).Countable := by
  rw [← Set.biUnion_preimage_singleton]
  refine t.countable.biUnion fun y _ => ?_
  have : DiscreteTopology (π ⁻¹' {y}) := discreteTopology_subtype_iff.2 fun x m => by
    rw [inf_principal_eq_bot]
    have k : Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_sub_right x).tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z a => sub_ne_zero.2 a⟩
    filter_upwards [k.eventually d] with z a b
    exact a (by rw [map_sub, show π z = y from b, show π x = y from m, sub_self])
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem ratio_set_image_finite (e : quadratic_form_identities.padic_data π f) {R : Set ℂ} (r : R.Finite) (j : ι) :
    (π '' {w | f w j ≠ 0 ∧ ∀ i, f w i / f w j ∈ R}).Finite := by
  choose! g hg using fun y (h : ∃ w, divisibility_constraints_full.complex_scalar_proportional y (f w)) => h
  refine ((Set.Finite.pi' fun _ : ι => r).image fun y => π (g y)).subset ?_
  rintro _ ⟨w, ⟨a, b⟩, rfl⟩
  have p : divisibility_constraints_full.complex_scalar_proportional (fun i => f w i / f w j) (f w) :=
    ⟨(f w j)⁻¹, inv_ne_zero a, funext fun i => div_eq_inv_mul ..⟩
  exact ⟨_, b, (e.inj _ _).1 (relation_transitive_period_matrix_proportionality (relation_symmetric_period_matrix_proportionality (hg _ ⟨w, p⟩)) p)⟩

omit [Fintype I] in
theorem zero_locus_finite_analytic_vanishing_selection {P : MvPolynomial (Option I) ℂ} {t : I → ℂ} {z : ℂ} (h : eval (fun o => o.elim z t) P ≠ 0) :
    {z | eval (fun o => o.elim z t) P = 0}.Finite := by
  have k : ∀ z, (aeval (fun o : Option I => o.elim Polynomial.X fun i => Polynomial.C (t i)) P).eval z =
      eval (fun o => o.elim z t) P := fun z => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    congr 2
    funext o
    cases o <;> simp
  simp only [← k] at h ⊢
  exact Polynomial.finite_setOf_isRoot fun o => h (by rw [o, Polynomial.eval_zero])

theorem finite_range_hom_vanishes (δ : (I → ℂ) →+ A) (h : (Set.range δ).Finite) (x : I → ℂ) : δ x = 0 := by
  have : Finite δ.range := h
  have n : (Nat.card δ.range : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := congrArg Subtype.val (card_nsmul_eq_zero' (x := δ.rangeRestrict ((Nat.card δ.range : ℂ)⁻¹ • x)))
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n] at this
  exact this

theorem analytic_factorization_implies_linear_relation (e : quadratic_form_identities.padic_data π f) (μ : (I → ℂ) →+ A) {τ : (I → ℂ) → I → ℂ} (a : AnalyticAt ℂ τ 0)
    (d : HasFDerivAt τ (ContinuousLinearMap.id ℂ _) 0) {P : MvPolynomial (Option I) ℂ} (n : P ≠ 0)
    (h : ∀ᶠ x in 𝓝 0, ∀ w i j, π w = μ x → f w j ≠ 0 →
      eval (fun o => o.elim (f w i / f w j) (τ x)) P = 0) :
    ∃ M : Matrix ν I ℂ, ∀ x, μ x = π (M *ᵥ x) := by
  obtain ⟨O, hO, nhds_eventually, adjoint_action_eigenvalue_bounds⟩ := eventually_nhds_iff.1 (h.and a.eventually_analyticAt)
  have st : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (I → ℂ) : (I → ℂ) →L[ℂ] I → ℂ) 0 := by
    have := a.hasStrictFDerivAt
    rwa [d.fderiv] at this
  obtain ⟨r, poly_f, hr⟩ := Metric.mem_nhds_iff.1 (st.map_nhds_eq_of_equiv ▸ image_mem_map (nhds_eventually.mem_nhds adjoint_action_eigenvalue_bounds))
  obtain ⟨x₀, m₀, z, hz⟩ : ∃ x ∈ O, ∃ z, eval (fun o => o.elim z (τ x)) P ≠ 0 := by
    by_contra! k
    refine n (funext_set (fun o => o.elim Set.univ fun i => Metric.ball (τ 0 i) r) (fun o => ?_) fun y m => ?_)
    · cases o
      exacts [Set.infinite_univ, infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ poly_f)]
    obtain ⟨x, p, q⟩ := hr ((dist_pi_lt_iff poly_f).2 fun i => m (some i) trivial : y ∘ some ∈ Metric.ball _ _)
    have := k x p (y none)
    rw [q, show (fun o : Option I => o.elim (y none) (y ∘ some)) = y from funext fun o => by cases o <;> rfl]
      at this
    rw [this, map_zero]
  have cubic_polynomial_derivation_existence_localization := zero_locus_finite_analytic_vanishing_selection hz
  have cone_eval_polynomial_analytic : ∀ i j, ∀ x ∈ O, ∀ w, f w j ≠ 0 → AnalyticAt ℂ (fun p : (I → ℂ) × (ν → ℂ) =>
      eval (fun o => o.elim (f p.2 i / f p.2 j) (τ p.1)) P) (x, w) := fun i j x m w k => by
    have ratio_sequence := (ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ e.diff.differentiableOn w trivial).comp
      (x := (x, w)) analyticAt_snd
    refine AnalyticAt.aeval_mvPolynomial (fun o => ?_) P
    cases o
    · exact (analyticAt_pi_iff.1 ratio_sequence i).div (analyticAt_pi_iff.1 ratio_sequence j) k
    · exact analyticAt_pi_iff.1 ((hO x m).2.comp (x := (x, w)) analyticAt_fst) _
  let S₀ := (π.comp (AddMonoidHom.snd (I → ℂ) _)).eqLocus (μ.comp (AddMonoidHom.fst _ (ν → ℂ)))
  obtain ⟨w₀, hw⟩ := e.surjective_cover (μ x₀)
  obtain ⟨T, param_power, hT⟩ : ∃ T : Set A, T.Finite ∧ ∀ b, (0, b) ∈ S₀.topologicalClosure → π b ∈ T := by
    refine ⟨_, (Set.finite_iUnion (ratio_set_image_finite e cubic_polynomial_derivation_existence_localization)).image (· - π w₀), fun b m => ⟨π (b + w₀), ?_, by simp⟩⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (b + w₀))
    refine Set.mem_iUnion.2 ⟨j, _, ⟨hj, fun i => ?_⟩, rfl⟩
    have m' := add_mem m (S₀.le_topologicalClosure (show (x₀, w₀) ∈ S₀ from hw))
    rw [Prod.mk_add_mk, zero_add] at m'
    have ev : ∀ᶠ p : (I → ℂ) × (ν → ℂ) in 𝓝 (x₀, b + w₀), p.1 ∈ O ∧ f p.2 j ≠ 0 :=
      (continuous_fst.continuousAt.eventually (nhds_eventually.mem_nhds m₀)).and
        ((((continuous_apply j).comp e.diff.continuous).comp continuous_snd).continuousAt.eventually_ne hj)
    exact tendsto_nhds_unique_of_frequently_eq (cone_eval_polynomial_analytic i j x₀ m₀ _ hj).continuousAt tendsto_const_nhds
      (((mem_closure_iff_frequently.1 m').and_eventually ev).mono fun p k =>
        (hO _ k.2.1).1 _ i j k.1 k.2.2)
  obtain ⟨K, large_bound_formula, hK⟩ := e.q_bounded_closed_is_compact
  obtain ⟨L, hL⟩ := linear_selection_from_closed_subgroup S₀.isClosed_topologicalClosure large_bound_formula (fun x => by
    obtain ⟨w, p⟩ := e.surjective_cover (μ x)
    obtain ⟨b, m, q⟩ := hK w
    exact ⟨b, m, S₀.le_topologicalClosure (q.symm.trans p)⟩) ((preimage_finite_countable_analytic_vanishing_selection e.implies_period_matrix_proportionality param_power).mono hT)
  have eq : ∀ x, π (L x) = μ x := fun x => sub_eq_zero.1 (finite_range_hom_vanishes (π.comp L.toAddMonoidHom - μ)
    (param_power.subset (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, p⟩ := e.surjective_cover (μ x)
      have := sub_mem (hL x) (S₀.le_topologicalClosure (show (x, w) ∈ S₀ from p))
      rw [Prod.mk_sub_mk, sub_self] at this
      have := hT _ this
      rwa [map_sub, p] at this)) x)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (L x₀))
  have tau_power_action := (continuous_apply j).comp e.diff.continuous
  obtain ⟨M, hM⟩ := analytic_system_linear_matrix L (fun i => cone_eval_polynomial_analytic i j x₀ m₀ _ hj) (U := {w | f w j ≠ 0}) (by
    filter_upwards [nhds_eventually.mem_nhds m₀,
      (tau_power_action.comp L.continuous_of_finiteDimensional).continuousAt.eventually_ne hj] with x p q i
    exact (hO x p).1 _ i j (eq x) q) (tau_power_action.continuousAt.eventually_ne hj)
    ((preimage_finite_countable_analytic_vanishing_selection e.implies_period_matrix_proportionality (ratio_set_image_finite e cubic_polynomial_derivation_existence_localization j)).mono fun w m => Set.mem_image_of_mem π m)
  exact ⟨M, fun x => by rw [← eq, hM]⟩

end transcendence_period_bounds.B.G

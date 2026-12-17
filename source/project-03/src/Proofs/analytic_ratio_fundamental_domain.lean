import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.standard_etale_chart
import Proofs.meromorphic_vanishing_selection
import Proofs.slice_differentiable_analytic

namespace transcendence_period_bounds.B.G

open galois_stabilizer_arithmetic kz_exponential_property Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open approximation_spec_factorization standard_etale_charts in
theorem local_analytic_ratio_existence {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ tree_truncation_data A σ} (k : schematization_data t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).additive_spec_hom_left_component ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V ∧ p z = q z * ev (u z).additive_spec_hom_left_component V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).additive_spec_hom_left_component (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := open_immersion_section_surjectivity (S := R) θ
  obtain ⟨r, poly_f, hr⟩ := Metric.isOpen_iff.1 (k.gaussians_is_gaussian U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(Lp_has_measurable_rep (R := R) θ (u a).additive_spec_hom_left_component (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self poly_f) (Set.mem_univ x)))).choose⟩
  choose! Z morphism_evaluation_at_points using fun z (m : z ∈ Metric.ball a r) => Lp_has_measurable_rep (R := R) θ (u z).additive_spec_hom_left_component (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have cone_eval_polynomial_analytic : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable (k.gaussians_is_gaussian U s').1 (k.gaussians_is_gaussian U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [morphism_evaluation_at_points z m]
        exact (ev_naturality_x h₁ _).2 s'
  refine ⟨r, poly_f, fun b m v => ?_⟩
  obtain ⟨f, g, pair_zero_eq_encode_decode_state, e⟩ := local_rational_function_representation (S := R) θ (z₀ := Z b) (morphism_evaluation_at_points b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨cone_eval_polynomial_analytic g z n, cone_eval_polynomial_analytic f z n, fun q => pair_zero_eq_encode_decode_state
    ((cone_eval_polynomial_analytic f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [morphism_evaluation_at_points z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem evaluation_morphism_property {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ tree_truncation_data A σ} (k : schematization_data t u)
    (s : Γ(A.X.left, V)) : saturation_connectedness_transfer fun z => ev (u z).additive_spec_hom_left_component V s := by
  choose r poly_f h using local_analytic_ratio_existence k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).additive_spec_hom_left_component ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (poly_f a))
  have c : closure {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, poly_f a, fun z q => by
      obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b exponential_size_bound product_le_exponential
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b exponential_size_bound product_le_exponential
  have := e a (Metric.mem_ball_self (poly_f a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (poly_f a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem fundamental_domain_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end transcendence_period_bounds.B.G

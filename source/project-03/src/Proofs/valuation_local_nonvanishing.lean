import Proofs.scheme_morphism_evaluation
import Proofs.theta_function_lattice_4
import Proofs.monomial_vanishing_compact

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
section
open Filter Topology kz_exponential_property vanishing_ideal_cone_geometry.field_extension_with_base_equiv
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : kz_exponential_property.schematization_data (σ := i) t u)
include hu

theorem valuation_preimage_eventually_top {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, period_matrix_col0, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).additive_spec_hom_left_component default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.gaussians_is_gaussian W 0).1 x (instance_size_le_iff.2 period_matrix_col0)
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v boolean_component_weight c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, instance_size_le_iff.1 c⟩ (instance_size_le_iff.1 (hε boolean_component_weight))
    refine (basicOpen_preimage_iff_ev_ne_zero (hε boolean_component_weight) s).1 (instance_size_le_iff.2 s2) ((analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds Metric.isOpen_ball
      ((hu.gaussians_is_gaussian W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected parameter_y_at_least_one ?_ boolean_component_weight)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds parameter_y_at_least_one] with w a b
    exact by_contra fun e => a fun q hq => s1 ((basicOpen_preimage_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_surjectivity_vanishing_ideal_cone_geometry i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (instance_size_le_iff.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem local_nonvanishing_decomposition (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ U ∧ p z = b z • fun k => kz_exponential_property.ev (u z).additive_spec_hom_left_component U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, period_matrix_col0, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).additive_spec_hom_left_component default) trivial
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, period_matrix_col0⟩ ⟨_, instance_size_le_iff.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, pm_identity⟩ q_bracket_bound
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.gaussians_is_gaussian W 0).1
  refine ⟨_, fun z => kz_exponential_property.ev (u z).additive_spec_hom_left_component W s ^ (∑ k, n k + 1), fun z k => kz_exponential_property.ev (u z).additive_spec_hom_left_component W (p k) *
    kz_exponential_property.ev (u z).additive_spec_hom_left_component W s ^ (∑ k, n k + 1 - n k), o, instance_size_le_iff.2 period_matrix_col0, (hu.gaussians_is_gaussian W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.gaussians_is_gaussian W _).2.mul ((hu.gaussians_is_gaussian W s).2.pow _), fun z hz =>
      (valuation_preimage_eventually_top hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((basicOpen_preimage_iff_ev_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (basicOpen_preimage_iff_ev_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (scheme_morphism_to_affine_chart _ h1) (hp k)
  rw [map_mul, map_pow, ← ev_eq_section_hom, ← ev_eq_section_hom, ← ev_eq_section_hom, ev_restrict_compatible s1 h1] at this
  erw [ev_restrict_compatible (B.X.left.basicOpen_le s) h1, ev_restrict_compatible (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem schmidt_series_algebraic_dependence {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : kz_exponential_property.schematization_data (σ := i) t u) (k : is_lattice Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => kz_exponential_property.ev (u z).additive_spec_hom_left_component U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine monomial_vanishing.over_structure_monomial_vanishing.floor_difference (A := {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => kz_exponential_property.ev (u z).additive_spec_hom_left_component U (t k))
    ⟨(hu.gaussians_is_gaussian U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.gaussians_is_gaussian U _).2, hy, fun z => ?_, fun l hl => ?_, local_nonvanishing_decomposition hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end group_action_lifting.T

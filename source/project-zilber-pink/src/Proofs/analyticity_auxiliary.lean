import Proofs.spanning_family_axioms
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.auxiliary_analyticity_conclusion
open almost_complex_lattice_automorphic pair_factorization_definitions Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x group_action_preserves_subset)

theorem auxiliary_conclusion_from_four_hypotheses (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (monomial_to_poly : group_action_analytic_solution.m_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (li : analytic_homogeneous_polynomial_framework.chart_analyticity_property) : axiom_of_analyticity := by
  rintro D M k r θ 𝒯 M0 block_matrix_type b wt j N m u Γ o ring_int_embedding ⟨⟨mu, sh⟩, inj, le, -, tr⟩ mul_e2_eq_self c
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have la : ∀ {γ}, γ ∈ D.tag_of M → preserves_structure D.L D.y₀ γ := fun g => (((lv D M).1 _).1 g).1
  have nz : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ (k * (l + 1)) ≠ 0 := fun γ g y hy => pow_ne_zero _ (vector_x cn (la g) hy).1
  have hA : ∀ p i, ∃ a : Fin m → ℂ, ∀ y ∈ D.X, ∀ q, a ⬝ᵥ u y q = θ y p ^ l * θ y i := fun p i => by
    have f : D.symplectic_change_of_basis M (k * (l + 1)) fun y => θ y p ^ l * θ y i := (wt.2 _ _).2 ⟨MvPolynomial.X p ^ l * MvPolynomial.X i, by
      simpa using ((MvPolynomial.isHomogeneous_X ℂ p).pow l).mul (MvPolynomial.isHomogeneous_X ℂ i), fun y _ => by simp⟩
    obtain ⟨a, h⟩ := mul_e2_eq_self.2.2 _ f.1 fun γ g => f.2 γ (le g)
    refine ⟨a, fun y hy q => ?_⟩
    obtain ⟨γ, g, e⟩ := tr q
    have z : a ⬝ᵥ u (multiplicative_action_instance γ y) o = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ (k * (l + 1)) * (θ y p ^ l * θ y i) :=
      (h _ (group_action_preserves_subset (la g) hy)).symm.trans (f.2 γ g y hy)
    rw [e y hy, dotProduct_smul, smul_eq_mul] at z
    exact mul_left_cancel₀ (nz γ g y hy) z
  choose B hB using hA
  obtain ⟨T, hT⟩ : ∃ T : Fin r → ((Fin m → ℂ) →L[ℂ] (Fin r → ℂ)), ∀ p, ∀ y ∈ D.X, ∀ q (s : ℂ), T p (s • u y q) = (s * θ y p ^ l) • θ y :=
    ⟨fun p => LinearMap.toContinuousLinearMap (Matrix.of (B p)).mulVecLin, fun p y hy q s => funext fun i => by
      show B p i ⬝ᵥ (s • u y q) = s * θ y p ^ l * θ y i
      rw [dotProduct_smul, hB p i y hy q, smul_eq_mul, mul_assoc]⟩
  have pa : ∀ p, ∀ y ∈ D.X, ∀ z, valid_params_probabilistic_independence_bounds (u y o) z → T p z p ≠ 0 → valid_params_probabilistic_independence_bounds (θ y) (T p z) := by
    rintro p y hy _ ⟨s, -, rfl⟩ n
    rw [hT p y hy] at n ⊢
    exact ⟨s * θ y p ^ l, fun e => n (mul_eq_zero_of_left e (θ y p)), rfl⟩
  have bs : ∀ p, ∀ x ∈ D.X, θ x p ≠ 0 → ∀ z, valid_params_probabilistic_independence_bounds (u x o) z →
      T p z p ≠ 0 ∧ ∀ q, q ≠ o → θ x p ^ (l + 1) • z ≠ T p z p • u x q := by
    rintro p x hx n _ ⟨s, s0, rfl⟩
    have e : T p (s • u x o) p = θ x p ^ (l + 1) * s := by rw [hT p x hx, Pi.smul_apply, smul_eq_mul]; ring
    have n' := mul_ne_zero (pow_ne_zero (l + 1) n) s0
    rw [e, smul_smul]
    exact ⟨n', fun q h g => h (inj x hx (smul_right_injective _ n' g)).symm⟩
  have co : ∀ p, ∀ x ∈ D.X, ∀ y ∈ D.X, ∀ z, valid_params_probabilistic_independence_bounds (u y o) z → T p z p ≠ 0 → valid_params_probabilistic_independence_bounds (θ x) (T p z) →
      (∀ q, q ≠ o → θ x p ^ (l + 1) • z ≠ T p z p • u x q) → ∃ β ∈ D.tag_of M, y = multiplicative_action_instance β x ∧ projector_pair_structure D (k * (l + 1)) u β o o := by
    rintro p x hx y hy z h n ⟨t, t0, e⟩ d
    obtain ⟨t', t1, e'⟩ := pa p y hy z h n
    obtain ⟨β, g, rfl⟩ := (b.sep x hx y hy).1 ⟨t'⁻¹ * t, mul_ne_zero (inv_ne_zero t1) t0, by rw [mul_smul, ← e, e', inv_smul_smul₀ t1]⟩
    obtain ⟨σ, hσ⟩ := sh β g
    obtain ⟨s, -, rfl⟩ := h
    have shift_odd_indexed_linear_map : σ o = o := by_contra fun q => d _ q (by
      rw [hσ o x hx, smul_smul s, hT p x hx, Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
    exact ⟨β, g, rfl, by have := hσ o; rwa [shift_odd_indexed_linear_map] at this⟩
  have analytic : ∀ q, AnalyticOnNhd ℂ (fun v => u (c.pt v) q) c.Ω := fun q v boolean_component_weight =>
    analyticAt_pi_iff.2 fun a => ((monomial_to_poly D c).choose_spec.2.2.2 _).1 (mu q a).1 v boolean_component_weight
  obtain ⟨a_convex_comb_tags, term_frggho, -⟩ := li D M _ θ 𝒯 M0 block_matrix_type b c
  have q := c.bij.1
  refine ⟨analytic o, fun v boolean_component_weight z₀ h₀ => ?_, fun v boolean_component_weight v' hv' h => ?_⟩
  · obtain ⟨p, n⟩ := Function.ne_iff.1 (b.model.ne _ (q v boolean_component_weight).1)
    obtain ⟨n₀, d₀⟩ := bs p _ (q v boolean_component_weight).1 n z₀ h₀
    have p₀ := pa p _ (q v boolean_component_weight).1 z₀ h₀ n₀
    obtain ⟨Ψ, a, h2, h3⟩ := term_frggho v boolean_component_weight _ p₀
    have e : Ψ (T p z₀) = v := h3.self_of_nhds p₀
    have a' : AnalyticAt ℂ (fun z => Ψ (T p z)) z₀ := a.comp ((T p).analyticAt z₀)
    have matrix_entry_bound_conjTranspose : ContinuousAt (fun z => T p z p) z₀ := ((continuous_apply p).comp (T p).continuous).continuousAt
    have trace_sequence : Tendsto (fun z => Ψ (T p z)) (𝓝 z₀) (𝓝 v) := a'.continuousAt.tendsto.mono_right (congrArg 𝓝 e).le
    refine ⟨_, a', ?_, ?_⟩
    · have d : ∀ᶠ z in 𝓝 z₀, ∀ q', q' ≠ o → θ (c.pt (Ψ (T p z))) p ^ (l + 1) • z ≠ T p z p • u (c.pt (Ψ (T p z))) q' :=
        eventually_all.2 fun q' => eventually_all.2 fun h => by
          have f1 : Tendsto (fun z => θ (c.pt (Ψ (T p z))) p ^ (l + 1) • z) (𝓝 z₀) (𝓝 (θ (c.pt v) p ^ (l + 1) • z₀)) :=
            ((tendsto_pi_nhds.1 ((a_convex_comb_tags v boolean_component_weight).continuousAt.tendsto.comp trace_sequence) p).pow _).smul tendsto_id
          have f2 : Tendsto (fun z => T p z p • u (c.pt (Ψ (T p z))) q') (𝓝 z₀) (𝓝 (T p z₀ p • u (c.pt v) q')) :=
            matrix_entry_bound_conjTranspose.tendsto.smul ((analytic q' v boolean_component_weight).continuousAt.tendsto.comp trace_sequence)
          exact ((f1.sub f2).eventually_ne (sub_ne_zero.2 (d₀ q' h))).mono fun _ => sub_ne_zero.1
      filter_upwards [d, matrix_entry_bound_conjTranspose.eventually_ne n₀, (T p).continuous.continuousAt.eventually h2, trace_sequence.eventually (c.op.1.eventually_mem boolean_component_weight)]
        with z mk_derivative_from_leibniz n' hz lifting_with_ring_hom ⟨w, hw, h⟩
      obtain ⟨β, g, e, mv⟩ := co p _ (q _ lifting_with_ring_hom).1 _ (q w hw).1 z h n' (hz ⟨w, hw, pa p _ (q w hw).1 z h n'⟩) mk_derivative_from_leibniz
      obtain ⟨s, s0, e'⟩ := h
      exact ⟨_, mul_ne_zero s0 (nz β g _ (q _ lifting_with_ring_hom).1), e'.trans ((congrArg (s • u · o) e).trans
        ((congrArg (s • ·) (mv _ (q _ lifting_with_ring_hom).1)).trans (smul_smul _ _ _)))⟩
    have t2 : Tendsto (fun z : (Fin c.N → ℂ) × (Fin m → ℂ) => (z.1, T p z.2)) (𝓝 (v, z₀)) (𝓝 (v, T p z₀)) :=
      (continuous_fst.prodMk ((T p).continuous.comp continuous_snd)).tendsto (v, z₀)
    filter_upwards [t2.eventually h3, (continuousAt_fst (p := (v, z₀))).eventually (c.op.1.eventually_mem boolean_component_weight),
      (continuousAt_snd (p := (v, z₀))).eventually (matrix_entry_bound_conjTranspose.eventually_ne n₀)] with z h lifting_with_ring_hom n' s using h (pa p _ (q _ lifting_with_ring_hom).1 _ s n')
  obtain ⟨p, n⟩ := Function.ne_iff.1 (b.model.ne _ (q v boolean_component_weight).1)
  obtain ⟨n₀, d₀⟩ := bs p _ (q v boolean_component_weight).1 n _ h
  obtain ⟨β, g, e, mv⟩ := co p _ (q v boolean_component_weight).1 _ (q v' hv').1 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n₀ (pa p _ (q v boolean_component_weight).1 _ h n₀) d₀
  refine ⟨_, c.jet_implies β (la g), (congrArg c.cd e).symm.trans (q v' hv').2, fun w m' => ?_⟩
  have n' := c.bij.2 _ (group_action_preserves_subset (la g) (q w m').1)
  exact ⟨n'.1, _, nz β g _ (q w m').1, (congrArg (u · o) n'.2.1).trans (mv _ (q w m').1)⟩
end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.auxiliary_analyticity_conclusion

import Proofs.hypothesis_chain_props
import Proofs.mv_poly_growth_and_diff
import Proofs.polynomial_growth_lipschitz

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation implicit_function_data_main_multivariable_approximation root_continuation_monodromy ring_hom_from_pq eval_poly_at_point_lift_preservation_main_theorems map_polynomial_to_complex)

variable {n : ℕ}

private theorem fiber_of_polynomial_is_finite (Z : implicit_function_data_main_multivariable_approximation n) (poly_family : complex_vector_main_multivariable_approximation n) :
    {p : complex_vector_main_multivariable_approximation n × ℂ | p.1 = poly_family ∧ ring_hom_from_pq Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval poly_family)).ne_zero)).image
    fun s => (poly_family, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, ring_hom_from_pq] using hs

private theorem local_homeomorph_from_local_sections {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, h_derivation_in, h_succ_embedding, aeval_height_bound_height_valuation_bounds⟩ := h x
  obtain ⟨V, h_mem_nhds_2, hV, hxV⟩ := mem_nhds_iff.1 aeval_height_bound_height_valuation_bounds
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from h_mem_nhds_2 hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [h_succ_embedding y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => h_mem_nhds_2 hx'.1
      right_inv' := fun y hy => h_succ_embedding y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := h_derivation_in.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := h_derivation_in.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem projection_covering_map_on_nonvanishing (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) :
    IsCoveringMapOn (fun q : Z.cone_set => q.1.1) {ξ | MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0} := by
  set S : Set (complex_vector_main_multivariable_approximation n) := {ξ | MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.discriminant_bound_polynomial_coefficient_height_bounds) continuous_const
  have hcont : Continuous (ring_hom_from_pq Z.eqn) := (main_multivariable_approximation.polynomial_growth_lipschitz.poly_eval2_differentiable_polynomial_growth_lipschitz Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.cone_set → S := fun q => ⟨q.1.1, q.2.2⟩
  have alg_elem_in_bot_over_alg_closed : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨alg_elem_in_bot_over_alg_closed, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (complex_vector_main_multivariable_approximation n)) := hK.image continuous_subtype_val
    obtain ⟨analytic_stratification_jets, derivation_on_ideal_derivation_extension_algebraic, cramer_rule_det, bounded_integral_power_and_root⟩ := main_multivariable_approximation.polynomial_growth_lipschitz.monic_poly_root_growth_bound_polynomial_growth_lipschitz Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : complex_vector_main_multivariable_approximation n × ℂ | p.1 ∈ Subtype.val '' K ∧ ring_hom_from_pq Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.cone_set := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := analytic_stratification_jets * (1 + M) ^ derivation_on_ideal_derivation_extension_algebraic))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (bounded_integral_power_and_root p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (fiber_of_polynomial_is_finite Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine local_homeomorph_from_local_sections alg_elem_in_bot_over_alg_closed fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, threshold_bound_2, helper_prop_in_P, -⟩ := ha q.1 q.2
    set r := Z.distance_p1X_2L a q.1.1
    have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t threshold_bound_2 (mem_ball_self hr0) helper_prop_in_P
    let σ : S → Z.cone_set := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), threshold_bound_2.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), threshold_bound_2.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (threshold_bound_2.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem section_differentiable_on_open (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) {O : Set (complex_vector_main_multivariable_approximation n)} {τ : complex_vector_main_multivariable_approximation n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.cone_set) : DifferentiableOn ℂ τ O := by
  intro h_q h_30
  obtain ⟨-, hloc, aeval_height_bound_height_valuation_bounds⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := aeval_height_bound_height_valuation_bounds.exists
  obtain ⟨-, -, t', ht', h_t_prime_ne_zero, -⟩ := ha (h_q, τ h_q) (hmem h_q h_30)
  have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation h_q := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.distance_p1X_2L a h_q :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem h_q h_30).2) (pow_pos (by linarith) _)) _
  have hfl_result := hloc (h_q, τ h_q) (hmem h_q h_30) _ t' ht' (mem_ball_self hr) h_t_prime_ne_zero
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 h_q) (𝓝[Z.cone_set] (h_q, τ h_q)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds h_30)),
      Filter.mem_of_superset (hO.mem_nhds h_30) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 h_q] t' := (htend.eventually hfl_result).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' h_q :=
    (ht'.2.1 h_q (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem coordinate_norm_bound_discriminant_height_main (x : complex_vector_main_multivariable_approximation n) (i : Fin n) : ‖x i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation x := by
  have h : ‖x i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation x := by
    unfold squared_norm_sum_main_multivariable_approximation
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem component_norm_le_bound (x : complex_vector_main_multivariable_approximation n) : ‖x‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation x :=
  (pi_norm_le_iff_of_nonneg (by unfold squared_norm_sum_main_multivariable_approximation; positivity)).2 fun i => coordinate_norm_bound_discriminant_height_main x i

private theorem mv_polynomial_eval_norm_bound (D : MvPolynomial (Fin n) ℂ) (x : complex_vector_main_multivariable_approximation n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + squared_norm_sum_main_multivariable_approximation x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation x := by unfold squared_norm_sum_main_multivariable_approximation; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + squared_norm_sum_main_multivariable_approximation x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (coordinate_norm_bound_discriminant_height_main x i) _
    _ = (1 + squared_norm_sum_main_multivariable_approximation x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem solution_norm_polynomial_bound (Z : implicit_function_data_main_multivariable_approximation n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.cone_set, ∀ v : ℂ, MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * v = ring_hom_from_pq S p →
      ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ a * ‖v‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (a * (Z.discriminant_bound_polynomial_coefficient_height_bounds.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability.poly_of_mv_poly_growth S
  obtain ⟨C₂, D₂, hC₂, bounded_integral_power_and_root⟩ := main_multivariable_approximation.polynomial_growth_lipschitz.monic_poly_root_growth_bound_polynomial_growth_lipschitz Z.eqn Z.monic
  set c := ∑ d ∈ Z.discriminant_bound_polynomial_coefficient_height_bounds.support, ‖Z.discriminant_bound_polynomial_coefficient_height_bounds.coeff d‖
  set T := Z.discriminant_bound_polynomial_coefficient_height_bounds.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v fatou_component => ?_⟩
  set x := p.1
  set m := 1 + squared_norm_sum_main_multivariable_approximation x
  have hm : 1 ≤ m := by
    simp only [m, squared_norm_sum_main_multivariable_approximation]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have complexification_tensor_lift : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [component_norm_le_bound x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := bounded_integral_power_and_root x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ complexification_tensor_lift
    nlinarith
  have hSp : ‖ring_hom_from_pq S p‖ ≤ B * m ^ N := by
    have h1 : ‖ring_hom_from_pq S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖ring_hom_from_pq S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ c * m ^ T := mv_polynomial_eval_norm_bound Z.discriminant_bound_polynomial_coefficient_height_bounds x
  have hv' : ‖MvPolynomial.eval x Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ e * ‖v‖ = ‖ring_hom_from_pq S p‖ := by
    rw [← norm_pow, ← norm_mul, fatou_component]
  calc ‖MvPolynomial.eval x Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ N * (‖MvPolynomial.eval x Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem valuation_val_mul {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [complex_points_of_subalgebra.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem alg_hom_val_pow {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [complex_points_of_subalgebra.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, valuation_val_mul φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem full_rank_nonempty_solutions : prop_full_rank_solutions_chain := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z morphism_evaluation_at_points
  obtain ⟨h_next_component, hrange, -, complex_sign_to_zmod2, coefficients_realizable_as_mvpolynomials⟩ := hP k K n ξ t Δ Z morphism_evaluation_at_points
  have hdisc : Z.discriminant_bound_polynomial_coefficient_height_bounds = MvPolynomial.map (algebraMap k ℂ) Δ := morphism_evaluation_at_points.1
  have h_cone_admissibility : ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ), (φ.to_int_finsupp ξ, φ.val t) ∈ Z.cone_set := fun φ => hrange ▸ ⟨φ, rfl⟩
  have h_inv_aeval_in_r : MvPolynomial.aeval ξ Δ ∈ adjoin_with_inverted_polynomial ξ t Δ := by
    simpa [eval_poly_at_point_lift_preservation_main_theorems] using (complex_sign_to_zmod2 (Polynomial.C Δ)).1
  have hD : ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.to_int_finsupp ξ) Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    intro φ
    have := (complex_sign_to_zmod2 (Polynomial.C Δ)).2 φ
    simpa [eval_poly_at_point_lift_preservation_main_theorems, map_polynomial_to_complex, ring_hom_from_pq, hdisc] using this
  let H : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) ≃ₜ Z.cone_set := h_next_component.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.period_pair_discriminant_nonzero
  · intro φ _
    show MvPolynomial.eval (φ.to_int_finsupp ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (h_cone_admissibility φ).2
  · have h := (projection_covering_map_on_nonvanishing hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro poly_family
    refine Set.Finite.of_finite_image (f := fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => (φ.to_int_finsupp ξ, φ.val t)) ?_
      (h_next_component.injective.injOn)
    refine (fiber_of_polynomial_is_finite Z poly_family).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (h_cone_admissibility φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (coefficients_realizable_as_mvpolynomials s hs).exists
    have forall_symmetric_matrix : ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ),
        MvPolynomial.eval (φ.to_int_finsupp ξ) Z.discriminant_bound_polynomial_coefficient_height_bounds ^ m * φ.val s = ring_hom_from_pq (map_polynomial_to_complex S) (φ.to_int_finsupp ξ, φ.val t) := by
      intro φ
      rw [← (complex_sign_to_zmod2 S).2 φ, hS', valuation_val_mul φ (Subalgebra.pow_mem _ h_inv_aeval_in_r m) hs, alg_hom_val_pow φ h_inv_aeval_in_r, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, h_derivation_in, h_sigma_2⟩ := hσ
      have coefficient_vector_from_roots : ∀ ζ ∈ O, (σ ζ).to_int_finsupp ξ = ζ := fun ζ hζ => (h_sigma_2 ζ hζ).2
      have hcont : Continuous fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => φ.val t :=
        continuous_snd.comp h_next_component.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine section_differentiable_on_open hS Z hO (hcont.comp_continuousOn h_derivation_in) fun ζ hζ => ?_
        simpa [coefficient_vector_from_roots ζ hζ] using h_cone_admissibility (σ ζ)
      intro ζ hζ
      have h_eval_ne_zero_12 : MvPolynomial.eval ζ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := by simpa [coefficient_vector_from_roots ζ hζ] using (h_cone_admissibility (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => ring_hom_from_pq (map_polynomial_to_complex S) (ζ', (σ ζ').val t)) ζ :=
        main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability.poly_of_mv_poly_differentiable_at (map_polynomial_to_complex S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.discriminant_bound_polynomial_coefficient_height_bounds ^ m) ζ :=
        (main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability.multivariate_polynomial_differentiable Z.discriminant_bound_polynomial_coefficient_height_bounds ζ).pow m
      have kernel_nonzero : (fun ζ' => MvPolynomial.eval ζ' Z.discriminant_bound_polynomial_coefficient_height_bounds ^ m) ζ ≠ 0 := pow_ne_zero m h_eval_ne_zero_12
      have hf : DifferentiableAt ℂ (fun ζ' => ring_hom_from_pq (map_polynomial_to_complex S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.discriminant_bound_polynomial_coefficient_height_bounds ^ m)⁻¹) ζ := h1.mul (h2.inv kernel_nonzero)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := forall_symmetric_matrix (σ ζ')
      rw [coefficient_vector_from_roots ζ' hζ'] at h
      have delta_ne_zero_5 : MvPolynomial.eval ζ' Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := by simpa [coefficient_vector_from_roots ζ' hζ'] using (h_cone_admissibility (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m delta_ne_zero_5), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := solution_norm_polynomial_bound Z (map_polynomial_to_complex S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (h_cone_admissibility φ) (φ.val s) (forall_symmetric_matrix φ)
      rw [hdisc] at this
      exact this

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

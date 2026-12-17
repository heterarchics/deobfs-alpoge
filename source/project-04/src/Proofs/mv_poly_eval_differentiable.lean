import Proofs.hypothesis_chain_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation

section Lemmas

variable {n : ℕ}

private lemma norm_nonneg_discriminant_height_main {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma scaled_norm_squared {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    squared_norm_sum_main_multivariable_approximation (fun i => d * v i) = ‖d‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, norm_mul, mul_pow, Finset.mul_sum]

private lemma multivariate_polynomial_differentiable (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma poly_decomposition_over_subfield (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * map_polynomial_to_complex (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have co_intertwining : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * map_polynomial_to_complex (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [map_polynomial_to_complex, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [map_polynomial_to_complex]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [map_polynomial_to_complex, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, co_intertwining z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v fatou_component => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, fatou_component, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma clopen_indicator_differentiable {X : Type} [TopologicalSpace X] [Nonempty X] (Z : implicit_function_data_main_multivariable_approximation n)
    (e : X → complex_vector_main_multivariable_approximation n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.cone_set) {Ω : Set X}
    (sym_implies : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.compatible_with_branches fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', re_in_interval⟩
  set σ : complex_vector_main_multivariable_approximation n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have h_preimage : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ re_in_interval ζ hζ)
  have h_derivation_in : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => h_preimage ζ hζ)
  intro ζ hζ
  by_cases h_sigma_zeta : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := h_derivation_in.isOpen_inter_preimage hU' sym_implies.isOpen
    have hd := hH _ σ hO (h_derivation_in.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [h_preimage ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, h_sigma_zeta⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_sigma_zeta⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := h_derivation_in.isOpen_inter_preimage hU' sym_implies.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_sigma_zeta⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma eval_poly_mul_discriminant_height_main (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (A * B) = eval_poly_at_point_lift_preservation_main_theorems ξ t A * eval_poly_at_point_lift_preservation_main_theorems ξ t B := by
  simp only [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_mul]

private lemma eval_poly_over_mv_poly_on_C (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma algebra_map_preserves_zero {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  unfold complex_points_of_subalgebra.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma alg_hom_preserves_mul {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold complex_points_of_subalgebra.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma algebra_map_preserves_pow_mul {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, alg_hom_preserves_mul φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem four_hypothesis_alternative_main : prop_clopen_property_chain := by
  intro module_rank_height_bound valuation_subring_characterization_dedekind_valuation_local_prop points k K _ _ _ _ n ξ t Δ Z morphism_evaluation_at_points Ω sym_implies h infimum_related_value kernel_nonzero
  obtain ⟨h_next_component, hrange, hΔ, complex_sign_to_zmod2, aeval_height_bound_height_valuation_bounds⟩ := points k K n ξ t Δ Z morphism_evaluation_at_points
  obtain ⟨φ₀, h_phi_zero, hφ₀⟩ := kernel_nonzero
  have : Nonempty (complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) := ⟨φ₀⟩
  set e : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) → complex_vector_main_multivariable_approximation n × ℂ := fun φ => (φ.to_int_finsupp ξ, φ.val t) with e_def
  have hinj : Function.Injective e := h_next_component.injective
  have hdisc : Z.discriminant_bound_polynomial_coefficient_height_bounds = MvPolynomial.map (algebraMap k ℂ) Δ := morphism_evaluation_at_points.1
  have h_cone_admissibility : ∀ φ, e φ ∈ Z.cone_set := fun φ => hrange ▸ mem_range_self φ
  have small_denominator_bound : ∀ φ, MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := fun φ => (h_cone_admissibility φ).2
  have h_inv_aeval_in_r : MvPolynomial.aeval ξ Δ ∈ adjoin_with_inverted_polynomial ξ t Δ := by
    simpa [eval_poly_over_mv_poly_on_C] using (complex_sign_to_zmod2 (Polynomial.C Δ)).1
  have hδ : ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    intro φ
    have h1 := (complex_sign_to_zmod2 (Polynomial.C Δ)).2 φ
    rw [eval_poly_over_mv_poly_on_C] at h1
    rw [h1, hdisc]
    simp [ring_hom_from_pq, map_polynomial_to_complex, e]
  obtain ⟨e₀, he₀⟩ := module_rank_height_bound n Z
  obtain ⟨non_splitting_chain, a, C, hC⟩ := infimum_related_value
  set H₀ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ a * h φ with h_mem_ideal
  set H : complex_vector_main_multivariable_approximation n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have h_nonneg_11 : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have compatible_branches : Z.compatible_with_branches H := by
    refine clopen_indicator_differentiable Z e h_next_component hrange sym_implies H₀ fun O σ hO hσ h_sigma_2 => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      non_splitting_chain O σ ⟨hO, hσ, fun ζ hζ => ⟨(h_sigma_2 ζ hζ).1, (h_sigma_2 ζ hζ).2⟩⟩
    refine (((multivariate_polynomial_differentiable Z.discriminant_bound_polynomial_coefficient_height_bounds).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (h_sigma_2 ζ hζ).2]
    rfl
  have norm_growth_bound : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.cone_set, ‖H p‖ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := norm_nonneg_discriminant_height_main (e φ).1
      positivity
    rw [h_nonneg_11]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H compatible_branches norm_growth_bound
  obtain ⟨N, c, F, hc, h_finite_dim_field⟩ := poly_decomposition_over_subfield k S
  have hsum : ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ), ∑ i, c i * φ.val (eval_poly_at_point_lift_preservation_main_theorems ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (h_cone_admissibility φ)
    rw [h_nonneg_11] at h1
    rw [← h1, h_finite_dim_field]
    simp only [ring_hom_from_pq, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(complex_sign_to_zmod2 (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (F i) ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have h1 := hsum φ₀
    have phi_in_omega : φ₀ ∈ Ω := h_phi_zero
    rw [Set.indicator_of_mem phi_in_omega, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ a * h φ₀ from rfl] at h1
    simp only [cubic_diophantine_bound_for_helper_fn, algebra_map_preserves_zero, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (small_denominator_bound φ₀)) (mul_ne_zero (pow_ne_zero _ (small_denominator_bound φ₀)) hφ₀) h1.symm
  refine ⟨eval_poly_at_point_lift_preservation_main_theorems ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨bilinear_form_nondegeneracy, h_s_exists⟩, hG⟩ := ((aeval_height_bound_height_valuation_bounds s hs).and (eventually_all.2 fun j => aeval_height_bound_height_valuation_bounds (g j) (hg j))).exists
  choose G hG using hG
  have h_boolean_weight : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (F i * bilinear_form_nondegeneracy) = eval_poly_at_point_lift_preservation_main_theorems ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [eval_poly_mul_discriminant_height_main, h_s_exists]
  have h_v_maps_to_a : ∀ j, eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [eval_poly_mul_discriminant_height_main, eval_poly_over_mv_poly_on_C, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.cone_set, ‖∑ i, c i * ring_hom_from_pq (map_polynomial_to_complex (F i * bilinear_form_nondegeneracy)) p‖ ^ 2 ≤
      max B 0 * squared_norm_sum_main_multivariable_approximation fun j => ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * ring_hom_from_pq (map_polynomial_to_complex (F i * bilinear_form_nondegeneracy)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (complex_sign_to_zmod2 (F i * bilinear_form_nondegeneracy)).2 φ, h_boolean_weight, alg_hom_preserves_mul φ (complex_sign_to_zmod2 (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h_inv_aeval_in_r m) hs),
        algebra_map_preserves_pow_mul φ h_inv_aeval_in_r hs, hδ, mul_assoc]
    have hR : (fun j => ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (complex_sign_to_zmod2 _).2 φ, h_v_maps_to_a, algebra_map_preserves_pow_mul φ h_inv_aeval_in_r (hg j), hδ]
    rw [hL, hR, scaled_norm_squared]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg_discriminant_height_main _))) hpos
        _ = _ := by rw [show squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp g) = squared_norm_sum_main_multivariable_approximation fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (norm_nonneg_discriminant_height_main _))
  have hD := valuation_subring_characterization_dedekind_valuation_local_prop k K ι (Fin N) n ξ t Δ Z c (fun i => F i * bilinear_form_nondegeneracy)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) morphism_evaluation_at_points hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [h_boolean_weight, h_v_maps_to_a] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : eval_poly_at_point_lift_preservation_main_theorems ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      eval_poly_at_point_lift_preservation_main_theorems ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

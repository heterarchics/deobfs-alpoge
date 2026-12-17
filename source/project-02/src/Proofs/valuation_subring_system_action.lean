import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace valuation_subring_system_action

theorem valuation_le_iff_div_mem_valuation_basis_trace_duality {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have cont_diff_at_two : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ cont_diff_at_two]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem ring_hom_preserves_one_discriminant_height_main {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem aeval_fin_bot_in_adjoin {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem scale_scale_mul (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.loc_scale μ (Q.loc_scale ν y) = Q.loc_scale (μ * ν) y := by
  funext p
  simp only [System.loc_scale, mul_zpow]
  ring

theorem system_action_commutes_with_hom (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.loc_scale μ y = Q.loc_scale (φ μ) (φ ∘ y) := by
  funext p
  simp [System.loc_scale, map_zpow₀]

theorem scalar_one_action_id (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.loc_scale (1 : L) y = y := by
  funext p
  simp [System.loc_scale]

theorem valuation_subring_scaling_preserves_system_property (h_left_kernel_4 : coherent_pair_property) {Q : System} (intro_hypothesis_2 : Q.entropy_admissibility) {n : ℕ} {X : transcendence_cone_data n}
    (R : dense_subspace_structure X) {x : Fin Q.N → X.K} (existence_special_eigenvector : Q.is_cone_point x) (h_splits_2 : Q.bounded_orbit_point x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.triple_from_pair x) (hint : ∀ p, algebraMap X.K R.Ω (Q.loc_scale a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.good_function_structure_probabilistic_independence_bounds (Q.span_set R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨frame_height_bound, -, h3⟩ := h_left_kernel_4 Q X.K R.Ω ρ x (ρ a⁻¹) intro_hypothesis_2 existence_special_eigenvector hμ
  obtain ⟨-, h_witness_122, -⟩ := h3 h_splits_2
  have heq1 : Q.loc_scale (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.loc_scale a⁻¹ z.2 := (system_action_commutes_with_hom Q ρ a⁻¹ z.2).symm
  have coordinate_satisfies_H : (z.1, ρ ∘ Q.loc_scale a⁻¹ z.2) ∈ Q.triple_from_pair (Q.loc_scale (ρ a⁻¹) (ρ ∘ x)) := by
    rw [h_witness_122, ← heq1]
    exact ⟨z, hz, rfl⟩
  have implies_sum_bounds : O.valuation (Q.W : R.Ω) = 1 := by
    have h_w_nonneg : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast intro_hypothesis_2.weights.1.ne'
    apply ring_hom_preserves_one_discriminant_height_main O _ _ h_w_nonneg
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := intro_hypothesis_2.unit R.Ω _ O frame_height_bound implies_sum_bounds _ coordinate_satisfies_H (fun p => hint p)
    ⟨l, by simpa [aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, h_g3_fixed⟩ := h_left_kernel_4 Q X.K R.Ω ρ x R.u intro_hypothesis_2 existence_special_eigenvector hu0
  obtain ⟨-, h_mid_3, -⟩ := h_g3_fixed h_splits_2
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Q.loc_scale (R.u * ρ a) (ρ ∘ Q.loc_scale a⁻¹ z.2) = Q.loc_scale R.u (ρ ∘ z.2) := by
    rw [← heq1, scale_scale_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.loc_scale R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.triple_from_pair (Q.loc_scale R.u (ρ ∘ x))
    rw [h_mid_3]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.loc_scale R.u (ρ ∘ z.2) p ∈ O
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.loc_scale]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.loc_scale R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact hl'

theorem gen_in_subfield_closure {Q : System} {n : ℕ} {X : transcendence_cone_data n} (R : dense_subspace_structure X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.loc_scale a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.span_set R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.span_set, System.loc_scale, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end valuation_subring_system_action

theorem valuation_subring_system_action : cone_implication_extended := by
  intro h_covariance intro_hypothesis_3 h_intro_31 h_main_11 h_second_intro h_intro_assumption_4 h_left_kernel_4 h_regularization Q n c j X x intro_hypothesis_2 h_intro_11 h_intro_hyp
  obtain ⟨R⟩ := intro_hypothesis_3 n X
  have h_smooth_number_bound := h_intro_hyp
  obtain ⟨existence_special_eigenvector, h_splits_2, -, ⟨p₀, h_eigenvector_prop, h_last_14⟩, -⟩ := h_smooth_number_bound
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.step_three c with left_kernel_of_one_minus_eps
  set M := j * Q.step_three c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨h_w_nonneg, h_weights_2, hdisc⟩ := intro_hypothesis_2.weights
  obtain ⟨f, degree_bound_5, rational_in_zmultiples_implies_zero, valuation_lt_one_2⟩ := h_regularization Q n c j (n + 5) X R x intro_hypothesis_2 h_intro_11 h_intro_hyp
  obtain ⟨h_eigenvector, eigenvector_witness, norm_bound_5⟩ := h_left_kernel_4 Q X.K R.Ω ρ x R.u intro_hypothesis_2 existence_special_eigenvector hu0
  obtain ⟨-, -, obtain_third_2⟩ := norm_bound_5 h_splits_2
  have hcone : Q.span_set R x = Q.loc_scale R.u (ρ ∘ x) := rfl
  have h_wilson_identity : Q.pow x p₀ = 1 := by simp [System.pow, h_eigenvector_prop, h_last_14]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have h_analytic_on_ball : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, h_intro_132, hξ⟩ := valuation_lt_one_2 O hQ
    obtain ⟨l, hl⟩ := existence_special_eigenvector.2
    have hbase := (intro_hypothesis_2.point X.K x existence_special_eigenvector).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      valuation_subring_system_action.ring_hom_preserves_one_discriminant_height_main O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have h_lv_zero : log_sum_over_places R.D ξ ∈ O := by
      refine h_second_intro n X R O ξ hO (fun hu1 => h_intro_132 ?_)
      refine valuation_subring_system_action.valuation_subring_scaling_preserves_system_property h_left_kernel_4 intro_hypothesis_2 R existence_special_eigenvector h_splits_2 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, valuation_subring_system_action.scalar_one_action_id]
      exact hδ1
    have hb_ne_zero : Q.equiv_structure x (O.comap ρ) 1 := by
      refine intro_hypothesis_2.below X.K x _ existence_special_eigenvector (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact valuation_subring_system_action.ring_hom_preserves_one_discriminant_height_main _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have h_bounded_6 : Q.equiv_structure (Q.span_set R x) O R.u := by
      have h := obtain_third_2 O 1 hb_ne_zero
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (log_sum_over_places R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 h_lv_zero
    have hpc : ∀ q, O.valuation (Q.pow (Q.span_set R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, eigenvector_witness, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.span_set R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 h_ball_def
      have h := hξ R.u h_bounded_6 B hB1 h_ball_def p₀
      have fiber_product_construction : R.u ^ J * (Q.pow (Q.span_set R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, eigenvector_witness, h_wilson_identity, map_one, mul_one, hg]
        ring
      rw [fiber_product_construction] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, h_deg_le⟩ := (h_intro_assumption_4 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) h_analytic_on_ball
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) rational_in_zmultiples_implies_zero
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h_deg_le
    exact hg0 h_deg_le.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have h_const_rank : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have h_deg_bound_3 : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel h_deg_bound_3
  have pred_trace : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, h_deg_le]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      valuation_subring_condition_Frame X.K O' (R.u * ρ a) → Q.equiv_structure (Q.span_set R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.span_set R x)) ∧
        (Q.good_function_structure_probabilistic_independence_bounds (Q.span_set R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (log_sum_over_places R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, h_in_support_5, h_intro_132, hξ⟩ := valuation_lt_one_2 O' hQ'
    refine ⟨ξ, h_in_support_5, h_intro_132, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨substitution_hom, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x substitution_hom)) with hY
    have h_r_bound_le_qy : 1 ≤ Y := by
      have h := hps p₀
      rw [h_wilson_identity, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.span_set R x) substitution_hom) with h_l1_norm_height
    have h_bound_exponent_eq : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [h_l1_norm_height, hcone, eigenvector_witness, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x substitution_hom)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x substitution_hom) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have h_ball_def : ∀ q, O'.valuation (Q.pow (Q.span_set R x) q) ≤ B := by
      intro q
      rw [h_l1_norm_height, hcone, eigenvector_witness, eigenvector_witness, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, h_fourth_component_3, hq⟩ := hB _ (intro_hypothesis_2.point R.Ω _ h_eigenvector).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (h_ball_def q)
      have zero_character_bounded_denominator := hdisc q h_fourth_component_3
      simp only [System.pow, zero_character_bounded_denominator, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 h_ball_def substitution_hom
    set Λ := O'.valuation (log_sum_over_places R.D ξ) with hΛ
    have w_analytic_at := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at w_analytic_at
    have index_le_length : (R.u * ρ a) ^ J * (Q.pow (Q.span_set R x) substitution_hom ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x substitution_hom ^ (n + 5)) * g := by
      rw [hcone, eigenvector_witness, hg, map_mul, map_pow, map_pow]
      ring
    rw [index_le_length, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x substitution_hom ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right w_analytic_at _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have v_le_bound_expr : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have slope_eq_lambda : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x substitution_hom ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x substitution_hom ^ (n + 3) * (Q.pow x substitution_hom ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x substitution_hom ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [v_le_bound_expr, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x substitution_hom ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) slope_eq_lambda
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, h_bound_exponent_eq]
    rw [hL, hR] at h3
    have h_dot_product_pos : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one h_r_bound_le_qy) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left h_dot_product_pos).1 h3
    have cumulative_implication : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' h_r_bound_le_qy 2)) h4
    have h_product_eq : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one h_w_nonneg.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [h_product_eq, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' cumulative_implication _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one h_w_nonneg.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ h_const_rank, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.loc_scale a⁻¹ x) with hK0
    have hmem : ∀ p, Q.loc_scale a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg h_eigenvector_prop.le
    set d := (Q.wt p₀).toNat with iterated_deriv_eq
    have total_degree_le_n : d ∣ Q.W := by
      have h := h_weights_2 p₀ h_eigenvector_prop.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have h_weighted_bound_4 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.step_three; exact dvd_mul_right _ _) j
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := valuation_subring_system_action.gen_in_subfield_closure R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.span_set R x) := by
      have h : Q.span_set R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.loc_scale, Function.comp_apply, h_last_14, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have power_in_span : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.span_set R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (total_degree_le_n.trans h_weighted_bound_4) (dvd_mul_of_dvd_right total_degree_le_n _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ power_in_span) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ degree_bound_5)
    have co_intertwining := (h_intro_assumption_4 X.K R.Ω _ (pred_trace a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at co_intertwining
    have block_sign_matrix : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.loc_scale, h_last_14, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have a_not_mem_w : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := total_degree_le_n
      rw [hm, pow_mul]
      exact pow_mem block_sign_matrix _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem co_intertwining _) (pow_mem a_not_mem_w _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha h_ring_element hb_component
    obtain ⟨O', hc, hG⟩ := h_intro_31 X.K R.Ω (R.u * ρ a) O (pred_trace a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using h_ring_element.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.equiv_structure (Q.span_set R x) O' (R.u * ρ a) := obtain_third_2 O' a (by rw [hc]; exact hb_component)
    obtain ⟨ξ, h_in_support_5, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := h_main_11 n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact h_ring_element)
    have h_lv_zero := (hF ξ (fun k => by
      have h := valuation_subring_system_action.gen_in_subfield_closure R x ha Set.univ (fun _ => trivial) _ (h_in_support_5 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (log_sum_over_places X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using h_lv_zero) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, valuation_subring_system_action.valuation_le_iff_div_mem_valuation_basis_trace_duality]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b galois_equivariance hb O h_ring_element h_nonvanish_4
    obtain ⟨h_reg_witness, ha, hz, hx', hz', h_delta_nonneg⟩ := galois_equivariance
    obtain ⟨ideal_witness_finite_set_property, h_comap_over⟩ := ((h_covariance n X).1 Y ι h_reg_witness).2.2.2 O
    obtain ⟨O', hc, hG⟩ := h_intro_31 X.K R.Ω (R.u * ρ a) ideal_witness_finite_set_property (pred_trace a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, h_comap_over]
    have val_le_one_imp_mem : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using val_le_one_imp_mem _ (h_nonvanish_4.1 q)
    have z_prime_in_o : ∀ p, z' p ∈ O := fun p => by simpa using h_nonvanish_4.2 p.succ
    have h_open_set_4 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using h_nonvanish_4.2 0
    have h_aeval_in_submodule : aeval z' (Q.δ z.1 l) ∈ O := valuation_subring_system_action.aeval_fin_bot_in_adjoin O (Q.δ z.1 l) z_prime_in_o
    have scale_step_eq_comp : Q.loc_scale a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have wronskian_valuation_bounds : Q.good_function_structure_probabilistic_independence_bounds (Q.span_set R x) O' := by
      refine valuation_subring_system_action.valuation_subring_scaling_preserves_system_property h_left_kernel_4 intro_hypothesis_2 R existence_special_eigenvector h_splits_2 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [scale_step_eq_comp]
        exact val_le_one_imp_mem _ (z_prime_in_o q)
      · rw [scale_step_eq_comp, valuation_subring_system_action.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings]
        refine valuation_subring_system_action.ring_hom_preserves_one_discriminant_height_main O' (val_le_one_imp_mem _ h_aeval_in_submodule) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact val_le_one_imp_mem _ h_open_set_4
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 h_delta_nonneg)
    have hB1 := intro_hypothesis_2.below R.Ω _ O' h_eigenvector hQ' wronskian_valuation_bounds
    have hB : Q.equiv_structure (Q.span_set R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, h_in_support_5, h_intro_132, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := h_main_11 n X Y ι R a O' h_reg_witness ha hG (by rw [hcomp]; exact h_ring_element)
    have h_lv_zero := (hF ξ (fun k => by
      have h := valuation_subring_system_action.gen_in_subfield_closure R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (h_in_support_5 k)
      rwa [← Set.range_comp] at h)).2 (h_intro_132 wronskian_valuation_bounds)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, valuation_subring_system_action.valuation_le_iff_div_mem_valuation_basis_trace_duality]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, valuation_subring_system_action.valuation_le_iff_div_mem_valuation_basis_trace_duality]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (log_sum_over_places Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' h_lv_zero _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, valuation_subring_system_action.valuation_le_iff_div_mem_valuation_basis_trace_duality]
      simpa [map_pow] using h

end bounded_height_framework.height_bound_conjectures_2.Cone

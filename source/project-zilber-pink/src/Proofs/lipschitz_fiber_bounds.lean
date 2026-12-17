module

public import Proofs.gaussian_factor_summation

import Proofs.ceil_power_scale_bounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

section section_name_52

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') {d : finsupp_zmod_p p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem measure_ae_in_interval {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrability_of_gamma {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact approximation_error_and_difference_quotients.bounded_measurable_integrable_approximation_error_and_difference_quotients h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem product_gamma_integrable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact approximation_error_and_difference_quotients.bounded_measurable_integrable_approximation_error_and_difference_quotients h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem B_F_congr_on_Ico (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  admissible_data_probabilistic_independence_bounds.B_F_congr_on_Ico B hγ hγ' ((measure_ae_in_interval (admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero B)).mono fun μ hμ => h μ hμ) hd

theorem B_F_zero_on_Ico (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [B_F_congr_on_Ico B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], admissible_data_probabilistic_independence_bounds.f_map_smul B hγ 0 hd,
    normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

include hγ' in
theorem distance_upper_bound_orthogonal_lift_decomposition {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero B
  have i₁ := product_gamma_integrable hγ hγ supp
  have i₂ := product_gamma_integrable hγ' hγ' supp
  have i₃ := product_gamma_integrable hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, admissible_data_probabilistic_independence_bounds.f_f_inner_product B hγ hγ hd, admissible_data_probabilistic_independence_bounds.f_f_inner_product B hγ' hγ' hd,
      admissible_data_probabilistic_independence_bounds.f_f_inner_product B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [measure_ae_in_interval supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end section_name_52

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')

theorem disjoint_separating_sets (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧ ∀ γ, measurable_bdd_above_on_Ico p γ → linear_combination_of_evaluations B γ s ∈ 𝒦 ∧ linear_combination_of_evaluations B γ t ∈ 𝒦 := by
  have submatrix_2 : ∀ {c : ZMod p} {φ : complex_structure_matrix p}, c ≠ 0 → is_nonzero_vanishing_eventually p φ → is_nonzero_vanishing_eventually p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := pairing_cross_nonzero h.symm
  have n₂ := pairing_cross_nonzero h
  obtain ⟨𝒦, flat, mem, -⟩ := admissible_data_probabilistic_independence_bounds.flat_commutes_with_sumSumSumComm B ![one_point_to_finsupp s, one_point_to_finsupp t]
    ![(one_point_embedding t (one_point_to_finsupp s))⁻¹ • one_point_embedding t, (one_point_embedding s (one_point_to_finsupp t))⁻¹ • one_point_embedding s]
    (Fin.forall_fin_two.2 ⟨submatrix_2 (inv_ne_zero n₁) (entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_pairing_finite_support t),
      submatrix_2 (inv_ne_zero n₂) (entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_pairing_finite_support s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [first_coord_times_third_eq_zero, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def one_point_swap_infinity_and_zero (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem swap_ne_identity (t : OnePoint (ZMod p)) : one_point_swap_infinity_and_zero t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem V_decomposition_via_swap (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) :
    V B γ = linear_combination_of_evaluations B γ (one_point_swap_infinity_and_zero OnePoint.infty) ⊞₂ linear_combination_of_evaluations B γ OnePoint.infty ∧
      V' B γ = hyp B γ (one_point_swap_infinity_and_zero OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ (swap_ne_identity _)

private theorem eval_smul_scalar (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : linear_combination_of_evaluations B (c • γ) t = c • linear_combination_of_evaluations B γ t :=
  admissible_data_probabilistic_independence_bounds.f_map_smul B hγ c (one_point_embedding_nonzero t)

private theorem linear_map_additive (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (t : OnePoint (ZMod p)) :
    linear_combination_of_evaluations B (γ + γ') t = linear_combination_of_evaluations B γ t ⊞₂ linear_combination_of_evaluations B γ' t :=
  admissible_data_probabilistic_independence_bounds.f_map_add B hγ hγ' (one_point_embedding_nonzero t)

private theorem integral_mul_comm (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem eval_distinct_orthogonal (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : linear_combination_of_evaluations B γ s ⊞₂ hyp B γ t = 0 :=
  admissible_data_probabilistic_independence_bounds.weight_inverse_exists B hγ (one_point_pairing_finite_support t) (lipschitz_homomorphism_fiber_function.pairing_cross_nonzero h.symm)

include hγ

theorem V_smul_scalar (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(V_decomposition_via_swap B (hγ.smul c)).1, (V_decomposition_via_swap B hγ).1,
    eval_smul_scalar B hγ, eval_smul_scalar B hγ, box_equivariant]

include hγ'

theorem pairing_add_decompose {β β'} (hβ : measurable_bdd_above_on_Ico p β) (hβ' : measurable_bdd_above_on_Ico p β') (h : s ≠ t) :
    linear_combination_of_evaluations B γ s ⊞₂ linear_combination_of_evaluations B γ' t ⊞₂ (linear_combination_of_evaluations B β s ⊞₂ linear_combination_of_evaluations B β' t) =
      linear_combination_of_evaluations B (γ + β) s ⊞₂ linear_combination_of_evaluations B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := disjoint_separating_sets B h
  rw [linear_map_additive B hγ hβ, linear_map_additive B hγ' hβ']
  exact flat.parallelogram_law_multilinear_form_constructions (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem V_add : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(V_decomposition_via_swap B (hγ.add hγ')).1, (V_decomposition_via_swap B hγ).1,
    (V_decomposition_via_swap B hγ').1, pairing_add_decompose B hγ hγ hγ' hγ' (swap_ne_identity _)]

theorem pairing_integral_formula_lipschitz_homomorphism_fiber_function (t) : fin_sum_inclusion (linear_combination_of_evaluations B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (swap_ne_identity t).symm
  obtain ⟨𝒦, flat, mem⟩ := disjoint_separating_sets B h
  rw [(lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B hγ hγ' t t, lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B hγ hγ' t (one_point_swap_infinity_and_zero t)]
  simp only [h, ↓reduceIte, add_zero]

theorem dist_bound_via_f_zero {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(V_decomposition_via_swap B hγ).1, (V_decomposition_via_swap B hγ').1, two_mul]
  exact (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add (distance_upper_bound_orthogonal_lift_decomposition B hγ hγ' (one_point_embedding_nonzero _) hε h)
    (distance_upper_bound_orthogonal_lift_decomposition B hγ hγ' (one_point_embedding_nonzero _) hε h))

end Frame

private theorem midpoint_containment_full (B : admissible_data_probabilistic_independence_bounds p M) {a a' : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a)
    (ha' : measurable_bdd_above_on_Ico p a') : valid_params_probabilistic_independence_bounds (V B a') (V' B a') (V B a) ∧ valid_params_probabilistic_independence_bounds (V B a') (V' B a') (V' B a) := by
  have par := fun s => lipschitz_homomorphism_fiber_function.nonneg_pairing_implies_VV B ha' ha s
  rw [(V_decomposition_via_swap B ha).1, (V_decomposition_via_swap B ha).2]
  exact ⟨valid_params_probabilistic_independence_bounds.box (lipschitz_homomorphism_fiber_function.V_V_prime_orthogonal B ha') (par _).2.1 (par _).2.1,
    valid_params_probabilistic_independence_bounds.box (lipschitz_homomorphism_fiber_function.V_V_prime_orthogonal B ha') (par _).2.2 (par _).2.2⟩

private theorem approximation_eval_pair
    (B : admissible_data_probabilistic_independence_bounds p M) {a b : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a) (hb : measurable_bdd_above_on_Ico p b) (t : OnePoint (ZMod p)) :
    valid_params_probabilistic_independence_bounds (linear_combination_of_evaluations B b t) (hyp B b (one_point_swap_infinity_and_zero t)) (V B a) ∧ valid_params_probabilistic_independence_bounds (linear_combination_of_evaluations B b t) (hyp B b (one_point_swap_infinity_and_zero t)) (V' B a) := by
  have h := (swap_ne_identity t).symm
  rw [(lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B ha h).1, (lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B ha h).2]
  refine ⟨valid_params_probabilistic_independence_bounds.box (eval_distinct_orthogonal B hb h) ?_ ?_, valid_params_probabilistic_independence_bounds.box (eval_distinct_orthogonal B hb h) ?_ ?_⟩ <;>
    show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0 <;>
    simp only [hermitian_trace_form_symmetric (hyp B a _) (linear_combination_of_evaluations B b _), lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B ha hb,
      lipschitz_homomorphism_fiber_function.inner_product_vh_same_diff B ha hb, lipschitz_homomorphism_fiber_function.inner_product_vh_same_diff B hb ha,
      lipschitz_homomorphism_fiber_function.inner_product_hh_same_diff B ha hb, integral_mul_comm B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem approximation_consistent_sigma (B : admissible_data_probabilistic_independence_bounds p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : measurable_bdd_above_on_Ico p b) (h_sigma_bound_4 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : measurable_bdd_above_on_Ico p b')
    (sigma_eq_t_prime : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    valid_params_probabilistic_independence_bounds (linear_combination_of_evaluations B b' t') (hyp B b' (one_point_swap_infinity_and_zero t')) (linear_combination_of_evaluations B b t) ∧
      valid_params_probabilistic_independence_bounds (linear_combination_of_evaluations B b' t') (hyp B b' (one_point_swap_infinity_and_zero t')) (hyp B b (one_point_swap_infinity_and_zero t)) := by
  by_cases e : t = t'
  · subst e
    have h := (swap_ne_identity t).symm
    constructor <;> show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0 <;>
      simp only [hermitian_trace_form_symmetric (hyp B b _) (linear_combination_of_evaluations B b' _), lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B hb hb',
        lipschitz_homomorphism_fiber_function.inner_product_vh_same_diff B hb hb', lipschitz_homomorphism_fiber_function.inner_product_vh_same_diff B hb' hb,
        lipschitz_homomorphism_fiber_function.inner_product_hh_same_diff B hb hb', integral_mul_comm B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra kernel_nonzero
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 kernel_nonzero
      exact e ((h_sigma_bound_4 μ h₁).symm.trans (sigma_eq_t_prime μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0
      rw [(lipschitz_homomorphism_fiber_function.inner_products_vanish_when_disjoint B hb hb' d t t').1,
        (lipschitz_homomorphism_fiber_function.inner_products_vanish_when_disjoint B hb hb' d t (one_point_swap_infinity_and_zero t')).2.1, add_zero]
    · show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0
      rw [hermitian_trace_form_symmetric, (lipschitz_homomorphism_fiber_function.inner_products_vanish_when_disjoint B hb' hb d' t' (one_point_swap_infinity_and_zero t)).2.1,
        (lipschitz_homomorphism_fiber_function.inner_products_vanish_when_disjoint B hb hb' d (one_point_swap_infinity_and_zero t) (one_point_swap_infinity_and_zero t')).2.2, add_zero]
def approx_set_construction (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, measurable_bdd_above_on_Ico p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, measurable_bdd_above_on_Ico p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (linear_combination_of_evaluations B b t, hyp B b (one_point_swap_infinity_and_zero t))}

theorem approx_set_is_approx (σ : ℝ → OnePoint (ZMod p)) : pair_sum_zero_structure (approx_set_construction B σ) where
  weight_inverse_exists := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact lipschitz_homomorphism_fiber_function.V_V_prime_orthogonal B ha
    · exact eval_distinct_orthogonal B hb (swap_ne_identity t).symm
  transitive_via := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, h_sigma_bound_4, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', sigma_eq_t_prime, rfl⟩)
    exacts [(midpoint_containment_full B ha ha').1, (approximation_eval_pair B ha hb' t').1, (midpoint_containment_full B ha ha').2,
      (approximation_eval_pair B ha hb' t').2, (lipschitz_homomorphism_fiber_function.nonneg_pairing_implies_VV B ha' hb t).2.1,
      (approximation_consistent_sigma B hb h_sigma_bound_4 hb' sigma_eq_t_prime).1, (lipschitz_homomorphism_fiber_function.nonneg_pairing_implies_VV B ha' hb (one_point_swap_infinity_and_zero t)).2.2,
      (approximation_consistent_sigma B hb h_sigma_bound_4 hb' sigma_eq_t_prime).2]

theorem approx_set_covers {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F} (h : B.is_orthogonal_to_span y) (σ) :
    bounded_pairwise_condition (approx_set_construction B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact lipschitz_homomorphism_fiber_function.transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV ha (lipschitz_homomorphism_fiber_function.nonneg_pairing_of_positive ha h)
  · exact lipschitz_homomorphism_fiber_function.transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_vh hb (lipschitz_homomorphism_fiber_function.nonneg_pairing_of_positive hb h) (swap_ne_identity t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b t) t

def quadratic_form_energy_lipschitz_homomorphism_fiber_function (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure parameter_constraints_modular_lift_approximations (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : measurable_bdd_above_on_Ico p a
  val_power_bound : ∀ t, measurable_bdd_above_on_Ico p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem v_annihilates_dual {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F}
    (hy : B.is_orthogonal_to_span y) {a : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a) : fin_sum_inclusion y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.is_orthogonal_to_span_generalized hy ha
  have hV : 0 ≤ fin_sum_inclusion y (V B a) := by
    rw [(V_decomposition_via_swap B ha).1]
    exact nonneg_addition_preserves_nonneg (hF _ (one_point_embedding_nonzero _)).ge (hF _ (one_point_embedding_nonzero _)).ge
  have hV' : 0 ≤ fin_sum_inclusion y (V' B a) := by
    rw [(V_decomposition_via_swap B ha).2]
    exact nonneg_addition_preserves_nonneg (hH _ (one_point_pairing_finite_support _)).ge (hH _ (one_point_pairing_finite_support _)).ge
  linarith [antipodal_inner_product_nonpos (lipschitz_homomorphism_fiber_function.V_V_prime_orthogonal B ha) y]

namespace parameter_constraints_modular_lift_approximations

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : parameter_constraints_modular_lift_approximations σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem vv_pair_in_set : V B a ∈ special_inverse_set (approx_set_construction B σ) :=
  (approx_set_is_approx B σ).lift_zero_mem (Or.inl ⟨a, h.base, rfl⟩)

theorem single_site_in_admissible_set (t) : linear_combination_of_evaluations B (b t) t ∈ special_inverse_set (approx_set_construction B σ) :=
  (approx_set_is_approx B σ).lift_zero_mem (Or.inr ⟨b t, t, h.val_power_bound t, h.supp t, rfl⟩)

theorem lift_zero_mem : field B a b ∈ special_inverse_set (approx_set_construction B σ) :=
  have flat := (approx_set_is_approx B σ).is_cone_projection_closure
  flat.box _ (vv_pair_in_set B h) _ (flat.finsum_mem_cone fun t _ => single_site_in_admissible_set B h t)

theorem field_additive_field_decomposition_admissible_set_3 (h' : parameter_constraints_modular_lift_approximations σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (approx_set_is_approx B σ).is_cone_projection_closure
  have hL := single_site_in_admissible_set B h
  have hL' := single_site_in_admissible_set B h'
  show V B (a + a') ⊞₂ span_of_finset_pairwise Finset.univ (fun t => linear_combination_of_evaluations B ((b + b') t) t) =
    (V B a ⊞₂ span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b t) t) ⊞₂
      (V B a' ⊞₂ span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b' t) t)
  rw [V_add B h.base h'.base, finite_sum_congruence_scaled_grid_lattice_3 (u := fun t => linear_combination_of_evaluations B ((b + b') t) t)
    (v := fun t => linear_combination_of_evaluations B (b t) t ⊞₂ linear_combination_of_evaluations B (b' t) t) fun t _ => linear_map_additive B (h.val_power_bound t) (h'.val_power_bound t) t,
    flat.finset_sum_distributes_over_binary_op (fun t _ => hL t) fun t _ => hL' t]
  exact flat.parallelogram_law_multilinear_form_constructions (vv_pair_in_set B h) (vv_pair_in_set B h')
    (flat.finsum_mem_cone fun t _ => hL t) (flat.finsum_mem_cone fun t _ => hL' t)

theorem field_annihilates_dual {y : M.F} (hy : B.is_orthogonal_to_span y) : fin_sum_inclusion y (field B a b) = 0 := by
  have comm := approx_set_is_approx B σ
  have flat := comm.is_cone_projection_closure.subset_cone_is_cone (comm.zero_set_is (approx_set_covers hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ special_inverse_set (approx_set_construction B σ) ∧ fin_sum_inclusion y x = 0} :=
    ⟨vv_pair_in_set B h, v_annihilates_dual hy h.base⟩
  have hL : ∀ t, linear_combination_of_evaluations B (b t) t ∈ {x | x ∈ special_inverse_set (approx_set_construction B σ) ∧ fin_sum_inclusion y x = 0} := fun t =>
    ⟨single_site_in_admissible_set B h t, (admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.is_orthogonal_to_span_generalized hy (h.val_power_bound t)).1 _ (one_point_embedding_nonzero t)⟩
  exact (flat.box _ hV _ (flat.finsum_mem_cone fun t _ => hL t)).2

open Classical in
theorem field_decomposition_two_sites (hst : s ≠ t) : field B a b = linear_combination_of_evaluations B (a + b s) s ⊞₂ linear_combination_of_evaluations B (a + b t) t ⊞₂
    span_of_finset_pairwise ((Finset.univ.erase s).erase t) fun u => linear_combination_of_evaluations B (b u) u := by
  have flat := (approx_set_is_approx B σ).is_cone_projection_closure
  have hL := single_site_in_admissible_set B h
  show V B a ⊞₂ span_of_finset_pairwise Finset.univ (fun u => linear_combination_of_evaluations B (b u) u) = _
  rw [flat.fin2_sum_eq_binary_op hst hL, ← flat.shift_associativity (vv_pair_in_set B h) (flat.box _ (hL s) _ (hL t))
    (flat.finsum_mem_cone fun u _ => hL u), (lipschitz_homomorphism_fiber_function.v_vprime_decomposition_lipschitz_homomorphism_fiber_function B h.base hst).1,
    pairing_add_decompose B h.base h.base (h.val_power_bound s) (h.val_power_bound t) hst]

theorem field_decomposition_vanishing_sites (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = linear_combination_of_evaluations B (a + b s) s ⊞₂ linear_combination_of_evaluations B (a + b t) t := by
  classical
  rw [field_decomposition_two_sites B h hst, finset_sum_eq_zero_of_all_zero fun u hu => ?_, op_zero_right]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact B_F_zero_on_Ico B (h.val_power_bound u) (one_point_embedding_nonzero u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem field_decomposition_single_site (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ linear_combination_of_evaluations B (b s) s := by
  have flat := (approx_set_is_approx B σ).is_cone_projection_closure
  show V B a ⊞₂ span_of_finset_pairwise Finset.univ (fun u => linear_combination_of_evaluations B (b u) u) = _
  rw [flat.finprod_single (u := fun u => linear_combination_of_evaluations B (b u) u) (Finset.mem_univ s) (single_site_in_admissible_set B h s)
    fun u _ hu => B_F_zero_on_Ico B (h.val_power_bound u) (one_point_embedding_nonzero u) (h0 u hu)]

theorem field_lipschitz_estimate {σ'} (h' : parameter_constraints_modular_lift_approximations σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (linear_combination_of_evaluations B (b t) t) (linear_combination_of_evaluations B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => distance_upper_bound_orthogonal_lift_decomposition B (h.val_power_bound t) (h'.val_power_bound t) (one_point_embedding_nonzero t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
  have := dist_bound_via_f_zero B h.base h'.base hε ha
  have := dist_weighted_avg_le_sum_dist Finset.univ (fun t => linear_combination_of_evaluations B (b t) t) fun t => linear_combination_of_evaluations B (b' t) t
  nlinarith

theorem quadratic_form_integrable_field_decomposition_admissible_set_3 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => quadratic_form_energy_lipschitz_homomorphism_fiber_function (a μ) fun t => b t μ) m :=
  ((product_gamma_integrable h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((product_gamma_integrable (h.val_power_bound t) h.base hm).const_mul 2).add (product_gamma_integrable (h.val_power_bound t) (h.val_power_bound t) hm))

theorem field_squared_norm_integral : p_adic_norm_formula (field B a b) ^ 2 = ∫ μ, quadratic_form_energy_lipschitz_homomorphism_fiber_function (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (approx_set_is_approx B σ).is_cone_projection_closure
  have hV := vv_pair_in_set B h
  have hL := single_site_in_admissible_set B h
  have hS := flat.finsum_mem_cone fun t (_ : t ∈ Finset.univ) => hL t
  have supp := admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero B
  have h_integrability_ab := product_gamma_integrable h.base h.base supp
  have integrability_a_b_over_mu := fun t => product_gamma_integrable (h.val_power_bound t) h.base supp
  have integrability_2 := fun t => product_gamma_integrable (h.val_power_bound t) (h.val_power_bound t) supp
  have norm_bound_from_int : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((integrability_a_b_over_mu t).const_mul 2).add (integrability_2 t)
  have h_inner_prod_integral : fin_sum_inclusion (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := swap_ne_identity (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := disjoint_separating_sets B hn
    have h_k_upper_2 : V B a ∈ 𝒦 := by
      rw [(V_decomposition_via_swap B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(V_decomposition_via_swap B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ h_k_upper_2, hermitian_trace_form_symmetric, pairing_integral_formula_lipschitz_homomorphism_fiber_function B h.base h.base,
      hermitian_trace_form_symmetric, pairing_integral_formula_lipschitz_homomorphism_fiber_function B h.base h.base]
    ring
  have inner_product_sum_eq : ∑ t, fin_sum_inclusion (V B a) (linear_combination_of_evaluations B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [hermitian_trace_form_symmetric, pairing_integral_formula_lipschitz_homomorphism_fiber_function B (h.val_power_bound t) h.base]
  have inner_prod_sum_eq : ∑ t, ∑ u, fin_sum_inclusion (linear_combination_of_evaluations B (b t) t) (linear_combination_of_evaluations B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [lipschitz_homomorphism_fiber_function.inner_product_vv_same_diff B (h.val_power_bound t) (h.val_power_bound _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, quadratic_form_energy_lipschitz_homomorphism_fiber_function (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (h_integrability_ab.const_mul 2) (integrable_finsetSum _ fun t _ => norm_bound_from_int t),
      integral_const_mul, integral_finsetSum _ fun t _ => norm_bound_from_int t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((integrability_a_b_over_mu t).const_mul 2) (integrability_2 t), integral_const_mul]
  have h_claim_2 :
      fin_sum_inclusion (span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b t) t) (span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b t) t) =
      ∑ t, ∑ u, fin_sum_inclusion (linear_combination_of_evaluations B (b t) t) (linear_combination_of_evaluations B (b u) u) := by
    rw [flat.pairing_finset_sum hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [hermitian_trace_form_symmetric, flat.pairing_finset_sum (hL t) fun u _ => hL u]
  show p_adic_norm_formula (V B a ⊞₂ span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B (b t) t) ^ 2 = _
  rw [← norm_sq_eq_sq_norm, flat.add _ hV _ hS _ (flat.box _ hV _ hS), hermitian_trace_form_symmetric _ (V B a), hermitian_trace_form_symmetric _ (span_of_finset_pairwise _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, hermitian_trace_form_symmetric (span_of_finset_pairwise _ _) (V B a),
    flat.pairing_finset_sum hV fun t _ => hL t, h_claim_2, h_inner_prod_integral, inner_product_sum_eq, inner_prod_sum_eq, rhs]
  ring

end parameter_constraints_modular_lift_approximations

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

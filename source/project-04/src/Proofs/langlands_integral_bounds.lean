module

public import Proofs.lipschitz_fiber_function

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M)

section section_name_21
variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') {d : finsupp_zmod_p p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem ae_mem_Ico_one_p {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_gamma {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((ae_mem_Ico_one_p h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem linear_gaussian_integrable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_gamma (hγ.mul hγ') h
include hd
include hγ' in
theorem f_well_defined_ae (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.f_well_defined_ae hγ hγ' ((ae_mem_Ico_one_p B.complement_Ico_measure_zero).mono h) hd
theorem B_F_zero_of_vanishing_on_Ico (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [f_well_defined_ae B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.F_nnreal_smul hγ 0 hd, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
include hγ' in
theorem dist_bound_via_meet {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := linear_gaussian_integrable hγ hγ B.complement_Ico_measure_zero
  have i₂ := linear_gaussian_integrable hγ' hγ' B.complement_Ico_measure_zero
  have i₃ := (linear_gaussian_integrable hγ hγ' B.complement_Ico_measure_zero).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, B.f_f_invariant_under_relation hγ hγ hd, B.f_f_invariant_under_relation hγ' hγ' hd, B.f_f_invariant_under_relation hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((ae_mem_Ico_one_p B.complement_Ico_measure_zero).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end section_name_21

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
theorem exists_compact_containing_evaluations (h : s ≠ t) : ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧ ∀ γ, measurable_bdd_above_condition p γ → linear_map_preserves_reduction B γ s ∈ 𝒦 ∧ linear_map_preserves_reduction B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := linear_independent_implies_dual_functionals _ (pair_linear_independent_lipschitz_homomorphism_fiber_function_2 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_comm_sum_sum_sum _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def one_point_inversion (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem swap_zero_infinity_ne_id (t : OnePoint (ZMod p)) : one_point_inversion t ≠ t := by induction t <;> simp [one_point_inversion]
include hγ
theorem V_scales_linearly (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.F_nnreal_smul hγ c (basis_ne_zero_x 0), B.F_nnreal_smul hγ c (basis_ne_zero_x 1), smul_sup_x]
include hγ'
theorem V_additive_pair_identity {β β'} (hβ : measurable_bdd_above_condition p β) (hβ' : measurable_bdd_above_condition p β') (h : s ≠ t) :
    linear_map_preserves_reduction B γ s ⊞₂ linear_map_preserves_reduction B γ' t ⊞₂ (linear_map_preserves_reduction B β s ⊞₂ linear_map_preserves_reduction B β' t) = linear_map_preserves_reduction B (γ + β) s ⊞₂ linear_map_preserves_reduction B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := exists_compact_containing_evaluations B h
  rw [flat.add_add_comm_cone (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.indicator_add_union hγ hβ (one_point_map_nonzero_probabilistic_independence_bounds s), ← B.indicator_add_union hγ' hβ' (one_point_map_nonzero_probabilistic_independence_bounds t)]
theorem V_add_homomorphism : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := swap_zero_infinity_ne_id (p := p) OnePoint.infty
  rw [(V_decomposition_for_distinct B (hγ.add hγ') h).1, (V_decomposition_for_distinct B hγ h).1, (V_decomposition_for_distinct B hγ' h).1, V_additive_pair_identity B hγ hγ hγ' hγ' h]
theorem pairing_formula_integral (t) : inner_product_form (linear_map_preserves_reduction B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := exists_compact_containing_evaluations B (swap_zero_infinity_ne_id t)
  rw [(V_decomposition_for_distinct B hγ' (swap_zero_infinity_ne_id t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    inner_product_lipschitz_homomorphism_fiber_function B hγ hγ', inner_product_lipschitz_homomorphism_fiber_function B hγ hγ']
  simp [(swap_zero_infinity_ne_id t).symm]
theorem dist_bound_by_f_zero {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_bound_via_meet B hγ hγ' (basis_ne_zero_x 0) hε h
  have h₁ := dist_bound_via_meet B hγ hγ' (basis_ne_zero_x 1) hε h
  exact (shift_isometry _ _ _ _).trans (by linarith)
end Frame

def sigma_dependent_set (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, measurable_bdd_above_condition p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, measurable_bdd_above_condition p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (linear_map_preserves_reduction B b t, hyp B b (one_point_inversion t))}
theorem sigma_set_has_property (σ : ℝ → OnePoint (ZMod p)) : pair_sum_zero_structure (sigma_dependent_set B σ) where
  H_dominates_image := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [v_and_v_prime_orthogonal B ha, B.H_dominates_image hb (bilinear_form_is_unit _) (pairwise_nonzero (swap_zero_infinity_ne_id t))]
  step_bound_transfer := by
    have ne := swap_zero_infinity_ne_id (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(V_decomposition_for_distinct B ha ne).1, (V_decomposition_for_distinct B ha ne).2]
        exact ⟨sieve_parameter_conditions.box (v_and_v_prime_orthogonal B ha') (triple_independent B ha' ha _).2.1 (triple_independent B ha' ha _).2.1,
          sieve_parameter_conditions.box (v_and_v_prime_orthogonal B ha') (triple_independent B ha' ha _).2.2 (triple_independent B ha' ha _).2.2⟩
      · have o := B.H_dominates_image hb' (bilinear_form_is_unit _) (pairwise_nonzero (swap_zero_infinity_ne_id t'))
        have k := symmetric_relation_transfer o (v_and_v_prime_orthogonal B ha) (((v_and_v_prime_orthogonal B ha).step_decomposition_iff _).2 (triple_independent B ha hb' t').2.1)
          (((v_and_v_prime_orthogonal B ha).step_decomposition_iff _).2 (triple_independent B ha hb' (one_point_inversion t')).2.2)
        exact ⟨(o.step_decomposition_iff _).1 k.1, (o.step_decomposition_iff _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(triple_independent B ha' hb t).2.1, (triple_independent B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [sieve_parameter_conditions, inner_product_lipschitz_homomorphism_fiber_function B hb hb', inner_product_hyp B hb hb', inner_product_hyp_hyp B hb hb', dist_symm_normed_cone_structure (hyp B b _) (linear_map_preserves_reduction B b' t),
          inner_product_hyp B hb' hb, (swap_zero_infinity_ne_id t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have k_nonneg : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [sieve_parameter_conditions, orthogonality_all_pairs B hb hb' h0, dist_symm_normed_cone_structure (hyp B b _) (linear_map_preserves_reduction B b' t'), orthogonality_all_pairs B hb' hb k_nonneg]
theorem apply_twist_preserves_support {B : admissible_data_probabilistic_independence_bounds p M} {y : M.F} (h : B.is_invariant y) (σ) : bounded_pairwise_condition (sigma_dependent_set B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(nonneg_pairing_from_positive ha h).triple_independent ha, (nonneg_pairing_from_positive hb h).eval_at_s_eq_eval_at_t_plus_offset hb (swap_zero_infinity_ne_id t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ box_finset_sum Finset.univ fun t => linear_map_preserves_reduction B (b t) t
def quadratic_form_value_lipschitz_homomorphism_fiber_function (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure tendsto_cubic_bound (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : measurable_bdd_above_condition p a
  distance_p1X_2L : ∀ t, measurable_bdd_above_condition p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace tendsto_cubic_bound
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : tendsto_cubic_bound σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem vv_pair_in_set : V B a ∈ special_inverse_set (sigma_dependent_set B σ) := (sigma_set_has_property B σ).mem_2 (.inl ⟨a, h.base, rfl⟩)
theorem component_in_admissible_set (t) : linear_map_preserves_reduction B (b t) t ∈ special_inverse_set (sigma_dependent_set B σ) :=
  (sigma_set_has_property B σ).mem_2 (.inr ⟨b t, t, h.distance_p1X_2L t, h.supp t, rfl⟩)
theorem mem_2 : field B a b ∈ special_inverse_set (sigma_dependent_set B σ) :=
  (sigma_set_has_property B σ).zero_in_projection.box _ (h.vv_pair_in_set B) _ ((sigma_set_has_property B σ).zero_in_projection.finsum_mem_cone fun t _ => h.component_in_admissible_set B t)
theorem field_additive_field_decomposition_admissible_set_2 (h' : tendsto_cubic_bound σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (sigma_set_has_property B σ).zero_in_projection
  rw [field, field, field, flat.add_add_comm_cone (h.vv_pair_in_set B) (flat.finsum_mem_cone fun t _ => h.component_in_admissible_set B t) (h'.vv_pair_in_set B)
    (flat.finsum_mem_cone fun t _ => h'.component_in_admissible_set B t), V_add_homomorphism B h.base h'.base,
    ← flat.finsum_distrib (fun t _ => h.component_in_admissible_set B t) fun t _ => h'.component_in_admissible_set B t]
  exact congrArg _ (finsum_congr_probabilistic_independence_bounds fun t _ => B.indicator_add_union (h.distance_p1X_2L t) (h'.distance_p1X_2L t) (one_point_map_nonzero_probabilistic_independence_bounds t))
theorem field_orthogonal_to_support {y : M.F} (hy : B.is_invariant y) : inner_product_form y (field B a b) = 0 := by
  have cone := (sigma_set_has_property B σ).zero_in_ker_subset (apply_twist_preserves_support hy σ)
  have complex_bounded_order_estimate : ∀ γ, measurable_bdd_above_condition p γ → ∀ t, inner_product_form y (linear_map_preserves_reduction B γ t) = 0 := fun γ hγ t => (hy.invariant_extends_to_all_levels hγ).1 _ (one_point_map_nonzero_probabilistic_independence_bounds t)
  refine (cone.box _ ⟨h.vv_pair_in_set B, ?_⟩ _ (cone.box_finset_sum fun t _ => ⟨h.component_in_admissible_set B t, complex_bounded_order_estimate _ (h.distance_p1X_2L t) t⟩)).2
  have pos := nonneg_pairing_from_positive h.base hy
  have pair := V_decomposition_for_distinct B h.base (swap_zero_infinity_ne_id OnePoint.infty)
  have h₁ : 0 ≤ inner_product_form y (V B a) := pair.1 ▸ nonneg_of_nonneg_add (pos _).1 (pos _).1
  have h₂ : 0 ≤ inner_product_form y (V' B a) := pair.2 ▸ nonneg_of_nonneg_add (pos _).2 (pos _).2
  linarith [(v_and_v_prime_orthogonal B h.base).mirror_inner_product_nonpos y]
open Classical in
theorem field_decompose_two_terms (hst : s ≠ t) : field B a b = linear_map_preserves_reduction B (a + b s) s ⊞₂ linear_map_preserves_reduction B (a + b t) t ⊞₂
    box_finset_sum ((Finset.univ.erase s).erase t) fun u => linear_map_preserves_reduction B (b u) u := by
  have flat := (sigma_set_has_property B σ).zero_in_projection
  rw [field, flat.finsum_fin_two hst (h.component_in_admissible_set B), ← flat.shift_assoc (h.vv_pair_in_set B)
    (flat.box _ (h.component_in_admissible_set B s) _ (h.component_in_admissible_set B t)) (flat.finsum_mem_cone fun u _ => h.component_in_admissible_set B u),
    (V_decomposition_for_distinct B h.base hst).1, V_additive_pair_identity B h.base h.base (h.distance_p1X_2L s) (h.distance_p1X_2L t) hst]
theorem field_decompose_two_nonzero (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = linear_map_preserves_reduction B (a + b s) s ⊞₂ linear_map_preserves_reduction B (a + b t) t := by
  rw [h.field_decompose_two_terms B hst, finsum_eq_zero_of_all_zero_probabilistic_independence_bounds, infop_zero_right]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact B_F_zero_of_vanishing_on_Ico B (h.distance_p1X_2L u) (one_point_map_nonzero_probabilistic_independence_bounds u) (h0 u hu.2.1 hu.1)
theorem field_decompose_one_nonzero (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ linear_map_preserves_reduction B (b s) s := by
  rw [field, (sigma_set_has_property B σ).zero_in_projection.finsum_single_eq (u := fun t => linear_map_preserves_reduction B (b t) t) (Finset.mem_univ s) (h.component_in_admissible_set B s)
    fun u _ hu => B_F_zero_of_vanishing_on_Ico B (h.distance_p1X_2L u) (one_point_map_nonzero_probabilistic_independence_bounds u) (h0 u hu)]
theorem field_lipschitz_bound {σ'} (h' : tendsto_cubic_bound σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (shift_isometry _ _ _ _).trans (add_le_add (dist_bound_by_f_zero B h.base h'.base hε ha) ((finset_barycenter_lipschitz _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_bound_via_meet B (h.distance_p1X_2L t) (h'.distance_p1X_2L t) (one_point_map_nonzero_probabilistic_independence_bounds t) hε (hb t)
theorem quadratic_form_integrable_field_decomposition_admissible_set_2 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => quadratic_form_value_lipschitz_homomorphism_fiber_function (a μ) fun t => b t μ) m :=
  ((linear_gaussian_integrable h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((linear_gaussian_integrable (h.distance_p1X_2L t) h.base hm).const_mul 2).add (linear_gaussian_integrable (h.distance_p1X_2L t) (h.distance_p1X_2L t) hm))
theorem field_norm_squared_integral : norm_from_origin (field B a b) ^ 2 = ∫ μ, quadratic_form_value_lipschitz_homomorphism_fiber_function (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (sigma_set_has_property B σ).zero_in_projection
  have mem := fun t (_ : t ∈ Finset.univ) => h.component_in_admissible_set B t
  have span_of_evaluation_family : inner_product_form (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (V_decomposition_for_distinct B h.base (swap_zero_infinity_ne_id OnePoint.infty)).1
    have add := sieve_parameter_conditions.norm_add_distrib (v_and_v_prime_orthogonal B h.base) (triple_independent B h.base h.base (one_point_inversion OnePoint.infty)).2.1
      (triple_independent B h.base h.base OnePoint.infty).2.1
    rw [← pair, dist_symm_normed_cone_structure _ (linear_map_preserves_reduction B a _), dist_symm_normed_cone_structure _ (linear_map_preserves_reduction B a _), pairing_formula_integral B h.base h.base,
      pairing_formula_integral B h.base h.base] at add
    rw [add, two_mul]
  have full_commutation_relation_product : ∀ t, inner_product_form (box_finset_sum Finset.univ fun u => linear_map_preserves_reduction B (b u) u) (linear_map_preserves_reduction B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [dist_symm_normed_cone_structure _ (linear_map_preserves_reduction B (b t) t), flat.pair_finsum_distrib (h.component_in_admissible_set B t) mem, inner_product_lipschitz_homomorphism_fiber_function B (h.distance_p1X_2L t) (h.distance_p1X_2L _)]
  have ad_module_type : ∀ t, inner_product_form (V B a) (linear_map_preserves_reduction B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [dist_symm_normed_cone_structure, pairing_formula_integral B (h.distance_p1X_2L t) h.base]
  have i₁ := (linear_gaussian_integrable h.base h.base B.complement_Ico_measure_zero).const_mul 2
  have i₂ := fun t => (linear_gaussian_integrable (h.distance_p1X_2L t) h.base B.complement_Ico_measure_zero).const_mul 2
  have i₃ := fun t => linear_gaussian_integrable (h.distance_p1X_2L t) (h.distance_p1X_2L t) B.complement_Ico_measure_zero
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, norm_add_sq_x, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, span_of_evaluation_family, flat.pair_finsum_distrib (flat.finsum_mem_cone mem) mem,
    flat.pair_finsum_distrib (h.vv_pair_in_set B) mem]
  simp only [full_commutation_relation_product, ad_module_type, quadratic_form_value_lipschitz_homomorphism_fiber_function]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end tendsto_cubic_bound

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

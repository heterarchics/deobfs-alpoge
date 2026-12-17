module

public import Proofs.approx_agreement_equiv
public import Proofs.clamped_floor_filtration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
open Set

private def auxiliary_polynomial_variable_filtration_witt_coefficient (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem floor_disagreement_measurable_probabilistic_independence_bounds_2 (J i : ℕ) : MeasurableSet (auxiliary_polynomial_variable_filtration_witt_coefficient J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem floor_disagreement_integer_witness_probabilistic_independence_bounds_2 {J i : ℕ} (left_kernel_of_one_minus_eps : 0 < J) {q : ℝ × ℝ} (h : q ∈ auxiliary_polynomial_variable_filtration_witt_coefficient J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 left_kernel_of_one_minus_eps
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have eval_mv_poly_map : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, eval_mv_poly_map]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem floor_disagreement_pairwise_disjoint {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => auxiliary_polynomial_variable_filtration_witt_coefficient J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := floor_disagreement_integer_witness_probabilistic_independence_bounds_2 i.pos h
  obtain ⟨k', h₃, h₄⟩ := floor_disagreement_integer_witness_probabilistic_independence_bounds_2 i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem eq_sSup_level_set {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ auxiliary_polynomial_variable_filtration_witt_coefficient J i) {m : ℤ}
    (hm : m = clamped_floor R' (Q * J * (a + b) + 0)) :
    clamped_floor R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clamped_floor R (Q * -b + (i : ℕ) / J) := by
  have left_kernel_of_one_minus_eps : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos left_kernel_of_one_minus_eps, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, clamped_floor_eq_floor hV] at hm
  rw [clamped_floor_eq_floor (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    clamped_floor_eq_floor (bound (by rwa [abs_neg]) (by positivity) ((div_le_one left_kernel_of_one_minus_eps).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] {Λ : chain_threshold_structure K} {α α' β β' : M.F}

omit [Infinite K] in
theorem paired_relation.box_product_relation (H : paired_relation α α' β β') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (α ⊞₂ β) (α' ⊞₂ β') ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') α ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.orthogonal_pair.relation_symmetry_transfer H.orthogonality_pair H.step_bound_transfer.1 H.step_bound_transfer.2
  have k₁ := (H.orthogonal_pair.step_decomposition_iff _).1 k.1
  have k₂ := (H.orthogonal_pair.step_decomposition_iff _).1 k.2
  obtain ⟨o, par⟩ := normed_smul_metric_space.box_product_relation H.orthogonal_pair H.orthogonality_pair k₁ k₂
  exact ⟨o, (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff o _).2 (par _ k₁ ((H.orthogonality_pair.step_decomposition_iff _).1 H.orthogonality_pair.mirror_point_n)),
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff o _).2 (par _ k₂ ((H.orthogonality_pair.step_decomposition_iff _).1 H.orthogonality_pair.mirror_point_n_prime))⟩

omit [Infinite K] in
theorem paired_relation.box_product_projection_bound (H : paired_relation α α' β β') {κ θ R e} (he : coupling_condition (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' (choose_valuation_data p H.orthogonality_pair j τ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' (choose_valuation_data p H.orthogonality_pair j τ ϱ).z' :=
  (p_power_coupling_exists p H.orthogonality_pair j τ ϱ).relation_from_ordered_pair e.H_dominates_image (he.step_bound_transfer H.box_product_relation.2.1) (he.step_bound_transfer H.box_product_relation.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def preimage_2 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem large_value_set_measurable_probabilistic_independence_bounds_2 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (preimage_2 a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem large_value_measure_tends_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (preimage_2 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (preimage_2 a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (large_value_set_measurable_probabilistic_independence_bounds_2 ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, preimage_2 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem step_function_distance_bound_probabilistic_independence_bounds_2 (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') (ξ.support_pair t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : matrix_step_filtration_foundations.pair_with_step_bound M} (he : coupling_condition (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : compatible_triple e c fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    valued_lattice.join_meet_val_diff ((ξ.proj_map_x j s c).step t) ((ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (preimage_2 a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' auxiliary_polynomial_variable_filtration_witt_coefficient J i) := by
  have upper_half_digit := Φ.lp_element_measurable ha
  have reduction_maps_element_into_image := Φ.lp_element_measurable hb
  let k : ℤ → ℤ := fun m => if m ∈ integer_interval_from_radius e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := exists_glued_object (R := ϱ * p ^ j + (integer_interval_from_radius e).sup fun m => (k m).natAbs) e
    (fun m => shift_by_integer_probabilistic_independence_bounds (choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (p_power_coupling_exists p H.orthogonality_pair j _ ϱ).range.le (by
      by_cases hm : m ∈ integer_interval_from_radius e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => shift_preserves_relation_probabilistic_independence_bounds (H.box_product_projection_bound he j _ ϱ) _
  rw [← eq_of_chain_x j s hc hc' ξ (fun t => he.step_bound_transfer (hξ t)) fun m => H.box_product_projection_bound he j _ ϱ]
  have fin_prod_embedding := he.fin_prod_embedding (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, clamped_floor (2 * J * (ϱ * p ^ j)) x ∈ integer_interval_from_radius e := fun x => by
    rw [integer_interval_from_radius, he.range]
    exact clamped_floor_bounded _ x
  refine (hc'.fin_prod_embedding fin_prod_embedding (fun ω => mem _) fun m => ((p_power_coupling_exists p H.orthogonality_pair j _ ϱ).fin_prod_embedding ha ha').shift (k m)).filtration_pair_step_bound
    ((p_power_coupling_exists p hβ j _ ϱ).fin_prod_embedding hb' (by simpa only [neg_neg] using hb))
    ((large_value_set_measurable_probabilistic_independence_bounds_2 upper_half_digit reduction_maps_element_into_image ϱ).union ((floor_disagreement_measurable_probabilistic_independence_bounds_2 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [preimage_2, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact eq_sSup_level_set (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem sqrt_4x_le_x_over_tau_plus_tau {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem equidistribution_covering_bound (hM : M.top_val = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') (ξ.support_pair t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound J : ℕ, 0 < J ∧ ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (c : Fin J → matrix_step_filtration_foundations.pair_with_step_bound M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      coupling_condition (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, compatible_triple e (c i) fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.orthogonal_pair.relation_symmetry_transfer H.orthogonality_pair H.step_bound_transfer.1 H.step_bound_transfer.2
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.orthogonal_pair, H.orthogonality_pair], fun i j => by
      cases i <;> cases j
      exacts [⟨H.orthogonal_pair.mirror_point_n, H.orthogonal_pair.mirror_point_n_prime⟩, swap, H.step_bound_transfer, ⟨H.orthogonality_pair.mirror_point_n, H.orthogonality_pair.mirror_point_n_prime⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.pair_rep_existence
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, h_tau_pos⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  obtain ⟨j_lower_bound, h_eventually_bound_2⟩ := eventually_atTop.1
    ((large_value_measure_tends_zero (ν := ν) (Φ.lp_element_measurable ha) (Φ.lp_element_measurable hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨j_lower_bound, J, Nat.cast_pos.1 hJ₀, fun ϱ h_kernel_cond j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := coupling_exists H.box_product_relation.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_glued_object e
    (fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (p_power_coupling_exists p H.orthogonality_pair j _ ϱ).range.le)
    fun m => H.box_product_projection_bound he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' auxiliary_polynomial_variable_filtration_witt_coefficient J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have upper_half_digit := Φ.lp_element_measurable ha
    have reduction_maps_element_into_image := Φ.lp_element_measurable hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (floor_disagreement_measurable_probabilistic_independence_bounds_2 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (floor_disagreement_pairwise_disjoint ne).preimage _
    rwa [Φ.measure_univ_equals_volume, show top_val (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := step_function_structure_entropy_decomposition_determinant.dist_bound_via_truncation_orthogonal_pair_lattice_steps_2 (step_function_distance_bound_probabilistic_independence_bounds_2 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (ξ.proj_map_norm_preserved j s _), step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (ξ.proj_map_norm_preserved j s _), ← hB] at h₁
    have h₂ : ν.real (preimage_2 (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (h_eventually_bound_2 ϱ h_kernel_cond) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := sqrt_4x_le_x_over_tau_plus_tau (measureReal_nonneg (μ := ν) (s := preimage_2 (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at left_kernel_of_one_minus_eps
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left h_tau_pos hJ₀.le]

end entropy_decomposition_determinant.probabilistic_independence_bounds

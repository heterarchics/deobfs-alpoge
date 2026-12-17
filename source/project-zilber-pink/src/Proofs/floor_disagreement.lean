module

public import Proofs.approx_agreement_lattice
public import Proofs.clamped_floor_filtration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
open Set
private def relation_transfer_via_frobenius_lift (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem floor_disagreement_measurable_probabilistic_independence_bounds_3 (J i : ℕ) : MeasurableSet (relation_transfer_via_frobenius_lift J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem floor_disagreement_integer_witness_probabilistic_independence_bounds_3 {J i : ℕ} (left_kernel_of_one_minus_eps : 0 < J) {q : ℝ × ℝ} (h : q ∈ relation_transfer_via_frobenius_lift J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 left_kernel_of_one_minus_eps
  set d := (J : ℝ) * (q.1 - q.2)
  have val_power_bound : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem floor_disagreement_sets_pairwise_disjoint {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => relation_transfer_via_frobenius_lift J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := floor_disagreement_integer_witness_probabilistic_independence_bounds_3 i.pos h
  obtain ⟨l, hl, hl'⟩ := floor_disagreement_integer_witness_probabilistic_independence_bounds_3 i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | span_of_algebra_map_image
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem eq_sSup {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ relation_transfer_via_frobenius_lift J i) {m : ℤ} (hm : m = clamped_floor R' (Q * J * (a + b) + 0)) :
    clamped_floor R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clamped_floor R (Q * -b + (i : ℕ) / J) := by
  have left_kernel_of_one_minus_eps : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have prod_monic : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg prod_monic (sub_nonneg.2 a₂)) (mul_nonneg prod_monic (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg prod_monic (sub_nonneg.2 b₂)) (mul_nonneg prod_monic (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, clamped_floor_eq_floor]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 left_kernel_of_one_minus_eps.le, mul_nonneg pb.1 left_kernel_of_one_minus_eps.le,
      mul_nonneg pa.2 left_kernel_of_one_minus_eps.le, mul_nonneg pb.2 left_kernel_of_one_minus_eps.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one left_kernel_of_one_minus_eps).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [clamped_floor_eq_floor (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    clamped_floor_eq_floor (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [relation_transfer_via_frobenius_lift, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] {Λ : chain_threshold_structure K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem paired_relation.relation_pair_compatibility (H : paired_relation α α' β β') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (α ⊞₂ β) (α' ⊞₂ β') ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') α ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨h_sym_transfer, sym_relation_transfer⟩ := H.orthogonal_pair_2.equivalence_respects_pairing H.orthogonality_pair H.transitive_via.1 H.transitive_via.2
  have par := fun z hz => (H.orthogonal_pair_2.bilinear_form_tau_equivalence z).1 hz
  obtain ⟨o, sum⟩ := normed_smul_metric_space.relation_pair_compatibility H.orthogonal_pair_2 H.orthogonality_pair (par _ h_sym_transfer) (par _ sym_relation_transfer)
  refine ⟨o, (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence o _).2 (sum _ (par _ h_sym_transfer) ?_),
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence o _).2 (sum _ (par _ sym_relation_transfer) ?_)⟩
  exacts [(H.orthogonality_pair.bilinear_form_tau_equivalence _).1 H.orthogonality_pair.mirror_point_n, (H.orthogonality_pair.bilinear_form_tau_equivalence _).1 H.orthogonality_pair.between_self]
omit [Infinite K] in
theorem paired_relation.z_components_satisfy_approximation (H : paired_relation α α' β β') {κ θ R e}
    (he : approx_pair_structure_probabilistic_independence_bounds (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (choose_valuation_data p H.orthogonality_pair j τ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (choose_valuation_data p H.orthogonality_pair j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.relation_pair_compatibility
  obtain ⟨c, c'⟩ := (prime_power_approx_pair p H.orthogonality_pair j τ ϱ).approx_pair_relation_transfer o k k'
  exact ⟨he.transitive_via c, he.transitive_via c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def bound_witness (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem large_value_set_measurable_probabilistic_independence_bounds_3 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (bound_witness a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem large_value_set_measure_tends_to_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (bound_witness a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (bound_witness a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [bound_witness, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, bound_witness a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [bound_witness, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (large_value_set_measurable_probabilistic_independence_bounds_3 ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem step_function_distance_bound_probabilistic_independence_bounds_3 (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (ξ.box_sum_over_finite_set t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : matrix_step_filtration_foundations.pair_with_step_bound M}
    (he : approx_pair_structure_probabilistic_independence_bounds (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : compatible_triple e c fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    valued_lattice.D1_lt_d ((ξ.proj_map_x j s c).step t) ((ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (bound_witness a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' relation_transfer_via_frobenius_lift J i) := by
  set cs := fun m : ℤ => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ height_range_card e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have nat_abs_le_sup : ∀ m, (k m).natAbs ≤ (height_range_card e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ height_range_card e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have derivation_vanishes_on_k0 := fun m : ℤ => H.z_components_satisfy_approximation (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := exists_glued_approx_family e (fun m => approx_pair_shift_probabilistic_independence_bounds_3 (cs m) (k m))
    (fun m => add_le_add (prime_power_approx_pair p H.orthogonality_pair j _ ϱ).range.le (nat_abs_le_sup m))
    fun m => approx_pair_shift_preserves_relation (derivation_vanishes_on_k0 m) _
  rw [← independent_of_chain j s hc hc' ξ (fun t => he.transitive_via (hξ t)) derivation_vanishes_on_k0]
  have h_bounded_dependence : ∀ x, clamped_floor (2 * J * (ϱ * p ^ j)) x ∈ height_range_card e := fun x => by
    rw [height_range_card, he.range]; exact floor_mem_Icc _ x
  have lv := hc'.compatible_structure_canonical_family (he.compatible_structure_canonical_family (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => h_bounded_dependence _) fun m => ((prime_power_approx_pair p H.orthogonality_pair j _ ϱ).compatible_structure_canonical_family ha ha').shift (k m)
  have step_function_half := (prime_power_approx_pair p hβ j ((i : ℕ) / J) ϱ).compatible_structure_canonical_family hb' (by simpa only [neg_neg] using hb)
  refine lv.step_approximation_bound step_function_half ((large_value_set_measurable_probabilistic_independence_bounds_3 (Φ.measurable_coe_x ha) (Φ.measurable_coe_x hb) ϱ).union
    ((floor_disagreement_measurable_probabilistic_independence_bounds_3 J i).preimage (by have := Φ.measurable_coe_x ha; have := Φ.measurable_coe_x hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [bound_witness, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, h_bounded_dependence, ite_true]; push_cast
  exact eq_sSup (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem sqrt_le_self_power_sqrt_inequalities {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem approximation_existence_probabilistic_independence_bounds_4 (hM : M.lift_sum_formula = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β)
    (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (ξ.box_sum_over_finite_set t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ j_lower_bound J : ℕ, 0 < J ∧ ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (c : Fin J → matrix_step_filtration_foundations.pair_with_step_bound M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ approx_pair_structure_probabilistic_independence_bounds (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, compatible_triple e (c i) fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.orthogonal_pair_2, H.orthogonality_pair], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.orthogonal_pair_2.mirror_point_n, H.orthogonal_pair_2.between_self⟩,
      H.orthogonal_pair_2.equivalence_respects_pairing H.orthogonality_pair H.transitive_via.1 H.transitive_via.2, H.transitive_via,
      ⟨H.orthogonality_pair.mirror_point_n, H.orthogonality_pair.between_self⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.realize_pair_on_flat
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((step_function_structure_entropy_decomposition_determinant.shift_approximates_x ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have h_tau_pos : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  obtain ⟨j_lower_bound, h_eventually_bound_2⟩ := eventually_atTop.1 ((large_value_set_measure_tends_to_zero (ν := ν) (Φ.measurable_coe_x ha)
    (Φ.measurable_coe_x hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨j_lower_bound, J, Nat.cast_pos.1 hJ₀, fun ϱ h_kernel_cond j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_approx_pair H.relation_pair_compatibility.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_glued_approx_family e
    (fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (prime_power_approx_pair p H.orthogonality_pair j _ ϱ).range.le) fun m => H.z_components_satisfy_approximation he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    relation_transfer_via_frobenius_lift J i
  have power_bound_formula : ∀ i, MeasurableSet (B i) := fun i =>
    (floor_disagreement_measurable_probabilistic_independence_bounds_3 J i).preimage (by have := Φ.measurable_coe_x ha; have := Φ.measurable_coe_x hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => power_bound_formula i) fun i _ i' _ ne => (floor_disagreement_sets_pairwise_disjoint ne).preimage _
    rwa [Φ.total_measure_eq, show lift_sum_formula (M.Sub Unit) = 1 from hM] at this
  have reindex_valuation : ∀ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := step_function_structure_entropy_decomposition_determinant.dist_bound_via_truncation_orthogonal_pair_lattice_steps_3 (step_function_distance_bound_probabilistic_independence_bounds_3 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (ξ.proj_map_norm_preserved j s _), step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (ξ.proj_map_norm_preserved j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (bound_witness (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (h_eventually_bound_2 ϱ h_kernel_cond) _)
    have r := (sqrt_le_self_power_sqrt_inequalities measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => reindex_valuation i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at left_kernel_of_one_minus_eps; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left h_tau_pos hJ₀.le]
end entropy_decomposition_determinant.probabilistic_independence_bounds

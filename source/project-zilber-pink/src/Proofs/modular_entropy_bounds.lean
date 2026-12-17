module

public import Proofs.entropy_asymptotic_bounds
public import Proofs.prime_density_filter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
open ultrafilter_growth_data

section Index
variable {σ : Type} [Fintype σ]

theorem density_monotone_equidistribution_zeta_properties_3 {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem density_nonneg_equidistribution_zeta_properties_3 (A : saturation_set → Prop) : 0 ≤ probability_x A := by
  exact measureReal_nonneg

theorem modular_entropy_subadditivity {Z : σ → saturation_set → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    trace_sequence (e7_structure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => uniform_on_integer_interval (Q α)) ≤
      trace_sequence (e7_structure.map fun ω α => Z α ω) p + trace_sequence (p.map fun x α => x α % Q α) (Measure.pi fun α => uniform_on_integer_interval (Q α)) := by
  have := fun α => uniform_mod_is_probability (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    loc_implies_measurable_measure_minkowski_constructions_3 ((probabilistic_independence_bounds.Loc.iInf_mem_x l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (e7_structure.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (total_variation_triangle_inequality _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (data_processing_inequality_entropy_asymptotic_bounds (probabilistic_independence_bounds.Loc.iInf_mem_x l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_equals_product_measure {E : saturation_set → σ → ZMod q} (h : proper_analytic_action_data E) :
    e7_structure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => uniform_on_integer_interval q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := uniform_mod_is_probability hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    loc_implies_measurable_measure_minkowski_constructions_3 (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniform_on_singleton_measure_measure_minkowski_constructions_3 (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold probability_x at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := e7_structure)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem modular_mismatch_entropy_bound {Z : σ → saturation_set → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → saturation_set → ZMod q} (h : proper_analytic_action_data fun ω α => E α ω) :
    trace_sequence (e7_structure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q) ≤
      probability_x fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_equals_product_measure h]
  refine (map_total_variation_leq_disagreement_prob ((probabilistic_independence_bounds.Loc.iInf_mem_x l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem existence_of_good_zmod_approximation {Z : σ → saturation_set → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → saturation_set → ZMod q,
    (proper_analytic_action_data fun ω α => E α ω) ∧ (probability_x fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      trace_sequence (e7_structure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q) := by
  obtain ⟨U, hU⟩ : ∃ U : saturation_set → σ → ZMod q, proper_analytic_action_data U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, probabilistic_independence_bounds.independent_family_measure.probability_of_true_event fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : pair_index_type_entropy_decomposition_determinant := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset pair_index_type_entropy_decomposition_determinant) (fun a => class_with_size_at_least_two.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds {n} ω),
        ⟨(probabilistic_independence_bounds.independent_family_measure.reindex_is_local {n}).comp e, fun c => ?_⟩⟩
      have h2 := probabilistic_independence_bounds.independent_family_measure.uniform_measure_point_mass {n} (e.symm c)
      rw [map_measureReal_apply (probabilistic_independence_bounds.independent_family_measure.uniform_measure_on_finite_set_is_measurable _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg e7_structure.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have p_lifts_to_ring : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have h_conj_witness_2 : Loc fun ω α => Z α ω % (q : ℤ) := (probabilistic_independence_bounds.Loc.iInf_mem_x l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := exists_approximating_function_bounded_by_tv p_lifts_to_ring h_conj_witness_2
  rw [map_equals_product_measure hU, divergence_symmetric] at hg
  refine ⟨fun α => loc_action g fun ω => U ω α, ⟨hU.1.loc_action g, fun c => ?_⟩,
    le_trans (density_monotone_equidistribution_zeta_properties_3 fun ω hω => ?_) hg⟩
  · exact (probabilistic_independence_bounds.prob_action_invariant g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def eval_succ_ring_hom [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem surjective_linear_map [DecidableEq σ] {α γ : σ} (kernel_nonzero : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (eval_succ_ring_hom α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [eval_succ_ring_hom, kernel_nonzero.symm]
  · simp [eval_succ_ring_hom, Function.update_apply, hδ]

end Hom

variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem almost_all_primes_entropy_asymptotic_bounds : ∀ᶠ p in R.density_zero_filter, p.2.Prime := by
  exact R.second_component_in_ultrafilter_limit_independence.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem big_O_prime_filter_equivalence {f g : ℕ × ℕ → ℝ} :
    f =O[R.density_zero_filter] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.density_zero_filter_primes] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.density_zero_filter :=
    mem_of_superset almost_all_primes_entropy_asymptotic_bounds fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.density_zero_filter_primes = R.density_zero_filter :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.density_zero_filter_primes)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem ramification_criterion_big_O {Z : σ → indexed_integer_family_abbrev} : R.modular_asymptotic_boundedness Z ↔
    (fun p : ℕ × Nat.Primes => trace_sequence (e7_structure.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => uniform_on_integer_interval (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.density_zero_filter_primes] fun p => 1 / R.J p.1 := by
  rw [ultrafilter_growth_data.modular_asymptotic_boundedness, big_O_prime_filter_equivalence]
  simp only [uniform_on_integer_interval, Nat.cast_pow]

theorem eventually_j_p_times_n_pow_n_le_exp : ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.log_J_squared p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp tendsto_R_J_atTop).eventually_ge_atTop _).and
      (tendsto_R_J_atTop.eventually_ge_atTop 1)
  rw [R.filter_prod_equiv]
  filter_upwards [R.second_component_in_ultrafilter_limit_independence, R.fst_tendsto_ultrafilter_limit_independence_2.eventually hL] with p hw length_le_diam hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨complexification_tensor_lift_2, left_kernel_of_one_minus_eps⟩ := length_le_diam
  have hle := (R.shifted_submodule_membership hw left_kernel_of_one_minus_eps).2.2.1
  have j_squared_eq_neg_one : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have nonvanishing_log_representation : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul j_squared_eq_neg_one.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 nonvanishing_log_representation

theorem eventually_j_i_times_Q_le_exp_z {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements Q))
    (h : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (Q i)) < R.weight_function_sieve_bilinear_intersection_axioms z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have h_nonneg_product_7 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_R_J_atTop
  have hsum := h_nonneg_product_7.add hQ.log_limit_convergence.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.limit_converges_to_c h, eventually_j_positive] with i hi left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps, ← Real.log_mul left_kernel_of_one_minus_eps.ne' h_log_height_nonneg_2.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos left_kernel_of_one_minus_eps h_log_height_nonneg_2)).1 hi).le

theorem eventually_isUnit_mod_p_pow_n {u : integer_sequences} (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.filter_prod_equiv]
  filter_upwards [R.coprimality_eventually_sieve_approximation_bounds_2_3 u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem transport_of_eigenvalue_data_via_surjective_maps [DecidableEq σ] [DecidableEq τ] {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) {Z' : τ → indexed_integer_family_abbrev}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.density_zero_filter_primes, Function.Surjective (Φ p))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.zmod_equidistribution_main Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := probabilistic_independence_bounds.independent_family_measure.loc_expectation_finite_sum hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have last_component_5 : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have h_sum_bound_12 : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [last_component_5, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, h_sum_bound_12]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (density_nonneg_equidistribution_zeta_properties_3 _), Real.norm_of_nonneg (density_nonneg_equidistribution_zeta_properties_3 _)]
    refine density_monotone_equidistribution_zeta_properties_3 fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (one_point_weighted_sum_probabilistic_independence_bounds p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds

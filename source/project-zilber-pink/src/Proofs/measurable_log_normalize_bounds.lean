module

public import Proofs.dense_orbit_bracket_invariance

public import Proofs.scaled_log_quotient_measure

import Proofs.add_circle_log_map

import Proofs.homomorphism_equivalence

import Proofs.finset_sum_cone_lemmas

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (f_f_indep_zero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction (p_adic_measure_complement_zero flat_rep_sum_commutes add_circle_to_real_exp log_map_addcircle)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (e7_structure iterate_R_ge_two)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

open Set in
private theorem measurable_normalize_by_prime_power {p : ℕ} (c : ℝ) : Measurable (compose_power_map p c) := by
  unfold compose_power_map
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem floor_logb_bounds {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem normalize_maps_into_Ico {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : compose_power_map p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := floor_logb_bounds (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold compose_power_map
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem normalize_preserves_Ico {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    compose_power_map p c μ ∈ Ico 1 (p : ℝ) :=
  normalize_maps_into_Ico (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem independence_under_normalize {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ) {c : ℝ}
    (hc : 0 < c) : measurable_bdd_above_on_Ico p (γ ∘ compose_power_map p c) := by
  refine ⟨hγ.1.comp (measurable_normalize_by_prime_power c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, normalize_preserves_Ico hc hμ, rfl⟩



private theorem bilinear_sum_expansion {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : convex_hull_like_set K)
    (hu : ∀ i ∈ s, u i ∈ K) (boolean_component_weight : ∀ j ∈ t, v j ∈ K) :
    fin_sum_inclusion (span_of_finset_pairwise s u) (span_of_finset_pairwise t v) = ∑ i ∈ s, ∑ j ∈ t, fin_sum_inclusion (u i) (v j) := by
  rw [hK.pairing_finset_sum (hK.finsum_mem_cone hu) boolean_component_weight, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hermitian_trace_form_symmetric, hK.pairing_finset_sum (boolean_component_weight j hj) hu]
  exact Finset.sum_congr rfl fun i _ => hermitian_trace_form_symmetric _ _


open Set in
private theorem fiber_singleton_in_zmod {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem independent_family_from_injective_index {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (trace_JAJA p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : proper_analytic_action_data fun ω α => submodule_finite_support_basis p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => trace_JAJA p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [submodule_finite_support_basis]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => trace_JAJA p (n α)
  set T : (m : pair_index_type_entropy_decomposition_determinant) → Set (Fin (class_with_size_at_least_two.size m)) :=
    fun m => {i | ∀ α, trace_JAJA p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have h_set_eq_singleton : {ω : saturation_set | (fun α => submodule_finite_support_basis p (n α) ω) = c} = (S : Set pair_index_type_entropy_decomposition_determinant).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, submodule_finite_support_basis, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (class_with_size_at_least_two.size (trace_JAJA p (n α))))).toMeasure
      (T (trace_JAJA p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (trace_JAJA p (n α)) = {i : Fin (class_with_size_at_least_two.size (trace_JAJA p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : class_with_size_at_least_two.size (trace_JAJA p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := fiber_singleton_in_zmod hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => trace_JAJA p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [probability_x, h_set_eq_singleton, Measure.real, e7_structure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem single_equals {p : ℕ} (k : ℕ) :
    four_point_cayley_matrix p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = submodule_finite_support_basis p k := by
  funext ω
  simp [four_point_cayley_matrix]

open Set in
private theorem is_independent_probabilistic_independence_bounds {p : ℕ} [Fact p.Prime] (k : ℕ) :
    proper_analytic_action_data (submodule_finite_support_basis p k) := by
  rw [← single_equals]
  exact embedding_homomorphism_construction.nonzero_embedded_is_nonzero _ (by simp)

open Set in
private theorem independent_implies_equal_distribution {Γ : Type} [Fintype Γ] {Z Z' : saturation_set → Γ} (h : proper_analytic_action_data Z) (h' : proper_analytic_action_data Z') :
    vector_disagreement_negligible Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem log_normalize_formula {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (compose_power_map p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold compose_power_map
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem ae_mem_Ico_of_complement_null {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem isClosed_invariant_measure_set {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def translation_invariant_subgroup {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem dense_orbit_implies_volume {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (top_val_eq : ν univ = ENNReal.ofReal L) : ν = volume := by
  have cubic_diophantine_bound_for_helper_fn : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (translation_invariant_subgroup ν).zsmul_mem (show θ ∈ translation_invariant_subgroup ν from hν) n
    intro g
    have := (isClosed_invariant_measure_set ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨cubic_diophantine_bound_for_helper_fn⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, top_val_eq] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_log_map {p : ℕ} : Measurable (embedding_homomorphism_construction.log_map_addcircle p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_exp_map {p : ℕ} [Fact p.Prime] : Measurable (embedding_homomorphism_construction.add_circle_to_real_exp p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem log_maps_ico_to_ico {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem exp_log_inverse {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    embedding_homomorphism_construction.add_circle_to_real_exp p (embedding_homomorphism_construction.log_map_addcircle p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (log_maps_ico_to_ico hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem map_map_inverse_identity_probabilistic_independence_bounds {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (embedding_homomorphism_construction.log_map_addcircle p)).map (embedding_homomorphism_construction.add_circle_to_real_exp p) = m := by
  rw [Measure.map_map measurable_exp_map measurable_log_map]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((ae_mem_Ico_of_complement_null hm).mono fun μ hμ => exp_log_inverse hμ)

open Set in
private theorem log_map_additive {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    embedding_homomorphism_construction.log_map_addcircle p (compose_power_map p c μ) = embedding_homomorphism_construction.log_map_addcircle p c + embedding_homomorphism_construction.log_map_addcircle p μ := by
  show ((Real.log (compose_power_map p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [log_normalize_formula (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem log_map_of_haar_measure {p : ℕ} [Fact p.Prime] :
    (inverse_measure_on_Ico p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold inverse_measure_on_Ico
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_maps_ico_to_ico hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem log_map_pushforward_is_volume {p : ℕ} [Fact p.Prime] : (inverse_measure_on_Ico p).map (embedding_homomorphism_construction.log_map_addcircle p) = volume := by
  have h : embedding_homomorphism_construction.log_map_addcircle p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, log_map_of_haar_measure,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem dense_range_integer_multiples_sqrt2 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • embedding_homomorphism_construction.log_map_addcircle p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ring_equiv_mul_div_identity : 0 < Real.log p := Real.log_pos hp1
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have transition_matrix_existence : 0 < k := by
    by_contra transition_matrix_existence
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp transition_matrix_existence
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' ring_equiv_mul_div_identity.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using transition_matrix_existence.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem integral_invariance_under_sqrt2_shift {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ compose_power_map p √2) μ : ℝ) * (γ ∘ compose_power_map p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : embedding_homomorphism_construction.approximable_by_cones fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : embedding_homomorphism_construction.approximable_by_cones t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    embedding_homomorphism_construction.existence_of_homomorphisms_for_diophantine_data (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : measurable_bdd_above_on_Ico p (γ ∘ compose_power_map p √2) := independence_under_normalize hγ (by positivity)
  have h_special_eigenvector_3 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ compose_power_map p √2) (Finsupp.single l 1) =
      D.convolution_decomposition_under_partition (γ ∘ compose_power_map p √2) (submodule_finite_support_basis p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), single_equals]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finsupp_zmod_p p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have h_trace_zero := admissible_data_probabilistic_independence_bounds.f_f_indep_zero (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [h_special_eigenvector_3] at h_trace_zero
  obtain ⟨K, hK, hmem, -⟩ := dense_data_structure.flat D (E := fun l : Fin 2 => submodule_finite_support_basis p l)
    (independent_family_from_injective_index embedding_homomorphism_construction.injective_indexed_shift Fin.val_injective)
  have hsum : normed_smul_metric_space.fin_sum_inclusion (span_of_finset_pairwise Finset.univ fun l : Fin 2 => D.convolution_decomposition_under_partition (γ ∘ compose_power_map p √2) (submodule_finite_support_basis p l))
      (span_of_finset_pairwise Finset.univ fun l : Fin 2 => D.convolution_decomposition_under_partition (γ ∘ compose_power_map p √2) (submodule_finite_support_basis p l)) =
      2 * ∫ μ, ((γ ∘ compose_power_map p √2) μ : ℝ) * (γ ∘ compose_power_map p √2) μ ∂D.m := by
    rw [bilinear_sum_expansion hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h_trace_zero, normed_smul_metric_space.hermitian_trace_form_symmetric _ (D.convolution_decomposition_under_partition _ (submodule_finite_support_basis p 0)),
      dense_data_structure.invariant_2 D hγ' hγ' (is_independent_probabilistic_independence_bounds _)]
    ring
  have e := (finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, normed_smul_metric_space.bracket_group_invariant, dense_data_structure.invariant_2 D hγ hγ (is_independent_probabilistic_independence_bounds _)] at e
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [main_result_with_hypotheses_padic_matrix_lie_algebra, Nat.cast_ofNat] at e
  have pfaffian_as_determinant_of_submatrix : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, pfaffian_as_determinant_of_submatrix]
  ring

set_option linter.unusedSectionVars false in
theorem dense_data_structure.exists_homomorphism_with_evaluation_property (D : dense_data_structure W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → saturation_set → ZMod p} {E' : (Σ α, Fin (q α)) → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
    (h_k_exists_3 : proper_analytic_action_data fun ω a => E' a ω) : ∃ (M₀ : finite_strict_complete_distance.{0} (positive_valuation_set p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
      (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_on_Ico p γ} → M₀.F), step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x' ∧ ∀ α γ,
        finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x (α, γ)) = D.convolution_decomposition_under_partition γ.1 (E α) ∧ finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • span_of_finset_pairwise Finset.univ fun l => D.convolution_decomposition_under_partition (γ.1 ∘ compose_power_map p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := embedding_homomorphism_construction.injective_indexed_shift (p := p)
  obtain ⟨s, hs⟩ := embedding_homomorphism_construction.exists_embedding_with_property_scaled_gamma_and_measure_construction σ
  obtain ⟨t, ht⟩ := embedding_homomorphism_construction.exists_embedding_with_property_scaled_gamma_and_measure_construction ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := embedding_homomorphism_construction.existence_of_homomorphisms_for_diophantine_data hq hs ht D
  obtain ⟨g, hg⟩ := conj' (independent_family_from_injective_index hnm (embedding_homomorphism_construction.approximable_by_cones.implies_injective_at_zero hs)).1 hE.1
    (independent_implies_equal_distribution (independent_family_from_injective_index hnm (embedding_homomorphism_construction.approximable_by_cones.implies_injective_at_zero hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (independent_family_from_injective_index hnm (embedding_homomorphism_construction.approximable_by_cones.implies_injective_at_zero ht)).1 h_k_exists_3.1
    (independent_implies_equal_distribution (independent_family_from_injective_index hnm (embedding_homomorphism_construction.approximable_by_cones.implies_injective_at_zero ht)) h_k_exists_3)
  have fiberwise_indep : ∀ α, E α = loc_action g (submodule_finite_support_basis p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have h_reindexed_eq_2 : ∀ a, E' a = loc_action g' (submodule_finite_support_basis p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.log_bound_invariant g Unit _).trans (hφ S),
    fun S => (W.log_bound_invariant g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (is_independent_probabilistic_independence_bounds _), fiberwise_indep]
  · change g' • finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, W.action_commutes_with_smul]
    congr 1
    refine (embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [h_reindexed_eq_2]
    exact D.eqv _ (independence_under_normalize γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (is_independent_probabilistic_independence_bounds _)

open Set in
theorem unique_invariant_measure_is_canonical (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (compose_power_map p √2) = m) : m = inverse_measure_on_Ico p := by
  have hinv : (m.map (embedding_homomorphism_construction.log_map_addcircle p)).map (embedding_homomorphism_construction.log_map_addcircle p √2 + ·) =
      m.map (embedding_homomorphism_construction.log_map_addcircle p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_log_map]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurable_log_map (measurable_normalize_by_prime_power _)]
    refine Measure.map_congr ((ae_mem_Ico_of_complement_null h0).mono fun μ hμ => ?_)
    exact (log_map_additive (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have h_coeff_eq_15 : m.map (embedding_homomorphism_construction.log_map_addcircle p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_log_map MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := dense_orbit_implies_volume (dense_range_integer_multiples_sqrt2 hp) _ hinv h_coeff_eq_15
  calc m = (m.map (embedding_homomorphism_construction.log_map_addcircle p)).map (embedding_homomorphism_construction.add_circle_to_real_exp p) := (map_map_inverse_identity_probabilistic_independence_bounds h0).symm
    _ = ((inverse_measure_on_Ico p).map (embedding_homomorphism_construction.log_map_addcircle p)).map (embedding_homomorphism_construction.add_circle_to_real_exp p) := by
      rw [hvol, log_map_pushforward_is_volume]
    _ = inverse_measure_on_Ico p := map_map_inverse_identity_probabilistic_independence_bounds embedding_homomorphism_construction.p_adic_measure_complement_zero

open Set in
theorem dense_data_structure.dense_system_measure_is_canonical (D : dense_data_structure W) (hp : 3 ≤ p) : D.m = inverse_measure_on_Ico p := by
  obtain ⟨hfin, hsupp, top_val_eq⟩ := dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D
  refine unique_invariant_measure_is_canonical hp D.m hsupp top_val_eq ?_
  have h_rotation_invariant := measurable_normalize_by_prime_power (p := p) √2
  ext A hA
  have hγ : measurable_bdd_above_on_Ico p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_invariance_under_sqrt2_shift D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ compose_power_map p √2 = (compose_power_map p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : compose_power_map p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (h_rotation_invariant hA)] at key
  rw [Measure.map_apply h_rotation_invariant hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

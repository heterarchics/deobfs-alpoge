import Mathlib
import Proofs.lattice_basis_lift

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

def structure_morphism (U : Set X) (Φ : X → V) : Set X := {x | x ∈ U ∧ Injective (fderiv ℝ Φ x)}
def n_fibering_set (U : Set X) (Φ : X → V) (N : ℕ) : Set V := {y | ∃ Z : Finset X, N ≤ Z.card ∧ ∀ x ∈ Z, x ∈ structure_morphism U Φ ∧ Φ x = y}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] {U : Set X} {Φ : X → V} {N : ℕ}

theorem injective_linear_equiv_bijective (hd : finrank ℝ X = finrank ℝ V) {L : X →L[ℝ] V} (h : Injective L) : Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).1 h⟩

theorem immersion_set_is_measurable (hd : finrank ℝ X = finrank ℝ V) (hU : IsOpen U) (h : ContDiffOn ℝ 1 Φ U) : local_diffeomorphism (structure_morphism U Φ) Φ :=
  ⟨(h.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU ContinuousLinearMap.isOpen_injective,
    h.mono fun _ h => h.1, fun _ h => injective_linear_equiv_bijective hd h.2⟩

theorem n_fibering_set_is_open (hd : finrank ℝ X = finrank ℝ V) (hU : IsOpen U) (h : ContDiffOn ℝ 1 Φ U) : IsOpen (n_fibering_set U Φ N) := by
  classical
  refine isOpen_iff_mem_nhds.2 fun y ⟨Z, hN, one_point_weighted_sum_probabilistic_independence_bounds⟩ => ?_
  obtain ⟨ε, hε, hs⟩ := (lattice_basis_property_lift_frame_transfer X V _ Φ (immersion_set_is_measurable hd hU h)).2.2 Z Z.finite_toSet.isCompact fun x hx => (one_point_weighted_sum_probabilistic_independence_bounds x hx).1
  choose! s s1 s2 cancellation_mod_three using hs
  have c : ∀ x ∈ Z, Tendsto (s x) (𝓝 y) (𝓝 x) := fun x hx => by
    have := (s1 x hx).continuousAt (Metric.ball_mem_nhds _ hε)
    rwa [ContinuousAt, s2 x hx, (one_point_weighted_sum_probabilistic_independence_bounds x hx).2] at this
  have e : ∀ᶠ v in 𝓝 y, ∀ x ∈ Z, ∀ x' ∈ Z, x ≠ x' → s x v ≠ s x' v :=
    (Z.eventually_all).2 fun x hx => (Z.eventually_all).2 fun x' hx' => eventually_imp_distrib_left.2 fun n =>
      ((c x hx).prodMk_nhds (c x' hx')).eventually (isClosed_diagonal.isOpen_compl.mem_nhds n)
  filter_upwards [e, Metric.ball_mem_nhds y hε] with v h1 h2
  refine ⟨Z.image (s · v), hN.trans (Finset.card_image_of_injOn fun x hx x' hx' u =>
    by_contra fun n => h1 x hx x' hx' n u).ge, fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact cancellation_mod_three x hx v ((one_point_weighted_sum_probabilistic_independence_bounds x hx).2.symm ▸ h2)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
theorem fibering_set_monotone_under_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃L[ℝ] X) :
    n_fibering_set U Φ N ⊆ n_fibering_set (e ⁻¹' U) (Φ ∘ e) N := fun y ⟨Z, hN, one_point_weighted_sum_probabilistic_independence_bounds⟩ =>
  ⟨Z.map e.symm.toEquiv.toEmbedding, hN.trans (Finset.card_map _).ge, fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [show e.symm.toEquiv.toEmbedding (e w) = w from e.symm_apply_apply w]
    refine ⟨⟨(one_point_weighted_sum_probabilistic_independence_bounds _ hx).1.1, ?_⟩, (one_point_weighted_sum_probabilistic_independence_bounds _ hx).2⟩
    rw [e.comp_right_fderiv]
    exact (one_point_weighted_sum_probabilistic_independence_bounds _ hx).1.2.comp e.injective⟩
end

variable {κ : Type} [Fintype κ] {U : Set (κ → ℝ)} {Φ : (κ → ℝ) → κ → ℝ}

theorem change_of_variables_partition (hU : IsOpen U) (h : ContDiffOn ℝ 1 Φ U) : ∃ S : ℕ → Set (κ → ℝ), Pairwise (Disjoint on S) ∧
    ⋃ i, S i = structure_morphism U Φ ∧ (∀ i, InjOn Φ (S i)) ∧ ∀ T ⊆ U, MeasurableSet T →
      ∫⁻ x in T, ENNReal.ofReal |(fderiv ℝ Φ x).det| = ∫⁻ y, ∑' i, (Φ '' (T ∩ S i)).indicator 1 y := by
  have hL := immersion_set_is_measurable rfl hU h
  have loc : ∀ x : Option (structure_morphism U Φ), ∃ O, IsOpen O ∧ O ⊆ structure_morphism U Φ ∧ InjOn Φ O ∧ ∀ z, x = some z → z.1 ∈ O := by
    rintro (_ | ⟨x, hx⟩)
    · exact ⟨∅, isOpen_empty, empty_subset _, injOn_empty _, by simp⟩
    have d : HasStrictFDerivAt Φ ((LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap
        (hL.2.2 x hx)).toContinuousLinearEquiv : (κ → ℝ) →L[ℝ] κ → ℝ) x :=
      (h.contDiffAt (hU.mem_nhds hx.1)).hasStrictFDerivAt one_ne_zero
    obtain ⟨O, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := mem_nhds_iff.1 (d.eventually_left_inverse.and (hL.1.mem_nhds hx))
    exact ⟨O, one_le_two_pow_nat, fun z hz => (one_le_I_one hz).2, fun z hz z' hz' e => by rw [← (one_le_I_one hz).1, e, (one_le_I_one hz').1],
      fun z e => Option.some.inj e ▸ positive_definite_preserved_by⟩
  choose O one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le using loc
  obtain ⟨k, hk⟩ : ∃ k : ℕ → Option (structure_morphism U Φ), ⋃ i, O (k i) = ⋃ x, O x := by
    obtain ⟨T, t1, t2⟩ := TopologicalSpace.isOpen_iUnion_countable O one_le_I_one
    obtain ⟨k, hk⟩ := (t1.insert none).exists_eq_range (insert_nonempty _ _)
    refine ⟨k, (iUnion_subset fun i => subset_iUnion O (k i)).antisymm (t2 ▸ iUnion₂_subset fun x hx => ?_)⟩
    obtain ⟨i, rfl⟩ := hk.subset (mem_insert_of_mem _ hx)
    exact subset_iUnion (fun i => O (k i)) i
  have u : ⋃ i, disjointed (fun i => O (k i)) i = structure_morphism U Φ := by
    rw [iUnion_disjointed, hk]
    exact (iUnion_subset one_le_two_pow_nat).antisymm fun x hx => mem_iUnion.2 ⟨some ⟨x, hx⟩, k_times_Co_le _ _ rfl⟩
  have m := MeasurableSet.disjointed fun i => (one_le_I_one (k i)).measurableSet
  have j := fun i => (positive_definite_preserved_by (k i)).mono (disjointed_subset (fun i => O (k i)) i)
  have p := disjoint_disjointed fun i => O (k i)
  generalize disjointed (fun i => O (k i)) = S at u m j p
  refine ⟨S, p, u, j, fun T hT image_in_domain => ?_⟩
  have d : ∀ i, ∀ x ∈ T ∩ S i, HasFDerivWithinAt Φ (fderiv ℝ Φ x) (T ∩ S i) x := fun i x hx =>
    ((h.differentiableOn one_ne_zero).hasFDerivAt (hU.mem_nhds (hT hx.1))).hasFDerivWithinAt
  have inverse_right_mul_eq_one := fun i => measurable_image_of_fderivWithin (image_in_domain.inter (m i)) (d i) ((j i).mono inter_subset_right)
  rw [lintegral_tsum fun i => (measurable_one.indicator (inverse_right_mul_eq_one i)).aemeasurable,
    ← lintegral_inter_add_diff _ T hL.1.measurableSet, setLIntegral_eq_zero (image_in_domain.diff hL.1.measurableSet) (fun x hx => ?_),
    add_zero, ← u, inter_iUnion, lintegral_iUnion (fun i => image_in_domain.inter (m i))
      (p.mono fun i i' n => n.mono inter_subset_right inter_subset_right)]
  · exact tsum_congr fun i => by
      rw [lintegral_indicator_one (inverse_right_mul_eq_one i), lintegral_abs_det_fderiv_eq_addHaar_image _ (image_in_domain.inter (m i)) (d i)
        ((j i).mono inter_subset_right)]
  · have : (fderiv ℝ Φ x).det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun e =>
      hx.2 ⟨hT hx.1, LinearMap.ker_eq_bot.1 e⟩
    simp [this]

theorem fibering_lower_bound_integral (hU : IsOpen U) (h : ContDiffOn ℝ 1 Φ U) {N : ℕ} {A : Set (κ → ℝ)} (A_j_le_F : MeasurableSet A)
    (image_in_domain : MeasurableSet (U ∩ Φ ⁻¹' A)) (hA : A ⊆ n_fibering_set U Φ N) :
    N * volume A ≤ ∫⁻ x in U ∩ Φ ⁻¹' A, ENNReal.ofReal |(fderiv ℝ Φ x).det| := by
  obtain ⟨S, -, u, j, e⟩ := change_of_variables_partition hU h
  rw [e _ inter_subset_left image_in_domain, ← lintegral_indicator_const A_j_le_F]
  refine lintegral_mono fun y => indicator_apply_le' (fun hy => ?_) fun _ => zero_le
  obtain ⟨Z, hN, one_point_weighted_sum_probabilistic_independence_bounds⟩ := hA hy
  choose! i hi using fun x hx => mem_iUnion.1 (u.ge (one_point_weighted_sum_probabilistic_independence_bounds x hx).1)
  refine le_trans ?_ (ENNReal.sum_le_tsum (Z.image i))
  rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, nsmul_one, Finset.card_image_of_injOn]
  · exact_mod_cast hN
  · exact fun x hx x' hx' e => j _ (hi x hx) (e ▸ hi x' hx') ((one_point_weighted_sum_probabilistic_independence_bounds x hx).2.trans (one_point_weighted_sum_probabilistic_independence_bounds x' hx').2.symm)
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    exact indicator_of_mem (show y ∈ Φ '' (U ∩ Φ ⁻¹' A ∩ S (i x)) from
      ⟨x, ⟨⟨(one_point_weighted_sum_probabilistic_independence_bounds x hx).1.1, show Φ x ∈ A from (one_point_weighted_sum_probabilistic_independence_bounds x hx).2.symm ▸ hy⟩, hi x hx⟩, (one_point_weighted_sum_probabilistic_independence_bounds x hx).2⟩) _

theorem fibering_upper_bound_integral (hU : IsOpen U) (h : ContDiffOn ℝ 1 Φ U) {b : ℕ} {A T : Set (κ → ℝ)} (A_j_le_F : MeasurableSet A)
    (image_in_domain : MeasurableSet T) (hT : T ⊆ U) (hA : MapsTo Φ T A) (hb : ∀ y N, y ∈ n_fibering_set U Φ N → N ≤ b) :
    ∫⁻ x in T, ENNReal.ofReal |(fderiv ℝ Φ x).det| ≤ b * volume A := by
  classical
  obtain ⟨S, p, u, -, e⟩ := change_of_variables_partition hU h
  rw [e _ hT image_in_domain, ← lintegral_indicator_const A_j_le_F]
  refine lintegral_mono fun y => ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
  choose! x x1 c0_prime_bound using fun i (hi : i ∈ s.filter fun i => y ∈ Φ '' (T ∩ S i)) => (Finset.mem_filter.1 hi).2
  split_ifs with hy
  · refine Nat.cast_le.2 (hb y _ ⟨Finset.image x _, (Finset.card_image_of_injOn fun i hi i' hi' e => by_contra fun n =>
      disjoint_left.1 (p n) (x1 i hi).2 (by rw [show x i = x i' from e]; exact (x1 i' hi').2)).ge, fun z hz => ?_⟩)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨u.le (mem_iUnion.2 ⟨i, (x1 i hi).2⟩), c0_prime_bound i hi⟩
  · rw [Finset.eq_empty_of_forall_notMem fun i hi => hy (c0_prime_bound i hi ▸ hA (x1 i hi).1)]
    simp

theorem matrix_determinant_bound_by_dominance [DecidableEq κ] {ι : Type} [Nonempty ι] (M : κ → κ → ℝ) (w : ι → κ → ℝ) {c : ℝ} (hc : 0 ≤ c) (T : Finset κ)
    (h : ∀ a ∈ T, ∀ t, ∃ l, |M a ⬝ᵥ t| ≤ c * |w l ⬝ᵥ t|) :
    ∃ j : κ → ι, |(Matrix.of M).det| ≤ c ^ T.card * |(Matrix.of (T.piecewise (w ∘ j) M)).det| := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary ι, by simp⟩
  | insert a T ha ih =>
    obtain ⟨j, hj⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨t, ht⟩ : ∃ t, ∀ v, (Matrix.of (update (T.piecewise (w ∘ j) M) a v)).det = v ⬝ᵥ t :=
      ⟨_, fun v => (Matrix.cramer_transpose_apply (Matrix.of (T.piecewise (w ∘ j) M)) v a).symm.trans
        (((LinearMap.proj a).comp (Matrix.of (T.piecewise (w ∘ j) M)).transpose.cramer).pi_apply_eq_sum_univ v)⟩
    obtain ⟨l, hl⟩ := h a (Finset.mem_insert_self a T) t
    rw [← ht, ← ht, ← T.piecewise_eq_of_notMem (w ∘ j) M ha, update_eq_self] at hl
    refine ⟨update j a l, hj.trans ?_⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc, Finset.piecewise_insert, comp_apply, update_self,
      T.piecewise_congr (f := w ∘ update j a l) (f' := w ∘ j) (g' := M) (fun i hi => congrArg w (update_of_ne (by rintro rfl; exact ha hi) _ _))
        fun _ _ => rfl]
    exact mul_le_mul_of_nonneg_left hl (pow_nonneg hc _)

end approximation_growth_bounds.smooth_fiber_analysis

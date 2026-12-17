module

public import Proofs.rational_kernel_approximation
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open Finset

namespace sl2z_matrix_congruence

theorem rational_linear_dependence_approx {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (c₀ : V) (c : ℕ → V) {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∀ f : Module.Dual ℚ V, HasSum (fun i => w i * (f (c i) : ℝ)) (-(f c₀ : ℝ)))
    (m₁ : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ m₀ ≥ m₁, k ∣ m₀ + 1 ∧ ∃ w' : ℕ → ℚ,
      (∀ i ≤ m₀, 9999 / 10000 * w i ≤ w' i ∧ (w' i : ℝ) ≤ 10001 / 10000 * w i) ∧
      c₀ + ∑ i ∈ range (m₀ + 1), w' i • c i = 0 := by
  classical
  set S : ℕ →o Submodule ℚ V := ⟨fun m => Submodule.span ℚ (c '' Set.Iic m),
    fun a b hab => Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hab))⟩
  obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance S
  have hcM : ∀ i, c i ∈ Submodule.span ℚ (c '' Set.Iic M) := by
    intro i
    have h1 : c i ∈ S (max i M) := Submodule.subset_span ⟨i, Set.mem_Iic.mpr (le_max_left _ _), rfl⟩
    rwa [← hM (max i M) (le_max_right _ _)] at h1
  have h_c0_in_span : c₀ ∈ Submodule.span ℚ (c '' Set.Iic M) := by
    by_contra hx
    obtain ⟨f, hf, is_unit_preserved_under_ring_map⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, f (c i) = 0 := fun i => by
      have h1 : f (c i) ∈ (Submodule.span ℚ (c '' Set.Iic M)).map f :=
        Submodule.mem_map_of_mem (hcM i)
      rwa [is_unit_preserved_under_ring_map, Submodule.mem_bot] at h1
    have h := hsum f
    simp only [house_zero_eq_zero_house_function_and_theta_polynomials, Rat.cast_zero, mul_zero] at h
    have h2 := h.unique hasSum_zero
    exact hf (by exact_mod_cast neg_eq_zero.mp h2)
  set b := Module.finBasis ℚ V
  set n := Module.finrank ℚ V
  let e : V →ₗ[ℚ] (Fin n → ℝ) :=
    (LinearMap.compLeft (Algebra.linearMap ℚ ℝ) (Fin n)).comp b.equivFun.toLinearMap
  have he : ∀ x k, e x k = (b.repr x k : ℝ) := fun x k => rfl
  let A : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Fintype.linearCombination ℝ (fun j : Fin (M + 1) => e (c j))
  have hrange : ∀ x ∈ Submodule.span ℚ (c '' Set.Iic M), e x ∈ LinearMap.range A := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      refine ⟨Pi.single ⟨i, Nat.lt_succ_of_le hi⟩ 1, ?_⟩
      simp [A, Fintype.linearCombination_apply_single]
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul q y _ hy =>
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ q hy
  set T : ℕ → Fin n → ℝ := fun m => -e c₀ - ∑ i ∈ range (m + 1), w i • e (c i) with ht_def
  have hT : ∀ m, T m ∈ LinearMap.range A := fun m =>
    sub_mem (neg_mem (hrange _ h_c0_in_span))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (hrange _ (hcM i)))
  have h_tendsto_zero : Filter.Tendsto T Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro k
    have h := ((hsum (b.coord k)).tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := -(b.repr c₀ k : ℝ))).sub h
    have h3 : (fun m => T m k) = (fun m => -(b.repr c₀ k : ℝ) -
        ∑ i ∈ range (m + 1), w i * (b.coord k (c i) : ℝ)) := by
      funext m
      simp [ht_def, he, Finset.sum_apply]
    rw [h3]
    simpa using h2
  obtain ⟨R, hR⟩ :=
    A.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict A)
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend R
  have h_aeval_eq_6 : ∀ x ∈ LinearMap.range A, A (Q x) = x := by
    intro x hx
    have h1 : Q x = R ⟨x, hx⟩ := by rw [← hQ]; rfl
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hR ⟨x, hx⟩)
    simpa [h1] using h2
  have hs : Filter.Tendsto (fun m => Q (T m)) Filter.atTop (nhds 0) := by
    have h := (Q.continuous_of_finiteDimensional.tendsto 0).comp h_tendsto_zero
    rw [map_zero] at h
    exact h
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in Filter.atTop, max m₁ M ≤ m ∧ ∀ j : Fin (M + 1), |Q (T m) j| ≤ w j / 40000 := by
    refine (Filter.eventually_ge_atTop _).and (Filter.eventually_all.mpr fun j => ?_)
    have hj := ((continuous_apply j).tendsto _).comp hs
    have w_nonzero : 0 < w j / 40000 := by have := hw j; positivity
    filter_upwards [Metric.tendsto_nhds.mp hj _ w_nonzero] with m hm
    simp only [Function.comp_apply, Pi.zero_apply, Real.dist_eq, sub_zero] at hm
    exact hm.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨m, hmN, final_assembly_result⟩ : ∃ m, N ≤ m ∧ k ∣ m + 1 := by
    have hle := Nat.le_mul_of_pos_left (N + 1) hk
    refine ⟨k * (N + 1) - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact Dvd.intro _ rfl
  obtain ⟨hmM, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hN m hmN
  set s : ℕ → ℝ := fun i => if h : i < M + 1 then Q (T m) ⟨i, h⟩ else 0 with h_sigma_over_sqrt_m
  have quadratic_form_bound_by_rank : ∀ i, |s i| ≤ w i / 40000 := by
    intro i
    by_cases h : i < M + 1
    · simp only [h_sigma_over_sqrt_m, h, ↓reduceDIte]
      exact aeval_homogeneous_scaling_span_integrality_transcendence ⟨i, h⟩
    · have := hw i
      simp only [h_sigma_over_sqrt_m, h, ↓reduceDIte, abs_zero]
      positivity
  have hsA : ∑ i ∈ range (m + 1), s i • e (c i) = T m := by
    have h1 : ∑ i ∈ range (m + 1), s i • e (c i) = ∑ i ∈ range (M + 1), s i • e (c i) := by
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_).symm
      have : ¬ i < M + 1 := fun h => hi (Finset.mem_range.mpr h)
      simp only [h_sigma_over_sqrt_m, this, ↓reduceDIte, zero_smul]
    rw [h1, ← h_aeval_eq_6 _ (hT m), ← Fin.sum_univ_eq_sum_range (fun i => s i • e (c i))]
    simp only [A, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_sigma_over_sqrt_m, j.isLt, ↓reduceDIte, Fin.eta]
  set u : ℕ → ℝ := fun i => w i + s i with hu_def
  have select_local_pick_structure : ∀ i, 39999 / 40000 * w i ≤ u i ∧ u i ≤ 40001 / 40000 * w i := by
    intro i
    obtain ⟨h1, h2⟩ := abs_le.mp (quadratic_form_bound_by_rank i)
    exact ⟨by simp only [hu_def]; linarith, by simp only [hu_def]; linarith⟩
  have hrel : e c₀ + ∑ i ∈ range (m + 1), u i • e (c i) = 0 := by
    simp only [hu_def, add_smul, Finset.sum_add_distrib, hsA, ht_def]
    abel
  let C : Matrix (Fin n) (Option (Fin (m + 1))) ℚ :=
    fun k j => Option.elim j (b.repr c₀ k) (fun i => b.repr (c i) k)
  let v : Option (Fin (m + 1)) → ℝ := fun j => Option.elim j 1 (fun i => u i)
  have boolean_component_weight : Matrix.mulVec (C.map ((↑) : ℚ → ℝ)) v = 0 := by
    funext k
    have h := congrFun hrel k
    rw [← Fin.sum_univ_eq_sum_range (fun i => u i • e (c i))] at h
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he,
      Pi.zero_apply] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, C, v,
      Option.elim, mul_one, Pi.zero_apply]
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have cons_le_sum_pairs : 0 ≤ v := by
    intro j
    cases j with
    | none => simp [v]
    | some i =>
      have := (select_local_pick_structure i).1
      have := hw i
      simp only [v, Option.elim, Pi.zero_apply]
      linarith
  obtain ⟨N, a, hN, degree_upper_bound, ha⟩ :=
    Matrix.rational_approximation_of_kernel_vector C boolean_component_weight cons_le_sum_pairs (η := 1 / 40000) (by norm_num)
  have term_ixquge : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h_abs_le, eventually_in_filter⟩ := abs_le.mp (ha none)
  simp only [v, Option.elim, mul_one] at h_abs_le eventually_in_filter
  have h_a_pos : (0 : ℝ) < a none := by
    have h1 : (0 : ℝ) < (a none : ℝ) / N := by linarith
    exact (div_pos_iff_of_pos_right term_ixquge).mp h1
  have h_pos_8 : (0 : ℚ) < a none := by exact_mod_cast h_a_pos
  refine ⟨m, le_of_max_le_left hmM, final_assembly_result,
    fun i => if h : i < m + 1 then (a (some ⟨i, h⟩) : ℚ) / a none else 0, ?_, ?_⟩
  · intro i hi
    have h : i < m + 1 := Nat.lt_succ_of_le hi
    simp only [h, ↓reduceDIte]
    push_cast
    obtain ⟨h1l, h_first_component_7⟩ := abs_le.mp (ha (some ⟨i, h⟩))
    simp only [v, Option.elim] at h1l h_first_component_7
    obtain ⟨hul, h_u_le_pow13⟩ := select_local_pick_structure i
    have hwi := hw i
    have hxy : (a (some ⟨i, h⟩) : ℝ) / (a none) =
        ((a (some ⟨i, h⟩) : ℝ) / N) / ((a none : ℝ) / N) := by
      field_simp
    rw [hxy]
    have hy : 0 < (a none : ℝ) / N := div_pos h_a_pos term_ixquge
    constructor
    · rw [le_div_iff₀ hy]
      nlinarith
    · rw [div_le_iff₀ hy]
      nlinarith
  · have hy : (a none : ℚ) • c₀ + ∑ i : Fin (m + 1), (a (some i) : ℚ) • c i = 0 := by
      apply b.repr.injective
      ext k
      have h := congrFun degree_upper_bound k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, C, Option.elim,
        Pi.zero_apply] at h
      simp only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      rw [← h, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < m + 1 then
      (a (some ⟨i, h⟩) : ℚ) / a none else 0) • c i)]
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    calc c₀ + ∑ i : Fin (m + 1), ((a (some i) : ℚ) / a none) • c i
        = (a none : ℚ)⁻¹ • ((a none : ℚ) • c₀ + ∑ i : Fin (m + 1), (a (some i) : ℚ) • c i) := by
          rw [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ h_pos_8.ne', one_smul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
      _ = 0 := by rw [hy, smul_zero]

end sl2z_matrix_congruence

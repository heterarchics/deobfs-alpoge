module
public import Proofs.crt_gauss_sum_decompose
public import Proofs.sieve_weighted_measure
public import Proofs.cone_decomposition_validity
public import Proofs.add_circle_log_map
public import Proofs.basis_reindex_scaling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

theorem prime_weight_structure.weighted_bound_scaling (ω : prime_weight_structure) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.weight_exception_sum_bound (B / K) fun P => f P ≤ K := by
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem independent_projection_additive_combinatorics_sieve {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → product_finite_type → ZMod (q α)}
    (hX : uniform_random_variable fun o α => X α o) (α : σ) : uniform_random_variable (X α) := by
  exact (indep_pi_iff.mp hX).1 α

theorem independent_mod_reduction {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → product_finite_type → ZMod (q α)}
    (hX : uniform_random_variable fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → product_finite_type → ZMod m, uniform_random_variable (fun o α => E α o) ∧
      ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q m (lift_vec_to_O (X α)) o) ≤ (m : ℝ) / q α := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (fun _ : product_finite_type => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : product_finite_type => ()) := by
    refine ⟨hX.1, one_point_weighted_sum_probabilistic_independence_bounds, fun c z => ?_⟩
    cases z
    simp [probability_x]
  obtain ⟨E, Q, h_adjoin_le_q, -, hpr⟩ := field_ext_pigeonhole_decoding hX one_point_weighted_sum_probabilistic_independence_bounds hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_u_exists_4 : uniform_fiber_cardinality (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_adjoin_le_q.comp h_u_exists_4
  · refine le_trans ?_ (hpr α)
    unfold probability_x
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [slice_by_fixed_q, lift_vec_to_O] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.cone_divergence_bound (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.defect_log p n A B ≤ n * Real.log p := by
  unfold Cone.defect_log
  have nonvanishing_log_representation : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
    have h := entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.log_pushforward_of_Ico (p := p)
    have h1 : (inverse_measure_on_Ico p) Set.univ = ((inverse_measure_on_Ico p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have ring_equiv_mul_div_identity : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [ring_equiv_mul_div_identity]
  have hfin : IsFiniteMeasure (inverse_measure_on_Ico p) := by
    constructor
    have h := entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.log_pushforward_of_Ico (p := p)
    have h1 : (inverse_measure_on_Ico p) Set.univ = ((inverse_measure_on_Ico p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have log_height_bound : ∀ i, l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i)) ≤ Real.log p := fun i => by
    unfold l2_distance_squared
    have hle : ∀ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i) μ : ℝ) ≤ 1 := by
        unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps; by_cases hm : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i) μ : ℝ) ≤ 1 := by
        unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps; by_cases hm : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i) μ := NNReal.coe_nonneg _
      have corollary_Q : (0 : ℝ) ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i) μ) ^ 2) (inverse_measure_on_Ico p)
    · calc ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i) μ) ^ 2 ∂inverse_measure_on_Ico p ≤ ∫ _μ, (1 : ℝ) ∂inverse_measure_on_Ico p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, nonvanishing_log_representation]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => log_height_bound i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem main_construction_data_additive_combinatorics_sieve.dist_squared_cone_sum (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α))
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) :
    dist (w.cone_module_from_family P n A E) (w.cone_module_from_family P n B E) ^ 2 = ∑ α, Cone.defect_log (P : ℕ) n (A α) (B α) := by
  have g_lt_encard : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.cone_module_from_family P n C E =
      (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos hP]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).symm
  rw [g_lt_encard A, g_lt_encard B, (w.core P).core_map_is_isometry.dist_eq]
  exact Cone.transform_distance_formula_cone_evaluation_decomposition (w.sys P hP) hA hB hE

end additive_combinatorics_sieve

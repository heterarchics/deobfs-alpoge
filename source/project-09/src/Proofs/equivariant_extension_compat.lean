module

public import Proofs.valuation_bound_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open full_equivalence_data

theorem equiv_morphism_extensionality {G : Type} [Group G] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid G M} {b : group_action_on_matroid G N} {i j : group_compatible_matroid_morphism a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := matroid_structure_entropy_decomposition_determinant_2.Hom.ext h
  rfl

theorem dense_range_for_finite_measure (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, nonneg_measure_condition p m (l n) := by
  have dense : Dense {l : ℝ≥0 | nonneg_measure_condition p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((countable_bad_exponents (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem coprime_transfer_via_extension {σ : full_setup_structure K p} {Y P γ δ} (hY : σ.compatibility_condition_extension_data_boundedness Y γ) (hP : σ.compatibility_condition_extension_data_boundedness P δ) (hc : all_four_evals_vanish Y P) (hu : P.is_extremal_condition)
    (h : good_pair_structure_bounded_linear_combination_extremality (σ.B.invariant_extends_to_all_levels γ) (σ.B.invariant_extends_to_all_levels δ)) : good_pair_structure_bounded_linear_combination_extremality Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = distance_p1X_2L Y P ^ 2
  rw [σ.square_relation_from_sigma hY, ← σ.B.S_squared_eq_gamma σ.S.tgt.one, h.eq, distance_squared_formula_bounded_linear_combination_extremality_2 h.compat, distance_squared_formula_bounded_linear_combination_extremality_2 hc, (hY.eval_shift_hom.Le_implies_mem hP.eval_shift_hom hc).2,
    hY.eval_shift_hom.1, hP.eval_shift_hom.1, equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3]

structure Over (σ τ : full_setup_structure K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.le_map_bounded_linear_combination_extremality_3 E.i
  invariant_extends_to_all_levels : ∀ γ, τ.B.invariant_extends_to_all_levels γ = (σ.B.invariant_extends_to_all_levels γ).le_map_bounded_linear_combination_extremality_3 E.i'
theorem push_is_over (σ : full_setup_structure K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_fiber_eq σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.map_4 {σ τ : full_setup_structure K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.compatibility_condition_extension_data_boundedness Y γ) :
    τ.compatibility_condition_extension_data_boundedness (Y.le_map_bounded_linear_combination_extremality_3 E.i) γ :=
  ⟨h.X ▸ (equiv_iff_alt E.i).2 hY.compat, h.invariant_extends_to_all_levels γ ▸ E.distance_map_preserves hY.eval_shift_hom⟩

theorem direct_limit_of_over_sequence (s : ℕ → full_setup_structure K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : full_setup_structure K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : full_equivalence_data (s n).S.src.a), (Y.le_map_bounded_linear_combination_extremality_3 (E n).i).le_map_bounded_linear_combination_extremality_3 (L (n + 1)).i = Y.le_map_bounded_linear_combination_extremality_3 (L n).i := by
  obtain ⟨T, L, hL⟩ := ext_sequence_limit_exists (fun n => (s n).S) E
  have src : ∀ n (Y : full_equivalence_data (s n).S.src.a), (Y.le_map_bounded_linear_combination_extremality_3 (E n).i).le_map_bounded_linear_combination_extremality_3 (L (n + 1)).i = Y.le_map_bounded_linear_combination_extremality_3 (L n).i := fun n Y =>
    congrArg Y.le_map_bounded_linear_combination_extremality_3 (equiv_morphism_extensionality (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : full_equivalence_data (s n).S.tgt.a), (Y.le_map_bounded_linear_combination_extremality_3 (E n).i').le_map_bounded_linear_combination_extremality_3 (L (n + 1)).i' = Y.le_map_bounded_linear_combination_extremality_3 (L n).i' := fun n Y =>
    congrArg Y.le_map_bounded_linear_combination_extremality_3 (equiv_morphism_extensionality (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact push_is_over _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.invariant_extends_to_all_levels, (h n).invariant_extends_to_all_levels, tgt]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility

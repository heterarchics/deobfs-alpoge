module

public import Proofs.valuation_section_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open full_equivalence_data
theorem morphism_extensionality {G : Type} [Group G] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid G M} {b : group_action_on_matroid G N}
    {i j : equivariant_morphism_structure a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem exists_dense_range_finite_measure (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, nonneg_measure_condition p m (l n) := by
  obtain ⟨t, height_one_spectrum_of_maximal, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (non_level_set_countable (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (height_one_spectrum_of_maximal ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem relation_transfer_via_pushforward {σ : extension_data_probabilistic_independence_bounds_3 K p} {Y P γ δ} (hY : σ.compatibility_condition_extension_data_boundedness Y γ) (hP : σ.compatibility_condition_extension_data_boundedness P δ) (hc : all_four_evals_vanish Y P)
    (hu : P.is_extremal_condition) (h : good_pair_structure_bounded_linear_combination_extremality (σ.B.weighted_step_function γ) (σ.B.weighted_step_function δ)) : good_pair_structure_bounded_linear_combination_extremality Y P := by
  have e := hY.eval_shift_hom.sub_right_in hP.eval_shift_hom hc
  have n : ∀ {Z γ}, σ.compatibility_condition_extension_data_boundedness Z γ → norm_from_origin ((σ.B.weighted_step_function γ).f 0) ^ 2 = norm_from_origin (Z.f 0) ^ 2 := fun h =>
    (norm_sq_eq_sq_norm _).symm.trans ((h.eval_shift_hom.sub_right_in h.eval_shift_hom (reflexive_bounded_linear_combination_extremality _)).2.trans (norm_sq_eq_sq_norm _))
  have hS : Y.S = (σ.B.weighted_step_function γ).S := (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1
    ((σ.square_of_S_equals_gamma_B_m hY).trans (σ.B.squared_operator_identity σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← distance_p1X_2L, ← distance_p1X_2L, distance_squared_formula_bounded_linear_combination_extremality_3 hc, distance_squared_formula_bounded_linear_combination_extremality_3 e.1, e.2, n hY, n hP]
structure Over (σ τ : extension_data_probabilistic_independence_bounds_3 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i
  weighted_step_function : ∀ γ, τ.B.weighted_step_function γ = (σ.B.weighted_step_function γ).map_isometry_bounded_linear_combination_extremality_2 E.i'
theorem over_of_pushforward (σ : extension_data_probabilistic_independence_bounds_3 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_fiber_eq σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.over_preserves_membership {σ τ : extension_data_probabilistic_independence_bounds_3 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.compatibility_condition_extension_data_boundedness Y γ) :
    τ.compatibility_condition_extension_data_boundedness (Y.map_isometry_bounded_linear_combination_extremality_2 E.i) γ :=
  ⟨by rw [h.X]; exact (equiv_iff_alt E.i).2 hY.compat, by rw [h.weighted_step_function]; exact E.distance_pair_transfer hY.eval_shift_hom⟩
theorem tower_limit_existence (s : ℕ → extension_data_probabilistic_independence_bounds_3 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : extension_data_probabilistic_independence_bounds_3 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : full_equivalence_data (s n).S.src.a), (Y.map_isometry_bounded_linear_combination_extremality_2 (E n).i).map_isometry_bounded_linear_combination_extremality_2 (L (n + 1)).i = Y.map_isometry_bounded_linear_combination_extremality_2 (L n).i := by
  obtain ⟨T, L, hL⟩ := graded_colimit_exists (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨morphism_extensionality (hL n).1, morphism_extensionality (hL n).2⟩
  have hX n : (s n).X.map_isometry_bounded_linear_combination_extremality_2 (L n).i = (s 0).X.map_isometry_bounded_linear_combination_extremality_2 (L 0).i ∧
      ∀ γ, ((s n).B.weighted_step_function γ).map_isometry_bounded_linear_combination_extremality_2 (L n).i' = ((s 0).B.weighted_step_function γ).map_isometry_bounded_linear_combination_extremality_2 (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).weighted_step_function, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.map_fiber_eq (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.map_isometry_bounded_linear_combination_extremality_2 (k n).1⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility

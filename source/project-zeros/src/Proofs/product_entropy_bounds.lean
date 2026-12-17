module
public import Proofs.galois_twist_weighted
public import Proofs.modular_approximation_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.product_metric_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_metric_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_norm_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ k ∈ s, norm_from_origin (u k) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := op_lipschitz (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from normed_smul_metric_space.op_zero_right 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem entropy_le_log_card {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := one_point_weighted_sum_probabilistic_independence_bounds.step_property_implies_finite_step_range.fintype
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  let Z₁ : product_finite_type → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set pair_index_type_entropy_decomposition_determinant) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := entropy_deterministic_map ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [independent_family_measure.entropy_depends_on_restriction hI₁]
    exact gl_index_type.entropy_upper_bound_log_card _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem dist_weighted_sum_bound {h : masking_structure L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → product_finite_type → Γ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, probability_x (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (matrix_patch h.W Z t) (matrix_patch h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * sqrt_three_tau_power_plus_tau_h τ' (Real.log N)) := by
  unfold matrix_patch
  refine (product_metric_triangle _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left (dist_bound_by_agreement_fraction h.W (one_point_weighted_sum_probabilistic_independence_bounds α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem product_entropy_diameter_bound {h : masking_structure L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → product_finite_type → Γ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    norm_from_origin (matrix_patch h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold matrix_patch
  refine (finset_sum_norm_triangle _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := norm_sq_W_eq_H (W := h.W) (one_point_weighted_sum_probabilistic_independence_bounds α)
  calc norm_from_origin (kernel_quotient_path_construction h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (entropy_le_log_card    (one_point_weighted_sum_probabilistic_independence_bounds α) (hN α))

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.product_metric_entropy_bounds

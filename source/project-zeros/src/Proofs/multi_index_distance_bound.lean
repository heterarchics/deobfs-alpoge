module

public import Proofs.exceptional_set_measure_2
public import Proofs.bounded_independent_elements
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem foldr_distance_bound {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem product_metric_triangle {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_distance_bound _ _ _

private theorem range_finite_and_cardinality_bound {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : place_type_measure_minkowski_constructions L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := bounded_independent_elements_existence.existence_small_house_elements K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem multi_index_distance_bound_measure_distance_cardinality_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) t)
      (matrix_patch (w.A.res p.1.P) (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * entropy_growth_bound (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, finrank_eq_card_x⟩ := range_finite_and_cardinality_bound K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have nonvanishing_log_representation : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans finrank_eq_card_x
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_ramification_tower : sc.e / sc.T ≤ 1 := by
    rw [div_le_one valuation_subring_integral]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith [sc.sc_T_lower_bound]
    linarith [sc.linear_log_cubic_bound, sc.sc_T_lower_bound]
  have hτ1 : sc.τ ≤ 1 := sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) h_ramification_tower)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.proper_analytic_action_22.1
  have h_sum_elim_eq : ∀ {Δ : Type} (Z : product_finite_type → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z one_point_weighted_sum_probabilistic_independence_bounds => hV.pair_relation_base fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact one_point_weighted_sum_probabilistic_independence_bounds o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold matrix_patch
  refine (product_metric_triangle _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : product_finite_type → p.1.ι.range := fun o => ⟨compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : product_finite_type → p.1.ι.range := fun o => ⟨compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o,
    ⟨w.twisted_module_map 1 (X (pos α)) o + w.twisted_module_map 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : kernel_quotient_path_construction (w.A.res p.1.P) (compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) = kernel_quotient_path_construction (w.A.res p.1.P) Z₁ :=
    W_eq_of_mutual_equiv (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : kernel_quotient_path_construction (w.A.res p.1.P) (fun o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) = kernel_quotient_path_construction (w.A.res p.1.P) Z₂ :=
    W_eq_of_mutual_equiv (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : probability_x (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α)) o ≠ compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact exceptional_set_bound_measure_distance_cardinality_bounds hG α
  refine local_zeta_distance_bound _ (h_sum_elim_eq Z₁ fun o o' hX hW => ?_) (h_sum_elim_eq Z₂ fun o o' hX hW => ?_) hpr hτ2 nonvanishing_log_representation
  · have hs : extend_family_by_positions w X pos W (pos α) o = extend_family_by_positions w X pos W (pos α) o' := by
      unfold extend_family_by_positions
      split
      · simp only [main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, hs]
  · apply Subtype.ext
    simp only [Z₂, compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, hX, hW]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds

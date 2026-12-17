module

public import Proofs.scaled_invariant_reindexing
public import Proofs.weighted_sup_norm_factor
public import Proofs.permutation_basis_fixing

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime]

theorem basis_pair_in_relation_at_zero {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (B : admissible_data_probabilistic_independence_bounds p M) (B' : admissible_data_probabilistic_independence_bounds p M') {𝒦 : Set (M.F × M'.F)}
    (cone_indep_bounds : product_cone_class 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : measurable_bdd_above_condition p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (dual_eval_map p 0), B'.H γ (dual_eval_map p 0)) ∈ 𝒦 :=
  have h := B.pull_extend_from_level_one_symmetric B' cone_indep_bounds 1 0 (fun d hd => hF d fun e => hd (by simp [e, support_bounded_by_range_probabilistic_independence_bounds_2])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (basis_ne_zero_x 0), h.2 _ (dual_basis_finite_support 0) (by simp [vanishes_on_basis_below])⟩

theorem injective_indexed_family_from_basis {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (B : admissible_data_probabilistic_independence_bounds p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_condition p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (dual_eval_map p (n j.1)) := by
  obtain ⟨𝒦, -, mem, step_bound_transfer⟩ := B.flat_comm_sum_sum_sum (fun α => e p (n α)) (fun α => dual_eval_map p (n α))
    (fun _ => dual_basis_finite_support _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.H_dominates_image j.2.2 (dual_basis_finite_support _) (by simp),
    fun i j => ⟨step_bound_transfer _ _ i.2.2 _ (mem _ _ j.2.2).1, step_bound_transfer _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem exists_embedding_from_finite_type (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, eventually_proj_converges t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem eventually_proj_converges.embedding_zero_component_injective {L : Type} {t : L → ℕ ↪ ℕ} (h : eventually_proj_converges t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : eventually_proj_converges s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : eventually_proj_converges t)
include hq hs ht

theorem exists_homomorphism_pair_with_limit_condition : ∃ (M₀ : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
    (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, stable_representation_structure i y) → ∃ x, finite_strict_complete_distance.cone_maps_to_cone φ hφ x = y (s α) ∧
      finite_strict_complete_distance.cone_maps_to_cone ψ hψ x = (NNReal.sqrt (q α))⁻¹ • box_finset_sum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := factorization_through_common_module (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, stable_representation_structure i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • box_finset_sum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, permutation_agreement_data i (s α) (t ⟨α, l⟩) := fun α l => (permutation_agreement_data.nonempty_when_card_le_j ..).some
      refine pairwise_disjoint_z_equality (I := fun α => variable_set_upto_n p (s α) i) (fun _ _ ne => disjoint_supports_for_distinct_embeddings (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_supports_for_distinct_embeddings (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.stable_representation_exists_preimage (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem exists_diagonalizable_pair_with_coefficient_identity [DecidableEq σ] (D : dense_data_structure W) : ∃ (M₀ : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
    (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_condition p γ} → M₀.F), step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x' ∧ ∀ α γ,
      finite_strict_complete_distance.cone_maps_to_cone φ hφ (x (α, γ)) = D.convolution_identity_D γ.1 (single_entry_row p (s α 0)) ∧ finite_strict_complete_distance.cone_maps_to_cone ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • box_finset_sum Finset.univ fun l => D.convolution_identity_D (γ.1 ∘ scaled_log_quotient p √(q α)) (single_entry_row p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_homomorphism_pair_with_limit_condition (W := W) hq hs ht
  have link : ∀ γ, measurable_bdd_above_condition p γ → ∀ n, (D.B all).F γ (e p n) = D.convolution_identity_D γ (single_entry_row p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (basis_ne_zero_x n), e, eval_single_basis]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_condition p γ}, ∃ x x', finite_strict_complete_distance.cone_maps_to_cone φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      finite_strict_complete_distance.cone_maps_to_cone φ hφ x' = (D.B all).H j.2.1 (dual_eval_map p (s j.1 0)) ∧ finite_strict_complete_distance.cone_maps_to_cone ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        box_finset_sum Finset.univ fun l => D.convolution_identity_D (j.2.1 ∘ scaled_log_quotient p √(q j.1)) (single_entry_row p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := exists_map_embedding (D.B all) (s α)
    obtain ⟨B', hB'⟩ := exists_scaled_reindexed_B_prime (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := basis_pair_in_relation_at_zero B B' (graph_of_action_is_subgroup φ ψ hφ hψ)
      (fun d hd => (h α _ (stable_representation_eventually D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (stable_representation_eventually_h D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (basis_ne_zero_x 0), embed_shift_commutes, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, restrict_shift_commutes, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [embed_shift_commutes, link _ (scaled_log_quotient_preserves_property hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' psi_eq_aeval using key
  have comm := injective_indexed_family_from_basis (D.B all) hs.embedding_zero_component_injective
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (isometry_preserves_relation_iff φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), psi_eq_aeval _⟩⟩
  · rw [hx, hx']; exact comm.H_dominates_image j
  · rw [← isometry_preserves_ternary_relation_iff φ hφ, ← isometry_preserves_ternary_relation_iff φ hφ, hx, hx', hx, hx']; exact comm.step_bound_transfer i j

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

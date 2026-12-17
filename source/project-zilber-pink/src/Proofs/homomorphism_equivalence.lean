module

public import Proofs.basis_reindex_scaling

public import Proofs.finsum_module_relations

public import Proofs.permutation_support_construction

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (pairing_membership_transfer flat_commutes_with_sumSumSumComm weight_inverse_exists)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction (approximable_by_cones measure_preserving_embedding_exists basis_reindex_existence composition_preserves_admissibility)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (basis_eval_at_index_probabilistic_independence_bounds basis_vector_is_finite_support compose_power_map shift_embedding_commute embed_shift_commutes)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime]

private theorem reflecting_hom_preserves_equivalence {M₀ N : finite_strict_complete_distance (positive_valuation_set p)} (φ : M₀.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S) {J : Type} {x x' : J → M₀.F}
    (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x j)) fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x' j)) :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x' := by
  refine ⟨fun j => (finite_strict_complete_distance.preserves_adjacency φ hφ).1 (h.weight_inverse_exists j), fun i j => ?_⟩
  have o := (finite_strict_complete_distance.preserves_adjacency φ hφ).1 (h.weight_inverse_exists i)
  obtain ⟨k, k'⟩ := h.transitive_via i j
  rw [(h.weight_inverse_exists i).bilinear_form_tau_equivalence, finite_strict_complete_distance.preserves_inner_product, finite_strict_complete_distance.preserves_inner_product] at k k'
  exact ⟨(o.bilinear_form_tau_equivalence _).2 k, (o.bilinear_form_tau_equivalence _).2 k'⟩

private theorem all_functor_eval_equals {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (D : dense_data_structure W) {γ : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ)
    (n : ℕ) : (D.B embedding_homomorphism_construction.all).F γ (e p n) = D.convolution_decomposition_under_partition γ (submodule_finite_support_basis p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [four_point_cayley_matrix, e, Finsupp.sum_single_index]

theorem pair_in_compact_set_at_special_points {M M' : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) (B' : admissible_data_probabilistic_independence_bounds p M')
    {𝒦 : Set (M.F × M'.F)} (cone_indep_bounds : closed_convex_cone_pair_with_fib 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : measurable_bdd_above_on_Ico p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (dual_eval_map p 0), B'.H γ (dual_eval_map p 0)) ∈ 𝒦 := by
  have key := admissible_data_probabilistic_independence_bounds.pairing_membership_transfer B B' cone_indep_bounds 1 0 (fun d hd => hF d fun h0 => hd (by simp [mem_support_pair, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (dual_eval_map p 0) (basis_vector_is_finite_support 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem injective_indexing_implies_equivalence {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_on_Ico p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (dual_eval_map p (n j.1)) := by
  obtain ⟨C, -, hmem, h_weyl_norm⟩ := admissible_data_probabilistic_independence_bounds.flat_commutes_with_sumSumSumComm B (fun α => e p (n α)) (fun α => dual_eval_map p (n α))
    (fun α => basis_vector_is_finite_support _) (fun α β => by simp [basis_eval_at_index_probabilistic_independence_bounds, hn.eq_iff])
  exact ⟨fun j => admissible_data_probabilistic_independence_bounds.weight_inverse_exists B j.2.2 (basis_vector_is_finite_support _) (by simp [basis_eval_at_index_probabilistic_independence_bounds]), fun i j =>
    ⟨h_weyl_norm _ _ i.2.2 _ (hmem _ _ j.2.2).1, h_weyl_norm _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem exists_embedding_with_property_scaled_gamma_and_measure_construction (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, approximable_by_cones t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem approximable_by_cones.implies_injective_at_zero {L : Type} {t : L → ℕ ↪ ℕ} (h : approximable_by_cones t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : approximable_by_cones s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : approximable_by_cones t)

include hq hs ht

theorem existence_of_two_homomorphisms_with_sqrt_scaling : ∃ (M₀ : finite_strict_complete_distance.{0} (positive_valuation_set p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
    (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.theta_log_map S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, coherent_family i y) → ∃ x, finite_strict_complete_distance.lift_filter_from_submodule φ hφ x = y (s α) ∧
      finite_strict_complete_distance.lift_filter_from_submodule ψ hψ x = (NNReal.sqrt (q α))⁻¹ • span_of_finset_pairwise Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), embedding_homomorphism_construction.coherent_family i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • span_of_finset_pairwise Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := embedding_homomorphism_construction.module_relation_factorization R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine embedding_homomorphism_construction.pairwise_disjoint_move_equality (I := fun α => character_set_range p (s α) i)
      (fun α β h => embedding_homomorphism_construction.disjoint_of_avoiding (hs h)) hq
      (g := fun α k => embedding_homomorphism_construction.project_all ((embedding_homomorphism_construction.perm_agreeing_below.omega_S_nonempty i (s α) (t ⟨α, k⟩)).some.shifted_finsupp_construction p))
      (I' := fun α k => character_set_range p (t ⟨α, k⟩) i) (fun α k => embedding_homomorphism_construction.perm_agreeing_below.move _)
      (fun a b h => embedding_homomorphism_construction.disjoint_of_avoiding (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := embedding_homomorphism_construction.coherent_family.exists_preimage_x hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (span_of_finset_pairwise Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem existence_of_homomorphisms_for_diophantine_data [DecidableEq σ] (D : dense_data_structure W) :
    ∃ (M₀ : finite_strict_complete_distance.{0} (positive_valuation_set p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
    (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_on_Ico p γ} → M₀.F), step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x' ∧ ∀ α γ,
      finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x (α, γ)) = D.convolution_decomposition_under_partition γ.1 (submodule_finite_support_basis p (s α 0)) ∧ finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • span_of_finset_pairwise Finset.univ fun l =>
          D.convolution_decomposition_under_partition (γ.1 ∘ compose_power_map p √(q α)) (submodule_finite_support_basis p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, house_pow_le_pow_house⟩ := existence_of_two_homomorphisms_with_sqrt_scaling (W := W) hq hs ht
  set B := D.B embedding_homomorphism_construction.all
  have key : ∀ j : σ × {γ // measurable_bdd_above_on_Ico p γ}, ∃ z : M₀.F × M₀.F,
      finite_strict_complete_distance.lift_filter_from_submodule φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      finite_strict_complete_distance.lift_filter_from_submodule ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        span_of_finset_pairwise Finset.univ (fun l => D.convolution_decomposition_under_partition (j.2 ∘ compose_power_map p √(q j.1)) (submodule_finite_support_basis p (t ⟨j.1, l⟩ 0))) ∧
      finite_strict_complete_distance.lift_filter_from_submodule φ hφ z.2 = B.H j.2 (dual_eval_map p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := embedding_homomorphism_construction.basis_reindex_existence B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := embedding_homomorphism_construction.measure_preserving_embedding_exists B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := pair_in_compact_set_at_special_points B₁ B₂ (embedding_homomorphism_construction.graph_is_closed φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (measurable_bdd_above_on_Ico.const 1)).1 d, (hB₂ 1 (measurable_bdd_above_on_Ico.const 1)).1 d hd]
        exact (house_pow_le_pow_house α _ (embedding_homomorphism_construction.F_coherent_eventually D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (measurable_bdd_above_on_Ico.const 1)).2 φ', (hB₂ 1 (measurable_bdd_above_on_Ico.const 1)).2 φ' hφ']
        exact (house_pow_le_pow_house α _ (embedding_homomorphism_construction.H_coherent_eventually D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, embed_shift_commutes], ?_, by rw [hx'.1, (hB₁ γ hγ).2, shift_embedding_commute]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [embed_shift_commutes, ← hcast, all_functor_eval_equals D (hcast ▸ composition_preserves_admissibility hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, reflecting_hom_preserves_equivalence φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (all_functor_eval_equals D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact injective_indexing_implies_equivalence B (n := fun α => s α 0) (embedding_homomorphism_construction.approximable_by_cones.implies_injective_at_zero hs)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

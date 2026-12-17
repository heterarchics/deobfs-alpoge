module

public import Proofs.zmod_lift_equidistribution
public import Proofs.shear_matrix_equidistribution
import Proofs.independent_expectation_sum
import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
import Proofs.fiber_cardinality_sieve
import Proofs.distance_correction_invariance
import Proofs.probabilistic_independence_bounds_4
import Proofs.convex_cone_partial_sums
import Proofs.independent_family_props
import Proofs.independent_rename_partition
import Proofs.kernel_equivariance_local
import Proofs.uniform_random_var_equiv
import Proofs.good_regime_eventual_bounds
import Proofs.conditional_expectation
import Proofs.event_probability_bounds
import Proofs.joint_measure_shifts
import Proofs.finset_sum_cone_lemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def zmod_product_reindex (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace measure_set_sum_commutes

theorem foldr_mem_measure_set {Γ ι : Type} (Z : product_finite_type → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ zero_valued_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ zero_valued_set w.A Z := by
  induction l with
  | nil => exact (admissible_set_property w.A Z).zero
  | cons i l ih => exact (admissible_set_property w.A Z).box _ (hu i) _ ih

theorem sum_commute_foldr_list {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ zero_valued_set w.A (Z k)) :
    span_of_finset_pairwise Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, normed_smul_metric_space.op_zero_right]
  | cons i l ih =>
    show span_of_finset_pairwise Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      span_of_finset_pairwise Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((product_dist_and_shift w.A one_point_weighted_sum_probabilistic_independence_bounds (fun k => hu k i)
      fun k => foldr_mem_measure_set (Z k) l (u k) fun j => hu k j).2).symm

theorem sum_commute_finset {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ zero_valued_set w.A (Z k)) :
    span_of_finset_pairwise Finset.univ (fun k => span_of_finset_pairwise s (u k)) = span_of_finset_pairwise s fun i => span_of_finset_pairwise Finset.univ fun k => u k i :=
  sum_commute_foldr_list one_point_weighted_sum_probabilistic_independence_bounds s.toList u hu

theorem scalar_mul_sum_commutes {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • span_of_finset_pairwise s x = span_of_finset_pairwise s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [normed_smul_metric_space.smul_dist_add, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem lift_compose (v : option_int_type) :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((apply_sieve_equidistribution v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [add_int_to_zmod]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [add_int_to_zmod] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem tower_membership_and_scaling (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (X : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : uniform_random_variable X) :
    Y.Y (fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1))) ∈ zero_valued_set w.A X ∧
      (∀ i, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ∈ zero_valued_set w.A X) ∧
      ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (X o).2) ∈ zero_valued_set w.A X := by
  have hu : uniform_random_variable fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)) := hX.comp (lift_compose v)
  have hL : ∀ i, Loc fun o => restrict_zmod_family i (X o).2 := fun i => hX.1.comp fun x => restrict_zmod_family i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(W_Z_satisfies_predicate (hL i)).mono fun ω ω' h => by simp only [h], (loc_implies_of_construction (hL i)).step_mean⟩, ?_⟩
  refine ⟨sieve_projection_bounds.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (loc_implies_of_construction hL2).step_mean, mul_zero]

end measure_set_sum_commutes

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem tower_compatibility_across_q_qprime (v : option_int_type) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, approximation_data_field_sieve_construction w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    corner_distance_structure (indicator_map q' v ρ₀ (preimage_2 (zmod_product_reindex q) (matrix_word_data.equiv_is_valid (zmod_product_reindex q)) (approximation_data_field_sieve_construction.iInf_mem_x Y)))
      (preimage_2 (zmod_product_reindex q') (matrix_word_data.equiv_is_valid (zmod_product_reindex q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => indicator_map (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hUX.symm⟩
  have hV : uniform_random_variable fun o (φ : Φ) => (zmod_product_reindex q' (X o) φ, zmod_product_reindex q (U o) φ) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((Equiv.prodCongr (zmod_product_reindex q') (zmod_product_reindex q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (shifted_pair X U) h_x_le_u
  obtain ⟨h_weakly_differentiable, h_field_cond_2⟩ := (indep_pi_iff (E := fun φ o => (zmod_product_reindex q' (X o) φ, zmod_product_reindex q (U o) φ))).1 hV
  have hmem := fun φ => measure_set_sum_commutes.tower_membership_and_scaling v ρ₀ (Y φ) _ (h_weakly_differentiable φ)
  have hL : (indicator_map q' v ρ₀ (preimage_2 (zmod_product_reindex q) (matrix_word_data.equiv_is_valid (zmod_product_reindex q)) (approximation_data_field_sieve_construction.iInf_mem_x Y))).Y X =
      preserves_truncation X (lifted_mean_field v ρ₀ (preimage_2 (zmod_product_reindex q) (matrix_word_data.equiv_is_valid (zmod_product_reindex q)) (approximation_data_field_sieve_construction.iInf_mem_x Y)) (shifted_pair X U)) :=
    push_y_evaluates_component _ X U h_x_le_u
  have hR : (preimage_2 (zmod_product_reindex q') (matrix_word_data.equiv_is_valid (zmod_product_reindex q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => indicator_map (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      span_of_finset_pairwise Finset.univ fun φ => preserves_truncation (fun o => zmod_product_reindex q' (X o) φ)
        (lifted_mean_field v ρ₀ (Y φ) (shifted_pair (fun o => zmod_product_reindex q' (X o) φ) (fun o => zmod_product_reindex q (U o) φ))) := by
    show span_of_finset_pairwise _ _ = _
    exact finset_sum_congr_modular_pair_constructions fun φ _ => push_y_evaluates_component _ _ _ (h_weakly_differentiable φ)
  rw [hL, hR, ← independence_expectation.expectation_of_sum_decomposes
    (fun φ => lifted_mean_field v ρ₀ (Y φ) (shifted_pair (fun o => zmod_product_reindex q' (X o) φ) (fun o => zmod_product_reindex q (U o) φ)))
    (fun o φ => zmod_product_reindex q' (X o) φ) (fun o φ => zmod_product_reindex q (U o) φ) hV
    (fun φ => ⟨lifted_field_mean_zero v ρ₀ (Y φ) _ (h_weakly_differentiable φ), lifted_field_fixed_point v ρ₀ (Y φ) _ (h_weakly_differentiable φ)⟩)]
  have spectrum_map_composition_2 : measurable_wrt X (fun o (φ : Φ) => zmod_product_reindex q' (X o) φ) := fun ω ω' h => (zmod_product_reindex q').injective h
  have zmod_two_2 : measurable_wrt (fun o (φ : Φ) => zmod_product_reindex q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [barycenter_eq_of_equivalent spectrum_map_composition_2 zmod_two_2]
  congr 1
  have hb : ∀ φ, (span_of_finset_pairwise (Finset.range r) fun i =>
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) ∈
        zero_valued_set w.A (fun o => (zmod_product_reindex q' (X o) φ, zmod_product_reindex q (U o) φ)) := fun φ =>
    measure_set_sum_commutes.foldr_mem_measure_set _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((span_of_finset_pairwise (Finset.range r) fun i =>
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) ⊞₂
        ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => zmod_product_reindex q (U o) φ) ∈
        zero_valued_set w.A (fun o => (zmod_product_reindex q' (X o) φ, zmod_product_reindex q (U o) φ)) := fun φ =>
    (admissible_set_property w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o)) =
      span_of_finset_pairwise Finset.univ fun φ => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ) := by
    intro i
    have hI : mutually_independent fun (φ : Φ) o => restrict_zmod_family i (zmod_product_reindex q (U o) φ) :=
      injective_map_composition h_field_cond_2 fun φ z => restrict_zmod_family i z.2
    have h_covering_condition : ∀ φ : Φ, Loc fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ) := fun φ =>
      (h_weakly_differentiable φ).1.comp fun z => restrict_zmod_family i z.2
    have h1 : measurable_wrt (fun ω (φ : Φ) => restrict_zmod_family i (zmod_product_reindex q (U ω) φ)) (fun o => restrict_zmod_family i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : measurable_wrt (fun o => restrict_zmod_family i (U o)) (fun ω (φ : Φ) => restrict_zmod_family i (zmod_product_reindex q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((product_of_local_spaces w.A hI h_covering_condition).trans (W_eq_of_mutual_equiv h1 h2)).symm
  have hU' : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U =
      span_of_finset_pairwise Finset.univ fun φ => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => zmod_product_reindex q (U o) φ := by
    have hI : mutually_independent fun (φ : Φ) o => zmod_product_reindex q (U o) φ := injective_map_composition h_field_cond_2 fun φ z => z.2
    have h_covering_condition : ∀ φ : Φ, Loc fun o => zmod_product_reindex q (U o) φ := fun φ => (h_weakly_differentiable φ).1.comp Prod.snd
    have h1 : measurable_wrt (fun ω (φ : Φ) => zmod_product_reindex q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : measurable_wrt U (fun ω (φ : Φ) => zmod_product_reindex q (U ω) φ) := fun ω ω' h => (zmod_product_reindex q).injective h
    exact ((product_of_local_spaces w.A hI h_covering_condition).trans (W_eq_of_mutual_equiv h1 h2)).symm
  calc lifted_mean_field v ρ₀ (preimage_2 (zmod_product_reindex q) (matrix_word_data.equiv_is_valid (zmod_product_reindex q)) (approximation_data_field_sieve_construction.iInf_mem_x Y)) (shifted_pair X U)
      = span_of_finset_pairwise Finset.univ (fun φ => (Y φ).Y fun o =>
            add_int_to_zmod (zmod_product_reindex q (U o) φ) (apply_sieve_equidistribution v (lift (zmod_product_reindex q' (X o) φ)))) ⊞₂
          (span_of_finset_pairwise (Finset.range r) (fun i => span_of_finset_pairwise Finset.univ fun φ =>
              kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) ⊞₂
            ρ₀ • span_of_finset_pairwise Finset.univ fun φ => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => zmod_product_reindex q (U o) φ) := by
        show _ ⊞₂ (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (U o)) ⊞₂
          ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant U) = _
        rw [hU', finset_sum_congr_modular_pair_constructions fun i _ => hrows i]
        rfl
    _ = span_of_finset_pairwise Finset.univ (fun φ => (Y φ).Y fun o =>
            add_int_to_zmod (zmod_product_reindex q (U o) φ) (apply_sieve_equidistribution v (lift (zmod_product_reindex q' (X o) φ)))) ⊞₂
          (span_of_finset_pairwise Finset.univ (fun φ => span_of_finset_pairwise (Finset.range r) fun i =>
              kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) ⊞₂
            span_of_finset_pairwise Finset.univ fun φ => ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => zmod_product_reindex q (U o) φ) := by
        rw [measure_set_sum_commutes.sum_commute_finset h_field_cond_2 (Finset.range r)
          (fun φ i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          measure_set_sum_commutes.scalar_mul_sum_commutes]
    _ = span_of_finset_pairwise Finset.univ fun φ => (Y φ).Y (fun o =>
            add_int_to_zmod (zmod_product_reindex q (U o) φ) (apply_sieve_equidistribution v (lift (zmod_product_reindex q' (X o) φ)))) ⊞₂
          ((span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (zmod_product_reindex q (U o) φ)) ⊞₂
            ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => zmod_product_reindex q (U o) φ) := by
        rw [(product_dist_and_shift w.A h_field_cond_2 hb fun φ => (hmem φ).2.2).2]
        exact (product_dist_and_shift w.A h_field_cond_2 (fun φ => (hmem φ).1) hbc).2
    _ = span_of_finset_pairwise Finset.univ fun φ =>
          lifted_mean_field v ρ₀ (Y φ) (shifted_pair (fun o => zmod_product_reindex q' (X o) φ) (fun o => zmod_product_reindex q (U o) φ)) := rfl

end spectral_character_approximation.sieve_equidistribution

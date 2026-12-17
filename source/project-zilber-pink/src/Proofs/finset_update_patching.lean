module
public import Proofs.finset_update_family
public import Proofs.sum_elim_family_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem well_definedness_of_construction_finset_update_and_approximation {w : main_construction_data_additive_combinatorics_sieve L} {scale_params_3 : sieve_parameter_context} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {ad_invariant_set : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.uniform_bound_data scale_params_3 σ κ ad_invariant_set β c) {N₁ N₂ : κ → ℕ} (h₁ : U.good_sequence_properties N₁)
    (h₂ : U.good_sequence_properties N₂) {X₁ : ∀ α, saturation_set → uniform_ball w.D (N₁ α)} {X₂ : ∀ α, saturation_set → uniform_ball w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.combine_2 N₁ h₁ X₁ = U.combine_2 N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem cast_invariance_of_construction (w : main_construction_data_additive_combinatorics_sieve L) {n n' : ℕ} (e : n = n') (X : saturation_set → uniform_ball w.D n)
    (h : (saturation_set → uniform_ball w.D n) = (saturation_set → uniform_ball w.D n')) : w.twisted_module_map 1 (cast h X) = w.twisted_module_map 1 X := by
  subst e
  rfl

theorem override_eq_new_on_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    finset_update S N N' α = N' α := by
  simp [finset_update, h]

theorem override_eq_old_on_not_mem {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    finset_update S N N' α = N α := by
  simp [finset_update, h]

theorem patched_heq_new_on_mem (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (finset_update_family_cast w S Y Y' α) (Y' α) := by
  unfold finset_update_family_cast
  split
  · exact cast_heq _ _
  · contradiction

theorem patched_heq_old_on_not_mem (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (finset_update_family_cast w S Y Y' α) (Y α) := by
  unfold finset_update_family_cast
  split
  · contradiction
  · exact cast_heq _ _

theorem patched_eval_eq_new_on_mem (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.twisted_module_map 1 (finset_update_family_cast w S Y Y' α) = w.twisted_module_map 1 (Y' α) := by
  unfold finset_update_family_cast
  split
  · exact cast_invariance_of_construction w (override_eq_new_on_mem h).symm _ _
  · contradiction

theorem patched_eval_eq_old_on_not_mem (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.twisted_module_map 1 (finset_update_family_cast w S Y Y' α) = w.twisted_module_map 1 (Y α) := by
  unfold finset_update_family_cast
  split
  · contradiction
  · exact cast_invariance_of_construction w (override_eq_old_on_not_mem h).symm _ _

theorem main_approximation_bound_finset_update_and_approximation (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.weak_norm_condition (N α)) (hN' : ∀ α, K.weak_norm_condition (N' α))
      (Y : ∀ α, saturation_set → uniform_ball w.D (N α)) (Y' : ∀ α, saturation_set → uniform_ball w.D (N' α)) (nondegenerate_shift : κ → ℕ) [∀ α, NeZero (nondegenerate_shift α)]
      (Z : ∀ α, saturation_set → uniform_ball w.D (nondegenerate_shift α)), (∀ α, K.weak_norm_condition (nondegenerate_shift α)) → (∀ α, nondegenerate_shift α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → proper_analytic_action_data (fun o => ((fun α => finset_update_family_cast w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, proper_analytic_action_data (fun o α => finset_update_family_cast w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, probability_x (fun o => w.twisted_module_map 1 (Y' α) o ≠ w.twisted_module_map 1 (Y α) o + m * w.twisted_module_map 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.field_map p (K.U.combine_2 N' (K.weak_norm_gives_coverage hN') Y')) (w.field_map p (K.U.combine_2 N (K.weak_norm_gives_coverage hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := stability_under_single_index_change hH
  refine ⟨c₂, fun c hc cF w sc g r_val σ p κ _ _ K N N' _ _ hN hN' Y Y' nondegenerate_shift _ Z h_coeff_bounded_3 threshold_bound_5 extension_defect threshold_bound_indexing_construction m hm h_house_bound_m hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.weak_norm_condition (finset_update S N N' α) := fun S α => by
    unfold finset_update
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.field_map p (K.U.combine_2 (finset_update S N N') (K.weak_norm_gives_coverage (hS S)) (finset_update_family_cast w S Y Y')))
        (w.field_map p (K.U.combine_2 N (K.weak_norm_gives_coverage hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [well_definedness_of_construction_finset_update_and_approximation K.U (K.weak_norm_gives_coverage (hS ∅)) (K.weak_norm_gives_coverage hN)
        (funext fun α => override_eq_old_on_not_mem (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact patched_heq_old_on_not_mem w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have reduce_polynomial_identity_to_S := hc₂ c hc cF w sc g r_val σ p κ K a (finset_update S N N') (finset_update (insert a S) N N')
        (K.weak_norm_gives_coverage (hS S)) (K.weak_norm_gives_coverage (hS _)) (hS S) (hS _)
        (fun α hα => by simp [finset_update, hα]) (finset_update_family_cast w S Y Y') (finset_update_family_cast w (insert a S) Y Y')
        (fun α hα => by
          by_cases mem_lp_composition : α ∈ S
          · exact (patched_heq_new_on_mem w Y Y' (Finset.mem_insert_of_mem mem_lp_composition)).trans
              (patched_heq_new_on_mem w Y Y' mem_lp_composition).symm
          · exact (patched_heq_old_on_not_mem w Y Y' (by simp [hα, mem_lp_composition])).trans
              (patched_heq_old_on_not_mem w Y Y' mem_lp_composition).symm)
        (nondegenerate_shift a) (Z a) (h_coeff_bounded_3 a) (by rw [override_eq_old_on_not_mem ha]; exact threshold_bound_5 a) (extension_defect S a ha) (threshold_bound_indexing_construction _) m hm h_house_bound_m
        (by
          rw [patched_eval_eq_new_on_mem w Y Y' (Finset.mem_insert_self a S), patched_eval_eq_old_on_not_mem w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.field_map p (K.U.combine_2 (finset_update S N N') (K.weak_norm_gives_coverage (hS S))
              (finset_update_family_cast w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add reduce_polynomial_identity_to_S ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [well_definedness_of_construction_finset_update_and_approximation K.U (K.weak_norm_gives_coverage (hS _)) (K.weak_norm_gives_coverage hN')
    (funext fun α => override_eq_new_on_mem (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact patched_heq_new_on_mem w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation

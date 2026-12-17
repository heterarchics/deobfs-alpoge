module
public import Proofs.tensor_solution_construction
public import Proofs.closure_monotone_and_measurable
public import Proofs.cone_eval_mod_p
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure katet_metric_space spectral_character_approximation.lattice_approximation_constructions.measurable_set_closure_properties

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem foldr_preserves_membership {κ : Type} {Γ : Type} {V : product_finite_type → Γ} (x : κ → W.M.F) (hx : ∀ k, stabilizer_of_coloring V (x k))
    (l : List κ) : stabilizer_of_coloring V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (fixed_set_of_cocycle_nonempty_closed V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact cone_closed_under_binary_op (hx k) ih

theorem sum_distributes_over_addition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → mono_data r)
    (ht : ∀ k, all_satisfy_predicate n (t k)) (hm : ∀ k, all_satisfy_predicate n (m k)) (h_is_integral_3 : ∀ k, tensor_vanishes_outside_set (I k) (t k))
    (h_def_6 : ∀ k, tensor_vanishes_outside_set (I k) (m k)) (u : κ → option_int_type) :
    span_of_finset_pairwise s (fun k => cone_family_by_option_int S n (t k) Z (u k)) ⊞₂ span_of_finset_pairwise s (fun k => cone_family_by_option_int S n (m k) Z₁ (u k)) =
      span_of_finset_pairwise s fun k => cone_family_by_option_int S n (t k) Z (u k) ⊞₂ cone_family_by_option_int S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, finite_reindex_prop, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_50
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, tensor_vanishes_outside_set (I k)ᶜ (t j) := by
    intro l k exists_compatible_beta homomorphism_lift_via_surjection hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => exists_compatible_beta (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 homomorphism_lift_via_surjection) hjk
    exact h_is_integral_3 j i a μ fun log_height_bound_2 => Set.disjoint_left.1 hd log_height_bound_2 (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      is_nonpositive_on_special_set ((l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have h_not_diff := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact of_boxsum S hW one_point_weighted_sum_probabilistic_independence_bounds (hI k) ⟨t k, u k, ht k, h_is_integral_3 k, rfl⟩
        (foldr_binary_op_zero_or_predicate S t ht u (I k)ᶜ l (hoff l k h_not_diff.1 (hs k (by simp)) hs')) (ih h_not_diff.2 hs')
  have log_bound_8 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => cone_family_by_option_int S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => cone_family_by_option_int S n (t k) Z (u k) ⊞₂ cone_family_by_option_int S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have h_not_diff := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have h_cast_left : is_nonpositive_on_special_set (((k :: l).map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at h_cast_left ⊢
      rw [← ih h_not_diff.2 hs']
      exact (pythagorean_indep_families hind (cone_eval_is_integral S (ht k) one_point_weighted_sum_probabilistic_independence_bounds (u k)) (hN l h_not_diff.2 hs') h_cast_left (cone_eval_is_nonneg S (ht k) one_point_weighted_sum_probabilistic_independence_bounds (u k))
        (foldr_preserves_membership _ (fun j => cone_eval_is_nonneg S (ht j) one_point_weighted_sum_probabilistic_independence_bounds (u j)) l) (cone_eval_is_nonneg S (hm k) finite_reindex_prop (u k))
        (foldr_preserves_membership _ (fun j => cone_eval_is_nonneg S (hm j) finite_reindex_prop (u j)) l)).2.2.symm
  simp only [span_of_finset_pairwise]
  exact log_bound_8 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

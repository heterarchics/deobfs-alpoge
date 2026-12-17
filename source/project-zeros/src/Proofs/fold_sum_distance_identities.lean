module

public import Proofs.spectral_frame_parameters
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem sum_commute_foldr_list (A : matroid_structure_entropy_decomposition_determinant_3) {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k}
    (hX : mutually_independent set_mapped_x) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ zero_valued_set A (set_mapped_x k)) (t : List ι) :
    span_of_finset_pairwise Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => span_of_finset_pairwise Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using finset_sum_eq_zero_of_all_zero (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ zero_valued_set A (set_mapped_x k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (admissible_set_property A (set_mapped_x k)).zero
      | cons b t ih' => exact (admissible_set_property A (set_mapped_x k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (product_dist_and_shift A hX (fun k => hu a k) hmem).2]

private theorem double_sum_commute_entropy_partition_approximation (A : matroid_structure_entropy_decomposition_determinant_3) {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k}
    (hX : mutually_independent set_mapped_x) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ zero_valued_set A (set_mapped_x k)) :
    span_of_finset_pairwise Finset.univ (fun k => span_of_finset_pairwise Finset.univ fun l => u l k) =
      span_of_finset_pairwise Finset.univ fun l => span_of_finset_pairwise Finset.univ (u l) := by
  exact sum_commute_foldr_list A hX u hu _

theorem linear_combination_of {sc sc' : sieve_parameter_context} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (h_j_in_adjoin : ∀ α l, w.field_sieve_data sc' (q α) (b α l)) (c : ℝ≥0)
    (left_kernel_of_one_minus_eps : ∀ α (V : product_finite_type → ZMod (q α)), (J α).Y V = span_of_finset_pairwise Finset.univ fun l => c • (h_j_in_adjoin α l).Y V)
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (hX : uniform_random_variable (fun ω k => X k ω)) :
    w.build_mf_from_j_x N J X = span_of_finset_pairwise Finset.univ fun l => c • w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X := by
  obtain ⟨hU, hI⟩ := indep_pi_iff.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (h_j_in_adjoin k.1 l).Y (X k) ∈ zero_valued_set w.A (X k) := fun l k =>
    (admissible_set_property w.A (X k)).smul c _ ⟨(h_j_in_adjoin k.1 l).fix _ (hU k), (h_j_in_adjoin k.1 l).mean _ (hU k)⟩
  have e1 : w.build_mf_from_j_x N J X = span_of_finset_pairwise Finset.univ fun k : σ × Fin N => span_of_finset_pairwise Finset.univ fun l => c • (h_j_in_adjoin k.1 l).Y (X k) :=
    finset_sum_congr_modular_pair_constructions fun k _ => left_kernel_of_one_minus_eps k.1 (X k)
  rw [e1, double_sum_commute_entropy_partition_approximation w.A hI (fun l k => c • (h_j_in_adjoin k.1 l).Y (X k)) hmem]
  refine finset_sum_congr_modular_pair_constructions fun l _ => ?_
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]

theorem dist_squared_as_sum_of_squares {sc sc' : sieve_parameter_context} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (J' : ∀ α, w.field_sieve_data sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1))
    (hX : uniform_random_variable (fun ω k => X k ω)) :
    dist (w.build_mf_from_j_x N J X) (w.build_mf_from_j_x N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := indep_pi_iff.1 hX
  exact product_distance_squared w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end spectral_character_approximation.entropy_partition_approximation

end

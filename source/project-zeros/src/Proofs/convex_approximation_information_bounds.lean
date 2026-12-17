module

public import Proofs.tensor_complexity_fisher_info

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set euclidean_plane} {G : ℝ} {F : Flat} {ψ : entropy_function_axioms R B G}

theorem flat_measure_range (F : Flat) (y : A → euclidean_plane) : F.g y = mean_width (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ y isEmptyElim, zero_div, ← eq_range,
      Subsingleton.elim y fun _ => 0, constant_zero_indexed_norm_entropy_fiber]
  · rw [F.flat_mean_sup_projection_equals_g, eq_range]

theorem information_monotone_range_convex_approximation_information_bounds_3 (ψ : entropy_function_axioms R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.fisher_info_monotone_under_map b pos' f

section
variable (hG : 0 < G) (h : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id)
include hG h

private theorem information_single_point_addition [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (mean_width (Subtype.val '' insert q (Set.range pos)) - mean_width (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.option_elim_I_inequality hG (F := F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 Subtype.val) (fun T y => h T y) b pos q
  simp only [valuation_class_entropy_decomposition_determinant_3.map_g_valuation, flat_measure_range, Set.range_comp, e] at h1
  linarith [information_monotone_range_convex_approximation_information_bounds_3 ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem information_finite_set_addition [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (mean_width (Subtype.val '' (Set.range pos' ∪ Z)) - mean_width (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using information_monotone_range_convex_approximation_information_bounds_3 ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := information_single_point_addition hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem information_bounded_set_bound_convex_approximation_information_bounds_3 [Nonempty A'] (b : B) {K : Set euclidean_plane} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : euclidean_plane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : euclidean_plane) ∈ K) :
    ψ.I b pos ≤ mean_width K + (ψ.I b pos' - mean_width (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : mean_width (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ mean_width K :=
    mono_indexed_norm_entropy_fiber_3 (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [information_finite_set_addition hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem information_perturbation_bound (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : euclidean_plane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.psi_I_lipschitz hG (F := F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.dist_eq_3] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : euclidean_plane) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds

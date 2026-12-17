module

public import Proofs.tensor_complexity_fisher_info

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set euclidean_plane} {G : ℝ} {F : Flat} {ψ : entropy_function_axioms R B G}

theorem flat_g_equals_measure_range (F : Flat) (y : A → euclidean_plane) : F.g y = mean_width (Set.range y) := by
  rw [← schmidt_bound_equals_mean_width_of_range]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, length_constant_map_zero]
  · exact F.f_g_eq y

theorem information_monotone_range_convex_approximation_information_bounds_2 (ψ : entropy_function_axioms R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.fisher_info_monotone_under_map b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.derivation_extension_property_derivation_valuation_extension F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id)
include hG h

private theorem information_insert_bound [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (mean_width (Subtype.val '' insert q (Set.range pos)) - mean_width (Subtype.val '' Set.range pos)) := by
  have ht := ψ.fisher_info_option_bound hG (F := F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [valuation_class_entropy_decomposition_determinant_2.map_g_valuation, valuation_class_entropy_decomposition_determinant_2.map_g_valuation, flat_g_equals_measure_range, flat_g_equals_measure_range, Set.range_comp, Set.range_comp, hr] at ht
  exact (information_monotone_range_convex_approximation_information_bounds_2 ψ b (hp.trans hr.ge)).trans ht

private theorem information_finite_union_bound [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (mean_width (Subtype.val '' (Set.range pos' ∪ Z)) - mean_width (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using information_monotone_range_convex_approximation_information_bounds_2 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let convex_hull_map : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range convex_hull_map = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := information_insert_bound hG h b convex_hull_map q (hr ▸ hp)
    have h2 := ih _ convex_hull_map hr.le
    rw [hr] at h1
    linarith

theorem information_bounded_set_bound_convex_approximation_information_bounds_2 [Nonempty A'] (b : B) {K : Set euclidean_plane} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : euclidean_plane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : euclidean_plane) ∈ K) :
    ψ.I b pos ≤ mean_width K + (ψ.I b pos' - mean_width (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := information_finite_union_bound hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : mean_width (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ mean_width K := by
    refine diameter_monotone ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem psi_lipschitz_bound (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : euclidean_plane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.info_change_bound hG (F := F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2, dist_comm]
  exact hd a
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds

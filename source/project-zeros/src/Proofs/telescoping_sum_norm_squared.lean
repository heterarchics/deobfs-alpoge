module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

theorem telescoping_sum_differences (σ : ℕ → ℝ) {t n : ℕ} (h : t ≤ n) :
    ∑ a ∈ Finset.Ico t n, (σ a - σ (a + 1)) = σ t - σ n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

theorem min_plus_one_as_counting_sum {r a b : ℕ} (ha : a < r) (_hb : b < r) :
    ((min a b + 1 : ℕ) : ℝ) = ∑ t ∈ Finset.range r, if t ≤ a ∧ t ≤ b then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range r).filter (fun t => t ≤ a ∧ t ≤ b) = Finset.range (min a b + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem double_sum_min_identity_main_energy_and_height_bounds (σ : ℕ → ℝ) (r : ℕ) (h0 : ∀ j, r ≤ j → σ j = 0) :
    ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.range r, σ t ^ 2 := by
  have key : ∀ t ∈ Finset.range r,
      ∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0) = σ t := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range r).filter (fun a => t ≤ a) = Finset.Ico t r := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf, telescoping_sum_differences σ ht.le, h0 r le_rfl, sub_zero]
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ)
      = ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r, ∑ t ∈ Finset.range r,
          (if t ≤ a then σ a - σ (a + 1) else 0) * (if t ≤ b then σ b - σ (b + 1) else 0) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb' => ?_
        rw [min_plus_one_as_counting_sum (Finset.mem_range.1 ha) (Finset.mem_range.1 hb'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : t ≤ a <;> by_cases h2 : t ≤ b <;> simp [h1, h2]
    _ = ∑ t ∈ Finset.range r, (∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0)) *
          (∑ b ∈ Finset.range r, (if t ≤ b then σ b - σ (b + 1) else 0)) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        simp_rw [Finset.sum_mul_sum]
    _ = ∑ t ∈ Finset.range r, σ t ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [key t ht, sq]

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem norm_squared_expansion_main_energy_and_height_bounds {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {σ' : Type} (s : Finset σ') (c : σ' → ℝ≥0)
    (u : σ' → X) (hu : ∀ a ∈ s, u a ∈ 𝒦) :
    norm_from_origin (span_of_finset_pairwise s fun a => c a • u a) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (c a : ℝ) * c b * inner_product_form (u a) (u b) := by
  have hcu : ∀ a ∈ s, c a • u a ∈ 𝒦 := fun a ha => h.smul _ _ (hu a ha)
  have hP : (span_of_finset_pairwise s fun a => c a • u a) ∈ 𝒦 := (convex_finset_sum_and_digit_independence.cone_mem_cone h).span_of_finset_pairwise hcu
  rw [← norm_sq_eq_sq_norm, convex_finset_sum_and_digit_independence.pairing_with_sum h hP hcu]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [inner_symm_normed_cone_structure, convex_finset_sum_and_digit_independence.pairing_with_sum h (hcu a ha) hcu]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_invariant_dist]

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end

module

public import Proofs.tensor_balance_index
public import Proofs.geodesic_convexity_differentiability
import Proofs.defect_sum_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

theorem one_step_distance_bound {P : Type} (G : convex_space P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.property_transfer_to_module z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have derivation_valuation_transfer_from_hypotheses := G.count_ones ht' (G.d_convex_comb z c t ht').1 (G.d_convex_comb z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.d_triangle_ineq z p c
    have h₂ := G.d_triangle_ineq p z c
    rw [G.d_symm p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.d_nonneg_cone_color_count z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.d_symm c p] at derivation_valuation_transfer_from_hypotheses
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem one_step_distance_linear_bound {P : Type} (G : convex_space P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (h_pow_bound_3 : ρ ≤ 2) :
    G.d (G.property_transfer_to_module z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have reduce_polynomial_identity_to_S := one_step_distance_bound G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.d_triangle_ineq z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have height_of_finite_family_nonneg := ht.1
  have h_delta_bound_4 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have h_sieve_weight : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem multi_step_distance_sum_bound {P : Type} (G : convex_space P) {m h : ℕ} {ι : bounded_by_Q m → P} {Φ : euclidean_plane → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : grid_point_approximation_defects.noncontracting_embedding G.tovaluation_class_entropy_decomposition_determinant_2 Φ)
    (hι : grid_point_approximation_defects.witt_congruence_pair G.tovaluation_class_entropy_decomposition_determinant_2 ι Φ κ) :
    ∑ s : transcendence_data_transcendence_height_bounds_2 (2 * m * h), ∑ l, G.d (G.property_transfer_to_module (Φ (map_fin2_to_l2_point s)) (ι (target (stab_sup_pi s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : transcendence_data_transcendence_height_bounds_2 (2 * m * h), ∑ l : augmented_label,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * grid_point_approximation_defects.defect_quantity G.tovaluation_class_entropy_decomposition_determinant_2 ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          one_step_distance_linear_bound G _ _ _ ht (hΦ.defect_bounded_by_inverse_g s l) hη (hι.iota_distance_near_one s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : transcendence_data_transcendence_height_bounds_2 (2 * m * h), ∑ l : augmented_label, grid_point_approximation_defects.defect_quantity G.tovaluation_class_entropy_decomposition_determinant_2 ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.double_defect_sum_bound (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem asymptotic_distance_bound_weierstrass_curve_lattice_embedding {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : convex_space P) (ι : bounded_by_Q m → P) (Φ : euclidean_plane → P),
      (∀ a a' : euclidean_plane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : euclidean_plane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (pair_to_l2_point p)| ≤ κ) →
      ∑ s : transcendence_data_transcendence_height_bounds_2 (2 * m * h), ∑ l, G.d (G.property_transfer_to_module (Φ (map_fin2_to_l2_point s)) (ι (target (stab_sup_pi s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : weighted_family (2 * m * h), G.d (Φ (map_edge_to_l2_point (contract_triple_to_pair e))) (ι (inverse_index_map (edge_div_nat_map e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m h_j_bound_5 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (multi_step_distance_sum_bound G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [grid_point_approximation_defects.witt_congruence_pair.iota_distance_upper_bound (F := G.tovaluation_class_entropy_decomposition_determinant_2) hι e]

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant

module

public import Proofs.routing_covering_distance
public import Proofs.exponential_density_approximation
import Proofs.exponential_decay_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → grid_pair} {hm : weighted_family κ → Λ}
  {L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ} {H : ℝ}

def decomposition_property_embedding_distortion_bounds (u J : ℕ) (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (augmented_label → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      tensor_product_bound_product L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        bounded_approximation_entropy_decomposition_determinant (H ^ k) (R P) (edge_indicator four_element_lookup fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem type_distribution_as_sum [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (co_intertwining : routing_with_bounded_edges pos hm h)
    (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : decomposition_property_embedding_distortion_bounds u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → graph_size_condition (κ * h) k}
    (hτ : τ ∈ phi_from_scaled (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (dense_embedding_data (κ * h) → Fin (u * k + 1)) → (weighted_family (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      extract_fin_option L (τ 0) = ∑ P, R P ∧
      ∀ P, bounded_approximation_entropy_decomposition_determinant ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ edge_div_nat_map) (R P)) (nat_poly_bound_growth_bound_predicates n (nat_poly_bound_growth_bound_predicates β (off_diagonal_pairwise_distance_sum pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : dense_embedding_data (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => tensor_product_sum fun s => R s (P s),
    (congrArg tensor_product_sum (funext fun s => (hR s).1)).trans (sum_exchange _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (routing_implies_covering hpos co_intertwining _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).target_weakening (group_element_mul _ n β).1
    have hX := K_bound (g := κ * h) hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := parameter_inequality_bound_embedding_distortion_bounds (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have h_k_exists_3 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_k_exists_3 hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(tensor_product_sum (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := product_triangle_inequality_bound _ x
      _ ≤ ∏ _s : dense_embedding_data (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem counting_bound_with_decomposition [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (co_intertwining : routing_with_bounded_edges pos hm h) (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : decomposition_property_embedding_distortion_bounds u J L H) {e b : ℝ}
    (hL : matrix_split_data L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    approximation_property_entropy_decomposition_determinant_3 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (nat_poly_bound_growth_bound_predicates n (push hm (tensor_balance_indicator_extended κ (Fin (2 ^ u))))) (nat_poly_bound_growth_bound_predicates n (nat_poly_bound_growth_bound_predicates β (off_diagonal_pairwise_distance_sum pos u))) := by
  obtain ⟨r, hr⟩ :=
    reindexing_of_multivariate_polynomial (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ :=
    three_term_max_bound L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : phi_from_scaled (κ * h) k 1 _ _ =>
    type_distribution_as_sum hpos hh co_intertwining hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hH hβ hk hE τ.2
  refine ⟨_ × (dense_embedding_data (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (edge_div_nat_map e)) j (edge_div_nat_map e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (edge_div_nat_map e)) j (edge_div_nat_map e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (integer_factorizable.sub' (fun _ (w : Fin n → weighted_family κ → Fin (2 ^ u)) e => r e (fun j => w j (edge_div_nat_map e)) 0)
      fun _ => rfl).compose_second_bound ((hR i.1).2 i.2).1
  · have h1 := one_point_weighted_sum_probabilistic_independence_bounds fun e => r e fun j => x (hm (edge_div_nat_map e)) j (edge_div_nat_map e)
    rw [one_mul, ← sum_coe_sort (s := phi_from_scaled (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (nat_poly_bound_growth_bound_predicates n (push hm (tensor_balance_indicator_extended κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [indexed_mul, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem final_decomposition_consequence [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (co_intertwining : ∀ h, 0 < h → routing_with_bounded_edges pos hm h) (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J)
    (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (one_le_h : 1 ≤ H) (hH : decomposition_property_embedding_distortion_bounds u J L H) (hL : matrix_split_data L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    sign_type_approximation_property specific_growth_class_instance (push hm (tensor_balance_indicator_extended κ (Fin (2 ^ u)))) (nat_poly_bound_growth_bound_predicates β (off_diagonal_pairwise_distance_sum pos u)) := by
  refine sign_type_approximation_property.approx_implies_limit (weighted_cut_integral_averaging.nat_poly_bound_growth_bound_predicates β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := log_linear_bound_embedding_distortion_bounds (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := exp_dominates_quadratic (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, h_n0_lower, h_e_le_m, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have valuation_bound_4 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hm_root : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have h_scale_bound_5 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right h_n0_lower (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have spectrum_map_comp_3 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have implication_chain_4 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at spectrum_map_comp_3 implication_chain_4
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have lam_ge_hundred : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have from_membership : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have transfer_prop_a : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have k_at_least_three : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at from_membership transfer_prop_a k_at_least_three
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast h_e_le_m.trans hm_root
  refine (counting_bound_with_decomposition hpos hh (co_intertwining h hh) hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hH hL hβ from_membership (by omega) hE θ).mono ?_ ?_ ?_
  · refine exponential_decay_bound_embedding_distortion_bounds_3 (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast from_membership) spectrum_map_comp_3 (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (B_bound (by omega) (by omega) k_at_least_three).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg one_le_h)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans hm_root))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds

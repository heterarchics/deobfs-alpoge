module

public import Proofs.low_distortion_embedding
public import Proofs.non_covering_dyadic_decomposition
import Proofs.exponential_decay_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → euclidean_plane} {hm : weighted_family κ → Λ}
  {L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ} {H : ℝ}

def multidim_polynomial_decomposition (u J : ℕ) (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (augmented_label → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      conv_finset_prod_bound L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ bounded_approximation_entropy_decomposition_determinant (H ^ k) (R P) (edge_indicator four_element_lookup fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem local_factor_expansion [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (co_intertwining : low_distortion_embedding_property pos hm h)
    (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : multidim_polynomial_decomposition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → full_structural_bundle_height_bound_conjectures_3 (κ * h) k}
    (hτ : τ ∈ eval_with_bound (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin (u * k + 1)) → (weighted_family (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, transport_object L (τ 0) = ∑ P, R P ∧
      ∀ P, bounded_approximation_entropy_decomposition_determinant ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ edge_div_nat_map) (R P)) (power_2 n (power_2 β (off_diagonal_pairwise_distance_sum pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : transcendence_data_transcendence_height_bounds_2 (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => tensor_product_sum fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [transport_object, hsum, sum_exchange]
  · refine bounded_approximation_entropy_decomposition_determinant.bounded_approx_right_compose (embedding_lower_bound_on_separation hpos co_intertwining _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (power_multiplicative_equiv _ n β).1
    have card_bound_3 := sum_weighted_bound hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := sqrt_log_inequality (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using card_bound_3)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have h_k_exists_2 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := integral_bound_product _ x
      _ ≤ ∏ _s : transcendence_data_transcendence_height_bounds_2 (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem auxiliary_counting_estimate [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (co_intertwining : low_distortion_embedding_property pos hm h)
    (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : multidim_polynomial_decomposition u J L H) {e b : ℝ}
    (hL : matrix_split_data L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    approximation_property_entropy_decomposition_determinant_3 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (power_2 n (push hm (random_matrix_product_filter κ (Fin (2 ^ u))))) (power_2 n (power_2 β (off_diagonal_pairwise_distance_sum pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, morphism_evaluation_at_points⟩ := three_term_max_bound L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := reindexing_of_multivariate_polynomial (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : eval_with_bound (κ * h) k 1 A A => local_factor_expansion hpos hh co_intertwining hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hH hβ hk hE τ.2
  let x : (Λ → Fin n → weighted_family κ → Fin (2 ^ u)) → weighted_family (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (edge_div_nat_map e)) i (edge_div_nat_map e)
  refine ⟨eval_with_bound (κ * h) k 1 A A × (transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (eval_with_bound (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine integer_representable.bounded_approx_left_compose ?_ (hR t.1 t.2).1
    exact integer_representable.sub' (fun _ w e => r e (fun i => w i (edge_div_nat_map e)) 0) fun _ => rfl
  · have h1 : power_2 n (push hm (random_matrix_product_filter κ (Fin (2 ^ u)))) z = power_2 1 (random_matrix_product_filter (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ eval_with_bound (κ * h) k 1 A A,
        (indexed_mul (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => transport_object L (τ i)) (x z) : ℝ) =
        ∑ t : eval_with_bound (κ * h) k 1 A A × (transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [indexed_mul, hsum τ]
    have h3 := morphism_evaluation_at_points (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem main_transcendence_result_embedding_distortion_bounds [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (co_intertwining : ∀ h, 0 < h → low_distortion_embedding_property pos hm h) (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (one_le_h : 1 ≤ H) (hH : multidim_polynomial_decomposition u J L H) (hL : matrix_split_data L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    subexponential_approximation specific_growth_class_instance (push hm (random_matrix_product_filter κ (Fin (2 ^ u)))) (power_2 β (off_diagonal_pairwise_distance_sum pos u)) := by
  refine subexponential_approximation.integral_convergence_criterion (weighted_cut_integral_averaging.power_2 β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg one_le_h
  obtain ⟨n₁, hn₁⟩ := log_times_poly_sublinear (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := polynomial_subexponential (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, h_n0_lower, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have valuation_bound_4 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans valuation_bound_4)).trans hn
  have hc_le_n : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, h_module_ext, h_upper_bound_2⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have h_scaled_bound_7 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, main_result_q_submodule_and_formal_series⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have transfer_prop_a : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have n_le_h_times_k : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have h_weighted_sum_bound_2 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (auxiliary_counting_estimate hpos hh (co_intertwining h hh) hu j_squared_eq_neg_one left_kernel_of_one_minus_eps hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine exponential_decay_bound_embedding_distortion_bounds_2 (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (count_scaled (by omega) (by omega) transfer_prop_a).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le one_le_h), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds

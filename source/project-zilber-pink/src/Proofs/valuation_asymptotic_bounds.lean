module

public import Proofs.weierstrass_approximation_bounds
public import Proofs.midpoint_distance_bound_2
public import Proofs.low_distortion_embedding
public import Proofs.metric_filter_extension
import Proofs.lattice_path_distance_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem val_triangle_inequality_log_card {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : valuation_class_entropy_decomposition_determinant_3 P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (approx_of_leq_R T y') ≤ F.val (approx_of_leq_R T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.multi_vertex_update_bound T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem val_bound_uniform_distance {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : valuation_class_entropy_decomposition_determinant_3 P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (approx_of_leq_R T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := val_triangle_inequality_log_card F T (fun _ => z) y
  rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_function_space_augmented_fiber_approximation (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem val_bound_product_polynomial {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) (L : Fin 3 → (augmented_label → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : augmented_label → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : augmented_label → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * def_complement_element L k τ M x) ≠ 0) :
    F.val (approx_of_leq_R (fun x : augmented_label → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * def_complement_element L k τ M x) y) ≤
      #M * F.val (approx_of_leq_R (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (augmented_label → ↥Mᶜ → Q) → ℚ := fun u =>
    def_complement_element L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := val_bound_uniform_distance F R z y ht
  simp only [log_card_function_space_augmented_fiber_approximation, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (approx_of_leq_R (proj_second_component (indexed_mul fun _ : ↥M => L 0) R) y) :=
        F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [proj_second_component, indexed_mul, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact depends_only_on_complement L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.matrix_mul_span_mem _ _ y
    _ ≤ _ := by
      rw [F.indexed_mul _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem val_bound_mixed_evaluation {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) (L : Fin 3 → (augmented_label → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : augmented_label → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (approx_of_leq_R (tensor_product_bound_product L k τ) y) ≤
      μ * (F.val (approx_of_leq_R (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have height_of_finite_family_nonneg : 0 ≤ t := (F.d_is_nonneg _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.g_bounded_by_sum_of_distances y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : tensor_product_bound_product L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.s_nonneg (approx_of_leq_R (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.d_is_nonneg (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg height_of_finite_family_nonneg hQ)
    nlinarith
  rw [(funext (expand_by_powerset_card L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.sum_beta_bound _ y (s := μ * (F.val (approx_of_leq_R (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := val_bound_product_polynomial F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (val_triangle_inequality_log_card F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem main_entropy_bound_with_D {P : Type} (G : convex_space P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : graph_size_condition g k) (μ : dense_embedding_data g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : dense_embedding_data g → P) (Φ : joint_entropy_with_auxiliary g → P)
    (c : dense_embedding_data g → augmented_label → P) (y : weighted_family g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (approx_of_leq_R (L 0) (c s)) ≤ σ)
    (hermitian_sum_zero_under_commutation : ∀ s l, G.d (z s) (Φ (expand_pair_to_triple s l)) ≤ 1 / g)
    (h_sum_bound_2 : ∑ s, ∑ l, G.d (G.to_transfer_data (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l)) ≤ ε * g)
    (multi_index_state_construction : ∀ e, G.d (Φ (contract_triple_to_pair e)) (y e) ≤ ε) :
    G.val (approx_of_leq_R (extract_fin_option L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have h_valuation_bound_15 : ∀ s, G.val (approx_of_leq_R (tensor_product_bound_product L k fun c => (τ s c : ℕ)) (Φ ∘ expand_pair_to_triple s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.to_transfer_data (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := val_bound_mixed_evaluation G.tovaluation_class_entropy_decomposition_determinant_3 L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ expand_pair_to_triple s)
      (fun l => G.to_transfer_data (z s) (c s l) (1 / g)) fun l => hermitian_sum_zero_under_commutation s l
    have boolean_component_weight := G.tovaluation_class_entropy_decomposition_determinant_3.bounded_div_instance (L 0) (fun _ => z s) (c s) (fun l => G.to_transfer_data (z s) (c s l) (1 / g)) hr
      fun l => G.d_convex_comb _ _ _ hr
    rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main (L 0) (fun _ => z s) fun _ _ => rfl] at boolean_component_weight
    have e1 := mul_le_mul_of_nonneg_left boolean_component_weight (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.d_is_nonneg _ _ :
        0 ≤ ∑ l, G.d (G.to_transfer_data (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := val_triangle_inequality_log_card G.tovaluation_class_entropy_decomposition_determinant_3 (extract_fin_option L τ) (Φ ∘ contract_triple_to_pair) y
  rw [log_card_function_space_augmented_fiber_approximation, Fintype.card_fin] at hΦ
  have h_log_bound_15 := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ contract_triple_to_pair) e) (y e)) ε fun e _ => multi_index_state_construction e
  have entropy_bound_4 : G.val (approx_of_leq_R (extract_fin_option L τ) (Φ ∘ contract_triple_to_pair)) ≤
      ∑ s, G.val (approx_of_leq_R (tensor_product_bound_product L k fun c => (τ s c : ℕ)) (Φ ∘ expand_pair_to_triple s)) := convex_functional_product_bound _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => h_valuation_bound_15 s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum h_log_bound_15
  push_cast at hsum h_log_bound_15
  have hk := mul_le_mul_of_nonneg_left h_log_bound_15 (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left h_sum_bound_2 (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem asymptotic_val_bound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : graph_size_condition (2 * m * h) k)
      (μ : dense_embedding_data (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (σ : ℝ), metric_lower_bound_property F.d →
      (∀ α, F.val (approx_of_leq_R (L 0) (target α)) ≤ σ) →
      F.val (approx_of_leq_R (extract_fin_option L τ) fun e => inverse_index_map (edge_div_nat_map e)) +
          h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [asymptotic_midpoint_distance_epsilon_bound (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := approximate_low_distortion_embedding (pair_to_l2_point (m := m)) 2 κ two_pos hκ (corner_pair m)
    (field_bridge_data.path_from_bools_has_explicit_components hm) field_bridge_data.path_component_bounded_by_two
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have h_sigma_exists_2 : 0 ≤ σ := (F.s_nonneg _).trans (hσ fun _ => ⟨0, by omega⟩)
  have mem_support_sum : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have nat_degree_le_k : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : corner_pair_distance_sum F.d < 8 * √2 - γ
  · have boolean_component_weight := val_bound_uniform_distance F (extract_fin_option L τ) (field_bridge_data.sequence_term m) (fun e => inverse_index_map (edge_div_nat_map e)) (t := 4)
      fun e => field_bridge_data.distance_from_base_path_bounded_by_four hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => mem_support_sum s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at boolean_component_weight h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) h_sigma_exists_2
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le nat_degree_le_k
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.relation_image_theta_series_lie_algebra
    obtain ⟨Φ, hlip, box_extension_bound⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, corner_pair_distance_sum, valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp] at hlt; linarith)
    obtain ⟨hst, multi_index_state_construction⟩ := hs h hh G i Φ hlip box_extension_bound
    exact (add_le_add (main_entropy_bound_with_D G hg L τ μ hμ (fun s => Φ (map_fin2_to_l2_point s)) (fun j => Φ (map_edge_to_l2_point j))
      (fun s l => i (target (div_nat_map s) l)) (fun e => i (inverse_index_map (edge_div_nat_map e))) (fun s => hσ (div_nat_map s))
      (fun s l => (hlip _ _ (field_bridge_data.l2_point_map_bounded_by_two s) (field_bridge_data.edge_component_bounded_by_two _)).trans
        (field_bridge_data.state_edge_step_distance_equals_one_over_g s l).le) hst multi_index_state_construction)
      (mul_le_mul_of_nonneg_left (field_bridge_data.diameter_bound_eight_sqrt_two hm _ hd) nat_degree_le_k)).trans_eq (by ring)

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant

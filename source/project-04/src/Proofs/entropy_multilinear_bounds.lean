module

public import Proofs.bidegree_sum_approximation
public import Proofs.multi_step_distance_bound
public import Proofs.approximate_embedding
public import Proofs.filter_extension_approximation
import Proofs.smooth_curve_grid_embedding

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem entropy_subadditivity_bound_weierstrass_curve_lattice_embedding {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : valuation_class_entropy_decomposition_determinant_2 P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (mk_valuation_data_entropy_decomposition_determinant T y') ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.multi_move_bound T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem entropy_uniform_bound {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : valuation_class_entropy_decomposition_determinant_2 P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (mk_valuation_data_entropy_decomposition_determinant T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := entropy_subadditivity_bound_weierstrass_curve_lattice_embedding F T (fun _ => z) y
  rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_cardinality_of_function_type (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem multilinear_entropy_bound {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) (L : Fin 3 → (augmented_label → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : augmented_label → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : augmented_label → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * lower_step_map L k τ M x) ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fun x : augmented_label → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * lower_step_map L k τ M x) y) ≤
      #M * F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (augmented_label → {i // i ∉ M} → Q) → ℚ := fun u => lower_step_map L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : approximation_data_structure_inner_product_convergence (fun x : augmented_label → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * lower_step_map L k τ M x)
      (add_params (indexed_mul (X := fun (_ : M) (_ : augmented_label) => Q) fun _ => L 0) R) :=
    approximation_data_structure_inner_product_convergence.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, agreement_off_support_implies_equal L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.project_2 hres y).trans ((F.entropy_subadditive _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.indexed_mul _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (entropy_uniform_bound F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_cardinality_of_function_type, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [augmented_label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem multilinear_entropy_bound_with_selection {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) (L : Fin 3 → (augmented_label → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : augmented_label → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (conv_finset_prod_bound L k τ) y) ≤ μ * (F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have height_of_finite_family_nonneg : 0 ≤ t := (F.d_nonneg_cone_color_count ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.g_le_sum_d y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : conv_finset_prod_bound L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : augmented_label → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * lower_step_map L k τ M x := funext fun x => by
    rw [symmetric_function_partial_sum L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : conv_finset_prod_bound L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.d_nonneg_cone_color_count ..
    have fatou_component := F.nonneg_s (mk_valuation_data_entropy_decomposition_determinant (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.max_coeff_sum_le _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := multilinear_entropy_bound F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (entropy_subadditivity_bound_weierstrass_curve_lattice_embedding F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem multi_source_entropy_bound {P : Type} (G : convex_space P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (augmented_label → Q) → ℚ)
    (τ : full_structural_bundle_height_bound_conjectures_3 g k) (μ : transcendence_data_transcendence_height_bounds_2 g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : transcendence_data_transcendence_height_bounds_2 g → P) (Φ : joint_entropy_with_auxiliary g → P)
    (c : transcendence_data_transcendence_height_bounds_2 g → augmented_label → P) (y : weighted_family g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (mk_valuation_data_entropy_decomposition_determinant (L 0) (c s)) ≤ σ)
    (hermitian_sum_zero_under_commutation : ∀ s l, G.d (z s) (Φ (expand_pair_to_triple s l)) ≤ 1 / g)
    (h_sum_bound_2 : ∑ s, ∑ l, G.d (G.property_transfer_to_module (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l)) ≤ ε * g)
    (multi_index_state_construction : ∀ e, G.d (Φ (contract_triple_to_pair e)) (y e) ≤ ε) :
    G.val (mk_valuation_data_entropy_decomposition_determinant (transport_object L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (mk_valuation_data_entropy_decomposition_determinant (L 0) fun l => G.property_transfer_to_module (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.log_level_div (L 0) (fun _ => z s) (c s) _ hr fun l => G.d_convex_comb (z s) (c s l) _ hr
    rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have h_valuation_bound_19 : ∀ s, G.val (mk_valuation_data_entropy_decomposition_determinant (conv_finset_prod_bound L k fun c => τ s c) (Φ ∘ expand_pair_to_triple s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.property_transfer_to_module (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l)) := fun s => by
    have h := multilinear_entropy_bound_with_selection G.tovaluation_class_entropy_decomposition_determinant_2 L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ expand_pair_to_triple s)
      (fun l => G.property_transfer_to_module (z s) (c s l) (1 / g)) (hermitian_sum_zero_under_commutation s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.d_nonneg_cone_color_count (G.property_transfer_to_module (z s) (c s l) (1 / g)) (Φ (expand_pair_to_triple s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have h_subadditivity_bound := (convex_bound_integral G.tovaluation_class_entropy_decomposition_determinant_2 _ Φ).trans (sum_le_sum fun s _ => h_valuation_bound_19 s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at h_subadditivity_bound
  have h_log_bound_10 : ∑ e, G.d (Φ (contract_triple_to_pair e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => multi_index_state_construction e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have homogeneous_component_preserved_under_move := entropy_subadditivity_bound_weierstrass_curve_lattice_embedding G.tovaluation_class_entropy_decomposition_determinant_2 (transport_object L τ) (Φ ∘ contract_triple_to_pair) y
  rw [log_cardinality_of_function_type, Fintype.card_fin] at homogeneous_component_preserved_under_move
  have h_int_approx_bound : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_sum_bound_2 h_int_approx_bound
  have h2 := mul_le_mul_of_nonneg_left h_log_bound_10 h_int_approx_bound
  unfold transport_object at homogeneous_component_preserved_under_move ⊢
  simp only [Function.comp] at homogeneous_component_preserved_under_move h_subadditivity_bound
  linarith

theorem asymptotic_entropy_bound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : full_structural_bundle_height_bound_conjectures_3 (2 * m * h) k)
      (μ : transcendence_data_transcendence_height_bounds_2 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) (σ : ℝ), metric_lower_bound_property F.d →
      (∀ α, F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) (target α)) ≤ σ) →
      F.val (mk_valuation_data_entropy_decomposition_determinant (transport_object L τ) fun e => inverse_index_map (edge_div_nat_map e)) + h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [asymptotic_distance_bound_weierstrass_curve_lattice_embedding (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, h_sum_bound_2⟩ hm
  obtain ⟨γ, hγ, h_gamma_exists⟩ :=
    approximate_embedding_existence pair_to_l2_point 2 κ two_pos hκ (corner_pair m) (field_valuation_submodule.embedding_pair_valuation_explicit hm) field_valuation_submodule.path_point_coordinate_bounded_by_two
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : corner_pair_distance_sum F.d < 8 * √2 - γ
  ·
    have entropy_uniform_bound_2 := entropy_uniform_bound F (transport_object L τ) (field_valuation_submodule.sequence_term m) (fun e => inverse_index_map (edge_div_nat_map e))
      fun _ => field_valuation_submodule.center_to_point_bounded hm hd _
    rw [log_cardinality_of_function_type] at entropy_uniform_bound_2
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at entropy_uniform_bound_2
    have h_sigma_exists_2 : 0 ≤ σ := (F.nonneg_s _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at entropy_uniform_bound_2
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.metric_extension_exists
    simp only [corner_pair_distance_sum, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, not_lt] at hdiag
    obtain ⟨Φ, hlip, box_extension_bound⟩ := h_gamma_exists G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := h_sum_bound_2 h hh G ι Φ hlip box_extension_bound
    have complex_sign_to_zmod2 := multi_source_entropy_bound G hg L τ μ hμ (fun s => Φ (map_fin2_to_l2_point s)) (fun e => Φ (map_edge_to_l2_point e))
      (fun s l => ι (target (stab_sup_pi s) l)) (fun e => ι (inverse_index_map (edge_div_nat_map e))) (fun s => hσ (stab_sup_pi s))
      (fun s l => (hlip _ _ (field_valuation_submodule.map_to_l2_point_abs_bound_instance s) (field_valuation_submodule.map_edge_to_l2_point_abs_bound_instance _)).trans_eq (field_valuation_submodule.grid_edge_distance_eq_one_over_g s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (field_valuation_submodule.diameter_bound_8sqrt2 hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add complex_sign_to_zmod2 h1).trans_eq ?_
    ring

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant

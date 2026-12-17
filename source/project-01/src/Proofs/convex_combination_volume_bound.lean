module

public import Proofs.convex_combination_fiber
public import Proofs.equiv_transfer_product
public import Proofs.geodesic_delta_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : mesh_data B} {ε γ₀ G : ℝ} {R : Set grid_pair}
  (F : Flat) (hD : D.good_basis_data ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

def extend_y_to_sum_type (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, pos_values_in_set hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.a1_2 j), pos_values_in_set hR _⟩) fun j => ⟨D.coeff_bounded_by_X_pow j, indexed_values_in_set hD hc hR j⟩))

theorem extend_y_val_composition (y : V → R) : Subtype.val ∘ extend_y_to_sum_type hD hc hR y = D.mesh_data_sum_elimination (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_bound_with_convex_combination (hG : 0 < G) (ψ : entropy_function_axioms (R ⊕ D.J) B G) {F' : valuation_class_entropy_decomposition_determinant_2 (R ⊕ D.J)} (hF' : ψ.entropy_compatibility F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.reindex_T .inl).I b fun h : {h // extended_node_to_base D h = b} => lift_time_to_R_def hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // extended_node_to_base D h = b} => Sum.map (extend_y_to_sum_type hD hc hR y) id (embed_extended_into_augmented D h)) +
        ∑ j, F'.d (.inr j) (.inl (lift_time_to_R_def hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.info_change_bound hG hF' b
    (fun h : {h // extended_node_to_base D h = b} => Sum.map (extend_y_to_sum_type hD hc hR y) id (embed_extended_into_augmented D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (extended_node_to_base D) fun h =>
    F'.d (Sum.map (extend_y_to_sum_type hD hc hR y) id (embed_extended_into_augmented D h)) (.inl (lift_time_to_R_def hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.d_self_eq_zero _

include hD in
theorem weighted_sum_bound_augmented_fiber_approximation (t : D.J → Set.Icc (0 : ℝ) 1) : cost_difference_function D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.edge_node]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation : Type} {Dc : D.J → Type} [Fintype bounded_mv_polynomial_norm] [Nonempty bounded_mv_polynomial_norm] [Fintype data_structure_height_bounds_and_theta_series_approximation] [Nonempty data_structure_height_bounds_and_theta_series_approximation]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem existence_of_convex_combination_bound (hG : 0 < G) {T : smooth_nonvanishing_theta_structure B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (is_homogeneous_5 : Real.log (Fintype.card bounded_mv_polynomial_norm) = lam) (hM : Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.edge_length j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (rho_edge_bound : ∀ j, ρ + lam * (D.edge_length j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : entropy_function_axioms (R ⊕ D.J) B G) (hψ : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, mean_width (D.node_image b) + M * ∑ j, D.edge_length j +
        ((ψ.reindex_T .inl).val T y + lam * ∑ b, defect_at_b hD hc hR (ψ.reindex_T .inl) t b) - κ * cost_difference_function D (fun j => t j) -
        ρ * ∑ j, (D.edge_length j + lam) ≤ ψ.val (blowup_sequence_term D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc T) (Sum.map (extend_y_to_sum_type hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_optimal_potential hG
  have h_lam_nonneg : 0 ≤ lam := is_homogeneous_5 ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : grid_pair) q := fun p q => by
    have complex_sign_to_zmod2 : F'.reindex_T Sum.inl = F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T Subtype.val :=
      valuation_class_entropy_decomposition_determinant_2.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← valuation_class_entropy_decomposition_determinant_2.map_d_valuation, complex_sign_to_zmod2, valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2]
  have h_lift_preserves_pair : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.edge_length j + t * ((lam - κ) * D.γ j) - (ρ * D.edge_length j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (lift_time_to_R_def hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (extend_y_to_sum_type hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (extend_y_to_sum_type hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine geodesic_point_bound F' _ _ _ (fun t => .inl (lift_time_to_R_def hD hc hR (fun _ => t) (.inr j))) (hD.second_component_nonempty j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg_2 j)) hρ.le h_lam_nonneg (rho_edge_bound j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using h_lift_preserves_pair
  refine ⟨t, le_trans ?_ (entropy_inequality_bound D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_bound_with_convex_combination hD hc hR hG ψ hF' y t) h_lam_nonneg
  have h3 := mul_le_mul_of_nonneg_left (weighted_sum_bound_augmented_fiber_approximation hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.edge_length j + t j * ((lam - κ) * D.γ j) - (ρ * D.edge_length j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (lift_time_to_R_def hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.edge_length j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.edge_length j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (lift_time_to_R_def hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show lift_time_to_R_def hD hc hR (fun _ => t j) (.inr j) = lift_time_to_R_def hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.reindex_T .inl).val T y = ψ.val T fun v => Sum.map (extend_y_to_sum_type hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [defect_at_b, cost_difference_function, sum_sub_distrib] at h3 ⊢
  rw [is_homogeneous_5, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem existence_of_positive_integers_with_log_bounds (hD : D.good_basis_data ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.edge_length j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.edge_length j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.edge_length j := by
  have nonvanishing_log_representation := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => nonvanishing_log_representation.eventually_ge_atTop (ρ + lam * (D.edge_length j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, exponential_inverse_for_level_two⟩ := ((eventually_gt_atTop 0).and (h1.and (log_approximation_near_integer hρ))).exists
  choose d hd using fun j => exponential_inverse_for_level_two ((lam - κ) * D.γ j / D.edge_length j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg_2 j)) (hD.second_component_nonempty j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section main_construction_lemma
variable {n : ℕ} (u : B → (Fin n → Z × bounded_mv_polynomial_norm) → Fin n → W) (θ : B → (Fin n → Z × bounded_mv_polynomial_norm) → ℚ)
  (φ : D.J → (∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) → ℚ) (x₀ : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p)

private theorem log_cardinality_of_function_type (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_of_volume_terms : ∑ b, (product_structure_construction u θ φ x₀).entropy_weight b =
    n * (Real.log (Fintype.card bounded_mv_polynomial_norm) * ∑ b, mean_width (D.node_image b) + Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) * ∑ j, D.edge_length j) := by
  have h1 : Real.log (Fintype.card (product_structure_construction u θ φ x₀).bounded_mv_polynomial_norm) = n * Real.log (Fintype.card bounded_mv_polynomial_norm) := log_cardinality_of_function_type ..
  have h2 : Real.log (Fintype.card (product_structure_construction u θ φ x₀).data_structure_height_bounds_and_theta_series_approximation) = n * Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) := log_cardinality_of_function_type ..
  simp only [data_structure_indexed_norm_entropy_fiber.entropy_weight, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem lower_bound_on_coordinate (hD : D.good_basis_data ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) + (Real.log (Fintype.card bounded_mv_polynomial_norm) - κ) * D.γ j / D.edge_length j) (i : D.C) :
    κ * n * D.cell_weight i ≤ (product_structure_construction u θ φ x₀).defect_quantity i := by
  have h1 : Real.log (Fintype.card (product_structure_construction u θ φ x₀).bounded_mv_polynomial_norm) = n * Real.log (Fintype.card bounded_mv_polynomial_norm) := log_cardinality_of_function_type ..
  have h2 : Real.log (Fintype.card (product_structure_construction u θ φ x₀).data_structure_height_bounds_and_theta_series_approximation) = n * Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) := log_cardinality_of_function_type ..
  have h3 : ∀ j, Real.log (Fintype.card ((product_structure_construction u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_cardinality_of_function_type ..
  simp only [data_structure_indexed_norm_entropy_fiber.defect_quantity, h1, h2, h3, mesh_data.cell_weight, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.second_component_nonempty j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.second_component_nonempty j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end main_construction_lemma

theorem flat_bound_via_lifting (y : V → grid_pair) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → convex_hull_of_map y) :
    F.g (Subtype.val ∘ y') ≤ Flat.eval_subst_valuation y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => h.elim u, zero_div]
    exact nonneg_indexed_norm_entropy_fiber_2 y
  · exact (F.g_bounded_by_schmidt_subspace_bound _).trans (convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun v => (y' v).2)

theorem main_existence_theorem_augmented_fiber_approximation_2 {T : smooth_nonvanishing_theta_structure B Z W V X} {y : V → grid_pair} (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y) (hD : D.good_basis_data ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y)),
      good_sequence_properties F (fun b => convexHull ℝ (D.modified_node_set (fun j => t j) b)) ψ →
        e₀ + κ * cost_difference_function D (fun j => t j) ≤ ψ.val T (mem_convex_hull_of_map y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : data_structure_indexed_norm_entropy_fiber D (Fin n → Z) (Fin n → W), t.conditional_sum_over_fiber (T.power_sum_product_bound n) ≠ 0 ∧ (∀ i, κ * n * D.cell_weight i ≤ t.defect_quantity i) ∧
      ∑ b, t.entropy_weight b + n * (e₀ - ε') ≤ F.val (approx_of_leq_R (t.conditional_sum_over_fiber (T.power_sum_product_bound n)) (D.mesh_data_sum_elimination y)) := by
  have hc : Convex ℝ (convex_hull_of_map y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((length_range_invariant y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (length_constant_map_zero 0))
  obtain ⟨l₀, hl₀⟩ := finsupp_agree_on_finset F hD hc hR hγ hy T (mem_convex_hull_of_map y) hκ (by positivity : 0 < ε' / 3) h
  have nonvanishing_log_representation := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, h_last_bound_2, l_ne_one, path_extension_with_constraints⟩ :=
    ((eventually_gt_atTop 0).and ((nonvanishing_log_representation.eventually_ge_atTop κ).and (nonvanishing_log_representation.eventually_ge_atTop l₀))).exists
  replace l_ne_one : κ ≤ Real.log l := l_ne_one
  replace path_extension_with_constraints : l₀ ≤ Real.log l := path_extension_with_constraints
  have hsum : 0 ≤ ∑ j, (D.edge_length j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.second_component_nonempty j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, h_rho_bound_4⟩ : ∃ ρ > 0, ρ * ∑ j, (D.edge_length j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.edge_length j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := existence_of_positive_integers_with_log_bounds hD l_ne_one hρ
  have : NeZero l := ⟨h_last_bound_2.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := existence_bounded_character F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val hy (flat_bound_via_lifting F y) (mem_convex_hull_of_map y v₀)
    (tensor_op_nonzero_augmented_fiber_approximation_3 D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (extend_y_to_sum_type hD hc hR (mem_convex_hull_of_map y)) id)
    (Real.log l * ∑ b, mean_width (D.node_image b) + Real.log m * ∑ j, D.edge_length j + (e₀ - ε')) fun n u θ φ hn hφ kernel_nonzero => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 kernel_nonzero
      have heq := evaluation_compatibility_under_map_augmented_fiber_approximation T (extend_y_to_sum_type hD hc hR (mem_convex_hull_of_map y)) u θ hφ x₀
      have hact : (product_structure_construction u θ φ x₀).conditional_sum_over_fiber (T.power_sum_product_bound n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (lower_bound_on_coordinate u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.tovaluation_class_entropy_decomposition_determinant_2.entropy_factor_bound Sum.inl _ _ (fun _ _ => 1) (identity_witness_for_product u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [sum_of_volume_terms, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have intertwining_structured_decomposition_partition_3 := extend_y_val_composition hD hc hR (mem_convex_hull_of_map y)
      exact (congrArg (fun p => F.val (approx_of_leq_R _ p)) intertwining_structured_decomposition_partition_3).trans_le h1.le
  obtain ⟨t, ht⟩ := existence_of_convex_combination_bound F hD hc hR (bounded_mv_polynomial_norm := Fin l) (data_structure_height_bounds_and_theta_series_approximation := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (mem_convex_hull_of_map y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) l_ne_one hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.reindex_T Sum.inl).entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_2 Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right path_extension_with_constraints (sum_nonneg fun b (_ : b ∈ univ) => local_height_nonneg_local_height_difference F hD hc hR hγ hψ' t b)
  linarith

theorem shift_compose (T : smooth_nonvanishing_theta_structure B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.power_sum_product_bound q).power_sum_product_bound n z w x = T.power_sum_product_bound (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [smooth_nonvanishing_theta_structure.power_sum_product_bound]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem nonzero_iterate_ne_zero {T : smooth_nonvanishing_theta_structure B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.power_sum_product_bound n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => tensor_power_nonzero_in_good_family hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation

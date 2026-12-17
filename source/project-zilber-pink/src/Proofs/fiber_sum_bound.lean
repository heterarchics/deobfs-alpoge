module

public import Proofs.diagonal_convex_combination
public import Proofs.fiber_lift_construction
public import Proofs.geodesic_cost_inequality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : mesh_data B} {ε γ₀ G : ℝ} {R : Set grid_pair}
  (F : Flat) (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.node_image b ⊆ R)

def extend_y_to_sum_type (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, pos_in_R hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.a1_2 j), pos_in_R hR _⟩) fun j => ⟨D.single_element_monomial j, weight_in_R hD hc hR j⟩))

theorem extend_y_val_composition (y : V → R) : Subtype.val ∘ extend_y_to_sum_type hD hc hR y = D.mesh_data_sum_elimination (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem fiber_sum_bound_augmented_fiber_approximation (hG : 0 < G) (ψ : entropy_function_axioms (R ⊕ D.J) B G) {F' : valuation_class_entropy_decomposition_determinant_3 (R ⊕ D.J)}
    (hF' : ψ.entropy_compatibility F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.preimage_2 .inl).I b fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // extended_node_to_base D h = b} => Sum.map (extend_y_to_sum_type hD hc hR y) id (embed_extended_into_augmented D h)) +
        ∑ j, F'.d (.inr j) (.inl (restricted_convex_comb_in_R hD hc hR t (.inr j))) := by
  let f : extended_node_type D → R ⊕ D.J := fun h => Sum.map (extend_y_to_sum_type hD hc hR y) id (embed_extended_into_augmented D h)
  let g : extended_node_type D → R ⊕ D.J := fun h => .inl (restricted_convex_comb_in_R hD hc hR t h)
  have key : ∀ b, ((ψ.preimage_2 .inl).I b fun h : {h // extended_node_to_base D h = b} => restricted_convex_comb_in_R hD hc hR t h) ≤
      (ψ.I b fun h : {h // extended_node_to_base D h = b} => f h) + ∑ h : {h // extended_node_to_base D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.psi_I_lipschitz hG hF' b (fun h : {h // extended_node_to_base D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (extended_node_to_base D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, embed_extended_into_augmented, extend_y_to_sum_type, restricted_convex_comb_in_R, fiber_weight_sum, valuation_class_entropy_decomposition_determinant_3.distance_self_zero_cone_color_count]

include hD in
theorem weighted_sum_upper_bound_augmented_fiber_approximation (t : D.J → Set.Icc (0 : ℝ) 1) :
    local_height_defect D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [local_height_defect, ← Finset.sum_fiberwise univ D.edge_node fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {good_structure_bundle data_structure_height_bounds_and_theta_series_approximation : Type} {Dc : D.J → Type} [Fintype good_structure_bundle] [Nonempty good_structure_bundle] [Fintype data_structure_height_bounds_and_theta_series_approximation] [Nonempty data_structure_height_bounds_and_theta_series_approximation]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem main_existence_theorem_augmented_fiber_approximation_3 (hG : 0 < G) {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (is_homogeneous_2 : Real.log (Fintype.card good_structure_bundle) = lam) (hM : Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.level_bound j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (rho_edge_bound : ∀ j, ρ + lam * (D.level_bound j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : entropy_function_axioms (R ⊕ D.J) B G) (hψ : ψ.entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, mean_width (D.node_image b) + M * ∑ j, D.level_bound j +
        ((ψ.preimage_2 .inl).val T y + lam * ∑ b, defect_at_b hD hc hR (ψ.preimage_2 .inl) t b) -
        κ * local_height_defect D (fun j => t j) -
        ρ * ∑ j, (D.level_bound j + lam) ≤ ψ.val (tensor_decomposition_map D good_structure_bundle data_structure_height_bounds_and_theta_series_approximation Dc T) (Sum.map (extend_y_to_sum_type hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_optimal_potential hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : grid_pair) q := fun p q => by
    rw [← valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp F' Sum.inl p q, show F'.preimage_2 Sum.inl = F.preimage_2 Subtype.val from
      valuation_class_entropy_decomposition_determinant_3.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3]
  have hl : 0 ≤ lam := by rw [← is_homogeneous_2]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => pair_sum_bound F' (.inl (extend_y_to_sum_type hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (extend_y_to_sum_type hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.edge_point j s, hc.lineMap_mem (pos_in_R hR _) (weight_in_R hD hc hR j) s.2⟩)
    (hD.second_component_nonempty j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg_2 j)) hρ.le hl (rho_edge_bound j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := tensor_val_entropy_inequality D good_structure_bundle data_structure_height_bounds_and_theta_series_approximation Dc hG ψ hF' h0 (Sum.map (extend_y_to_sum_type hD hc hR y) id)
  have homogeneous_component_preserved_under_move := fiber_sum_bound_augmented_fiber_approximation hD hc hR hG ψ hF' y t
  have h_ih_result_6 := mul_le_mul_of_nonneg_left (weighted_sum_upper_bound_augmented_fiber_approximation hD t) (sub_nonneg.2 hκ)
  rw [is_homogeneous_2, hM] at hobj
  simp only [defect_at_b, local_height_defect, restricted_convex_comb_in_R, fiber_weight_sum, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj homogeneous_component_preserved_under_move h_ih_result_6 ⊢
  have e : (ψ.preimage_2 .inl).val T y = ψ.val T fun v => .inl (extend_y_to_sum_type hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left homogeneous_component_preserved_under_move hl]

theorem integer_cardinality_existence (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.level_bound j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.level_bound j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.level_bound j := by
  have nonvanishing_log_representation : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, exponential_inverse_for_level_two⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    nonvanishing_log_representation (ρ + lam * (D.level_bound j / (4 * ρ) + 1 / 2))).and (log_density_approximation hρ))).exists
  choose d hd using fun j => exponential_inverse_for_level_two ((lam - κ) * D.γ j / D.level_bound j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg_2 j)) (hD.second_component_nonempty j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section exists_assignment_with_strategy
variable {n : ℕ} (u : B → (Fin n → Z × good_structure_bundle) → Fin n → W) (θ : B → (Fin n → Z × good_structure_bundle) → ℚ)
  (φ : D.J → (∀ p, Fin n → augmented_fiber_type D good_structure_bundle data_structure_height_bounds_and_theta_series_approximation Dc X p) → ℚ) (x₀ : ∀ p, Fin n → augmented_fiber_type D good_structure_bundle data_structure_height_bounds_and_theta_series_approximation Dc X p)

private theorem log_card_function_space_augmented_fiber_approximation (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem fiber_cardinality_identity_augmented_fiber_approximation : ∑ b, (lift_data_to_product_indexed_structure u θ φ x₀).entropy_weight b =
    n * (Real.log (Fintype.card good_structure_bundle) * ∑ b, mean_width (D.node_image b) +
      Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) * ∑ j, D.level_bound j) := by
  have h : ∀ b, (lift_data_to_product_indexed_structure u θ φ x₀).entropy_weight b = n * (Real.log (Fintype.card good_structure_bundle) * mean_width (D.node_image b) +
      Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) * ∑ j with D.edge_node j = b, D.level_bound j) := fun b => by
    dsimp only [data_structure_indexed_norm_entropy_fiber.entropy_weight, lift_data_to_product_indexed_structure]
    rw [log_card_function_space_augmented_fiber_approximation, log_card_function_space_augmented_fiber_approximation]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem fiber_lower_bound (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) + (Real.log (Fintype.card good_structure_bundle) - κ) * D.γ j / D.level_bound j) (i : D.C) :
    κ * n * D.cell_weight i ≤ (lift_data_to_product_indexed_structure u θ φ x₀).defect_term_definition i := by
  dsimp only [data_structure_indexed_norm_entropy_fiber.defect_term_definition, lift_data_to_product_indexed_structure]
  rw [log_card_function_space_augmented_fiber_approximation, log_card_function_space_augmented_fiber_approximation, mesh_data.cell_weight, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_function_space_augmented_fiber_approximation]
  have hL := hD.second_component_nonempty j
  have h1 : D.level_bound j * Real.log (Fintype.card (Dc j)) ≤
      D.level_bound j * Real.log (Fintype.card data_structure_height_bounds_and_theta_series_approximation) + (Real.log (Fintype.card good_structure_bundle) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end exists_assignment_with_strategy

theorem g_bounded_by_measure (y : V → grid_pair) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → convex_hull_of_map y) :
    F.g (Subtype.val ∘ y') ≤ Flat.eval_subst_valuation y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => isEmptyElim u, zero_div]
    exact nonneg_indexed_norm_entropy_fiber_4 y
  · refine (F.g_le_flat_convexity_interpolation _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [eq_range, eq_range, ← convex_hull_eq hb]
    exact mono_indexed_norm_entropy_fiber_3 (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem main_lower_bound_theorem_augmented_fiber_approximation {T : compatible_family_truncated_gauge_approximation B Z W V X} {y : V → grid_pair} (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y)
    (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : entropy_function_axioms (convex_hull_of_map y) B (Flat.eval_subst_valuation y)),
      good_sequence_properties F (fun b => convexHull ℝ (D.modified_node_set (fun j => t j) b)) ψ →
        e₀ + κ * local_height_defect D (fun j => t j) ≤ ψ.val T (mem_convex_hull_of_map y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : data_structure_indexed_norm_entropy_fiber D (Fin n → Z) (Fin n → W), t.marginalize_to_index (T.nat_poly_bound_growth_bound_predicates n) ≠ 0 ∧
      (∀ i, κ * n * D.cell_weight i ≤ t.defect_term_definition i) ∧
      ∑ b, t.entropy_weight b + n * (e₀ - ε') ≤ F.val (approx_of_leq_R (t.marginalize_to_index (T.nat_poly_bound_growth_bound_predicates n)) (D.mesh_data_sum_elimination y)) := by
  have hc : Convex ℝ (convex_hull_of_map y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra kernel_nonzero
    rw [not_nonempty_iff] at kernel_nonzero
    have : Flat.eval_subst_valuation y = 0 := by simp [Flat.eval_subst_valuation]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    finsupp_agree_on_finset F hD hc hR hγ hy T (mem_convex_hull_of_map y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, h_last_bound_4, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨component_bound, h_log_lower_bound⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, has_retraction⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.level_bound j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := integer_cardinality_existence hD component_bound hρ
  have : Nonempty (Fin l) := ⟨⟨0, h_last_bound_4⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, complex_sign_to_zmod2⟩ := existence_of_bounded_character F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val hy
    (fun V' _ _ y' => g_bounded_by_measure F y V' y') (mem_convex_hull_of_map y v₀)
    (tensor_decomposition_nonzero_augmented_fiber_approximation_3 D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (extend_y_to_sum_type hD hc hR (mem_convex_hull_of_map y)) id)
    (Real.log l * ∑ b, mean_width (D.node_image b) + Real.log m * ∑ j, D.level_bound j + (e₀ - ε')) (by
      intro n u θ φ hn hφ kernel_nonzero
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 kernel_nonzero
      rw [funext (lift_data_evaluation_eq T (extend_y_to_sum_type hD hc hR (mem_convex_hull_of_map y)) u θ hφ x₀)] at kernel_nonzero ⊢
      refine ((F.factor_bound_entropy Sum.inl _ ((lift_data_to_product_indexed_structure u θ φ x₀).marginalize_to_index (T.nat_poly_bound_growth_bound_predicates n)) (fun _ _ => 1)
        (lift_data_projection_property u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (approx_of_leq_R _ p))
        (extend_y_val_composition hD hc hR (mem_convex_hull_of_map y)))).trans ((hcon n hn (lift_data_to_product_indexed_structure u θ φ x₀)
        (fun h => kernel_nonzero (by rw [h]; rfl)) fun i => fiber_lower_bound u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [fiber_cardinality_identity_augmented_fiber_approximation]
      simp only [Fintype.card_fin]
      ring)
  have ring_hom_ext_via_adic_hausdorff : (ψ.preimage_2 Sum.inl).entropy_compatibility F.tovaluation_class_entropy_decomposition_determinant_3 Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := main_existence_theorem_augmented_fiber_approximation_3 F hD hc hR hy h0 (mem_convex_hull_of_map y) (good_structure_bundle := Fin l) (data_structure_height_bounds_and_theta_series_approximation := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) component_bound hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.preimage_2 Sum.inl) ring_hom_ext_via_adic_hausdorff, mul_le_mul_of_nonneg_right h_log_lower_bound
    (sum_nonneg fun b (_ : b ∈ univ) => local_height_nonneg_local_height_difference F hD hc hR hγ ring_hom_ext_via_adic_hausdorff t b)]

theorem tensor_reindexing (T : compatible_family_truncated_gauge_approximation B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.nat_poly_bound_growth_bound_predicates q).nat_poly_bound_growth_bound_predicates n z w x = T.nat_poly_bound_growth_bound_predicates (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation

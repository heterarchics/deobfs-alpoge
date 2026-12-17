module

public import Proofs.good_family_nonvanishing

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y : V → euclidean_plane}
  (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y) {D : mesh_data B} {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include h0 hy hD

theorem convex_hull_energy_bound (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) (N n : ℕ) :
    bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 ((T.power_2 N).add_params (T.power_2 n)) y D.node D.pos
      ((N + n) * product_over_j F T y fun b => convexHull ℝ (D.node_image b)) fun b => mean_width (D.node_image b) := by
  have hP : admissible_family_condition (convex_hull_of_map y) fun b => convexHull ℝ (D.node_image b) := fun b =>
    ⟨(left_fiber_nonempty hD b).convexHull, (fiber_finite_tensor_power_convex_hull_bound D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, complex_sign_to_zmod2⟩ := existence_of_optimal_center F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.node_image (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.bound_implies_inequality F hy (mul_ne_zero_2 (tensor_power_nonzero_in_good_family h0 N) (tensor_power_nonzero_in_good_family h0 n)) (mem_convex_hull_of_map y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (tensor_power_nonzero_in_good_family h0 N) (tensor_power_nonzero_in_good_family h0 n), ψ.pow, ψ.pow, complex_sign_to_zmod2, ← add_mul] at h
  simpa only [diameter_convex_hull_eq (fiber_finite_tensor_power_convex_hull_bound D _).isBounded] using! h

theorem energy_convex_hull_inequality (hγ : 0 < γ₀) {K : B → Set euclidean_plane} (hK : admissible_family_condition (convex_hull_of_map y) K) (prod_ne_zero_3 : ∀ b, D.node_image b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (kappa_theta_bound : κ * ∑ b, mean_width (K b) ≤ θ)
    (hθ : ∀ K' : B → Set euclidean_plane, admissible_family_condition (convex_hull_of_map y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (mean_width (K b) - mean_width (K' b)) →
      product_over_j F T y K + θ ≤ product_over_j F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    product_over_j F T y K - κ * δ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤
      product_over_j F T y fun b => convexHull ℝ (D.modified_node_set t b) := by
  obtain ⟨hX, effective_field_structure_holds⟩ := convex_hull_preserves_covering hK (weighted_fiber_finite D t) (weighted_fiber_nonempty hD hγ t) fun b =>
    (weighted_fiber_in_convex_hull hD ht b).trans (convexHull_min (prod_ne_zero_3 b) (hK b).2.2.1)
  have h_ih_result_5 : ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤ ∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b))) :=
    sum_le_sum fun b _ => by
      rw [diameter_convex_hull_eq (weighted_fiber_finite D t b).isBounded]
      linarith [diameter_monotone (prod_ne_zero_3 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b)))) with hle | hle
  · have cubic_diophantine_bound_for_helper_fn : ∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b))) ≤ ∑ b, mean_width (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (diameter_nonneg_indexed_norm_entropy_fiber (hX b).2.1.isBounded)
    linarith [hθ _ hX effective_field_structure_holds hle, mul_le_mul_of_nonneg_left (h_ih_result_5.trans cubic_diophantine_bound_for_helper_fn) hκ, mul_nonneg hκ hδ]
  · linarith [optimal_value_antitone_in_cover F h0 hy hX hK effective_field_structure_holds, mul_le_mul_of_nonneg_left (h_ih_result_5.trans hle) hκ]

theorem main_energy_estimate_tensor_power_convex_hull_bound [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_kappa_exists_2 : Flat.eval_subst_valuation y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (T.weighted_sum_marginalize D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤ product_over_j F T y fun b => convexHull ℝ (D.modified_node_set t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (product_over_j F T y fun b => convexHull ℝ (D.node_image b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.eval_subst_valuation y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, h_t_bound, complex_sign_to_zmod2⟩ := flat_function_divisor_bound F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have h_n_inl : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have nonvanishing_log_representation : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_flat_inequality := flat_function_inequality_bound F hD (T.power_2 (q * r * m)) (T.power_2 n) (tensor_power_nonzero_in_good_family h0 n) y (flat_measure_monotone_under_projection hD hR) t hact
    (convex_hull_energy_bound F h0 hy hD hR _ n) fun i => le_trans (by
      rw [nonvanishing_log_representation, h_n_inl]
      have h1 := mul_le_mul_of_nonneg_left h_kappa_exists_2 quadratic_form_real_part_nonnegativity.le
      have h2 := mul_le_mul_of_nonneg_left (hD.h_cell_weight i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (h_t_bound i)
  have h_indicator_eval := (mul_le_mul_of_nonneg_left hs quadratic_form_real_part_nonnegativity.le).trans (flat_function_monotone_under_restriction F T D.node n _)
  have h_degree : Fintype.card D.C * (Flat.eval_subst_valuation y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [nonvanishing_log_representation, nonvanishing_log_representation, h_n_inl] at h_flat_inequality
  rw [h_n_inl] at complex_sign_to_zmod2
  refine le_of_mul_le_mul_left ?_ quadratic_form_real_part_nonnegativity
  linarith

omit hD in
theorem energy_surjective_lower_bound [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → euclidean_plane), Function.Surjective node →
      s + (∑ b, mean_width (node_preimage_positions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mk_valuation_data_entropy_decomposition_determinant (T.weighted_sum_marginalize node) (Sum.elim y pos))) : s ≤ product_over_j F T y fun _ => convex_hull_of_map y := by
  obtain ⟨K, hK, hE, hθ⟩ := measure_gap_implies_value_gap F h0 hy
  have morphism_evaluation_at_points := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ product_over_j F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, h_approx_4⟩ := compact_convex_discrete_approximation K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, h_coeff_vanishes_2⟩ : ∃ c > 0, c * γ₀ = Flat.eval_subst_valuation y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, h_siegel_exists, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, mean_width (K b)) / θ))
  have zero_character_bounded_denominator : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have kappa_theta_bound : c / q * ∑ b, mean_width (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' zero_character_bounded_denominator]
    exact (div_le_iff₀ h_siegel_exists).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, h_approx_9⟩ := exists_finite_convex_hull_approximation F h0 hy hK hε'
  obtain ⟨D, hD, h_weighted_bound_3⟩ := h_approx_4 S fun b => (hS b).2
  have hΦ := (optimal_value_antitone_in_cover F h0 hy
    (convex_hull_preserves_covering hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (convex_hull_preserves_covering hK (fiber_finite_tensor_power_convex_hull_bound D) (left_fiber_nonempty hD) fun b => (h_weighted_bound_3 b).2).1
    fun b => convexHull_mono (h_weighted_bound_3 b).1).trans h_approx_9
  have h_flat_inequality := main_energy_estimate_tensor_power_convex_hull_bound F h0 hy hD hγ (fun b => (h_weighted_bound_3 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 zero_character_bounded_denominator)
    (div_pos hc zero_character_bounded_denominator).le (by rw [div_mul_cancel₀ c zero_character_bounded_denominator.ne', h_coeff_vanishes_2]; linarith) (h D.A D.node D.pos hD.surjective_cover)
    (energy_convex_hull_inequality F h0 hy hD hγ hK (fun b => (h_weighted_bound_3 b).2) (div_pos hε hc).le (div_pos hc zero_character_bounded_denominator).le kappa_theta_bound hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound

module

public import Proofs.good_family_nonvanishing
import Proofs.tree_weight_pushforward_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : compatible_family_truncated_gauge_approximation B Z W V X} {y : V → grid_pair}
  (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y) {D : mesh_data B} {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include h0 hy hD

theorem convex_hull_bound_with_T (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) (N n : ℕ) :
    bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 ((T.nat_poly_bound_growth_bound_predicates N).proj_second_component (T.nat_poly_bound_growth_bound_predicates n)) y D.node D.pos
      ((N + n) * epsilon_lift F T y fun b => convexHull ℝ (D.node_image b)) fun b => mean_width (D.node_image b) := by
  have hB : admissible_family_condition (convex_hull_of_map y) fun b => convexHull ℝ (D.node_image b) := fun b =>
    ⟨(left_predicate_nonempty hD b).convexHull, (fiber_finite_tensor_power_convex_hull_bound D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, boolean_component_weight⟩ := chain_has_minimum F h0 hy hB
  have hN := convex_approximation_information_bounds.tensor_power_nonzero h0 N
  have hn := convex_approximation_information_bounds.tensor_power_nonzero h0 n
  have := good_sequence_properties.admissible_implies_bound F hy hψ (mul_ne_zero_2 hN hn) (mem_convex_hull_of_map y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, boolean_component_weight, ← add_mul, convex_hull_eq (fiber_finite_tensor_power_convex_hull_bound D _).isBounded] at this
  exact this

theorem convex_hull_interpolation_bound (hγ : 0 < γ₀) {K : B → Set grid_pair} (hK : admissible_family_condition (convex_hull_of_map y) K)
    (prod_ne_zero_2 : ∀ b, D.node_image b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (kappa_theta_bound : κ * ∑ b, mean_width (K b) ≤ θ)
    (hθ : ∀ K' : B → Set grid_pair, admissible_family_condition (convex_hull_of_map y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (mean_width (K b) - mean_width (K' b)) →
      epsilon_lift F T y K + θ ≤ epsilon_lift F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    epsilon_lift F T y K - κ * δ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤
      epsilon_lift F T y fun b => convexHull ℝ (D.modified_node_set t b) := by
  obtain ⟨hK', hsub⟩ := convex_hull_preserves_covering hK (weighted_fiber_finite D t) (weighted_fiber_nonempty hD hγ t) fun b =>
    (weighted_fiber_in_convex_hull hD ht b).trans (convexHull_min (prod_ne_zero_2 b) (hK b).2.2.1)
  have hd : ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤
      ∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b))) :=
    sum_le_sum fun b _ => by
      rw [convex_hull_eq (weighted_fiber_finite D t b).isBounded]
      linarith [mono_indexed_norm_entropy_fiber_3 (prod_ne_zero_2 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b)))
  · have h1 : ∑ b, (mean_width (K b) - mean_width (convexHull ℝ (D.modified_node_set t b))) ≤ ∑ b, mean_width (K b) :=
      sum_le_sum fun b _ => by linarith [nonneg_indexed_norm_entropy_fiber_3 (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [optimum_anti_monotone F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem main_quantitative_bound [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_kappa_exists : Flat.eval_subst_valuation y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W) ≤
      F.val (approx_of_leq_R (T.weighted_sum_marginalize D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤
        epsilon_lift F T y fun b => convexHull ℝ (D.modified_node_set t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (epsilon_lift F T y fun b => convexHull ℝ (D.node_image b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.eval_subst_valuation y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, group_action_jet_smoothness, complex_sign_to_zmod2⟩ :=
    existence_of_nonzero_t_with_convex_hull_bound F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have h_flat_inequality := flat_height_bound_with_transform F hD (T.nat_poly_bound_growth_bound_predicates (q * r * m)) (T.nat_poly_bound_growth_bound_predicates (r * m)) (convex_approximation_information_bounds.tensor_power_nonzero h0 _) y
    (flat_measure_monotone_under_projection hD hR) t hact (convex_hull_bound_with_T F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (h_kappa_exists.trans (mul_le_mul_of_nonneg_left (hD.h_cell_weight i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := group_action_jet_smoothness i
      rw [hc]
      push_cast at *
      linarith
  have := flat_function_monotone_under_restriction F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at h_flat_inequality
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem entropy_bound_from_fiberwise_inequality [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → grid_pair),
      Function.Surjective node →
      s + (∑ b, mean_width (node_preimage_positions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (approx_of_leq_R (T.weighted_sum_marginalize node) (Sum.elim y pos))) : s ≤ epsilon_lift F T y fun _ => convex_hull_of_map y := by
  obtain ⟨K, hK, contrapositive_vanishing_witt_vector, exists_orthogonal_nilpotent_element⟩ := exists_strictly_optimal_cover F h0 hy
  rw [← contrapositive_vanishing_witt_vector]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := exists_gamma_zero_decomposition K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.eval_subst_valuation y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, h_bounded_alg_dep⟩ := exists_orthogonal_nilpotent_element (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, mean_width (K b) := sum_nonneg fun b _ => nonneg_indexed_norm_entropy_fiber_3 (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, mean_width (K b)) / θ)
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, h_weighted_homog_sum⟩ := exists_finite_finset_approximation F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, h_weighted_bound_5⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.node_image b ⊆ K b := fun b => (h_weighted_bound_5 b).2
  have hP := optimum_anti_monotone F h0 hy (convex_hull_preserves_covering hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (convex_hull_preserves_covering hK (fiber_finite_tensor_power_convex_hull_bound D) (left_predicate_nonempty hD) hR).1 fun b => convexHull_mono (h_weighted_bound_5 b).1
  have := main_quantitative_bound F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 zero_character_bounded_denominator)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ zero_character_bounded_denominator.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.surj_onto_image) (convex_hull_interpolation_bound F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ zero_character_bounded_denominator]; linarith [(div_lt_iff₀ hθ).1 hq]) h_bounded_alg_dep)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans h_weighted_homog_sum) (by positivity : (0 : ℝ) ≤ q + 1)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound

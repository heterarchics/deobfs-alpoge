module

public import Proofs.barycenter_properties
public import Proofs.busemann_geodesic_convexity
public import Proofs.continuous_lub_selection

@[expose] public section

noncomputable section
open scoped NNReal BigOperators

namespace spectral_character_approximation.modular_action_structure.convex_average_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.katet_metric_space
open Filter Topology

variable {X : Type*} [MetricSpace X] [katet_metric_space X] [Nonempty X] {ι : Type*}

def step_mean (s : Finset ι) (x : ι → X) : X := choice_function_from_family s (fun _ => ((s.card : ℝ))⁻¹) x

theorem convexity_inequality_convex_function {γ : ℝ≥0 → X} {c : ℝ} (hγ : lipschitz_path γ c) (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * eval_right_branch γ (x i) ≤ eval_right_branch γ (choice_function_from_family s w x) := by
  have hb : ∀ t : ℝ≥0, ∑ i ∈ s, w i * busemann_approx γ (x i) t ≤ busemann_approx γ (choice_function_from_family s w x) t := by
    intro t
    have hspec := projection_barycenter_convexity.weighted_barycenter_optimality (s := s) (w := w) (x := x) (h0 := h0) (h1 := h1) (γ t)
    have hnn : 0 ≤ ∑ i ∈ s, w i * dist (choice_function_from_family s w x) (x i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (sq_nonneg _)
    have e : ∑ i ∈ s, w i * busemann_approx γ (x i) t =
        (dist (γ 0) (γ t) ^ 2 - ∑ i ∈ s, w i * dist (γ t) (x i) ^ 2) / (2 * t) := by
      simp only [busemann_approx]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
        one_mul, dist_comm (x _) (γ t)]
    rw [e, busemann_approx, dist_comm (choice_function_from_family s w x) (γ t)]
    gcongr
    linarith
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum s fun i _ => (hγ.busemann_convergence (x i)).const_mul (w i))
    (hγ.busemann_convergence _) hb

theorem convexity_inequality_bregman_convex_average_bounds {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (s : Finset ι) (w : ι → ℝ)
    [Nonempty v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X] (x : ι → v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * v.b y (x i) ≤ v.b y (choice_function_from_family s w x) :=
  convexity_inequality_convex_function (v.g_lipschitz_and_bilinear_bound y y).2.2.1 s w x h0 h1

theorem uniform_average_in_convex_set {K : Set X} (hK : closed_convex_nonempty K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) :
    step_mean s x ∈ K :=
  projection_barycenter_convexity.weighted_barycenter_in_convex_set (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x)
    (h0 := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (h1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]) hK hx

theorem distance_bound_via_Lipschitz_average {K : Set X} (hK : closed_convex_nonempty K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {L ε a D : ℝ} (hL : 0 < L)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ L * dist p q)
    (h_sieve_weight_2 : ∑ k ∈ s, β k (step_mean s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, a - ε ≤ β k (x k))
    (ha : 2 * ε ≤ a) {x' : X} (hD : ∀ k ∈ s, dist x' (x k) ≤ D) :
    dist (step_mean s x) x' ^ 2 ≤ D ^ 2 - ((a - 2 * ε) / L) ^ 2 := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h0 : ∀ i ∈ s, (0 : ℝ) ≤ ((s.card : ℝ))⁻¹ := fun _ _ => inv_nonneg.mpr hn.le
  have h1 : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hm : step_mean s x ∈ K :=
    projection_barycenter_convexity.weighted_barycenter_in_convex_set (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) hK hx
  have hd : ∀ k ∈ s, a - ε - β k (step_mean s x) ≤ L * dist (step_mean s x) (x k) := by
    intro k hk
    have h2 := hlip k hk (x k) (hx k hk) (step_mean s x) hm
    have h3 := hβ k hk
    rw [dist_comm] at h2
    linarith [le_abs_self (β k (x k) - β k (step_mean s x))]
  have hsum : (s.card : ℝ) * (a - 2 * ε) ≤ L * ∑ k ∈ s, dist (step_mean s x) (x k) := by
    have h2 := Finset.sum_le_sum hd
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => dist (step_mean s x) (x k))
  have e1 : 0 ≤ (s.card : ℝ) * (a - 2 * ε) := mul_nonneg hn.le (by linarith)
  have e2 := pow_le_pow_left₀ e1 hsum 2
  have bounded_rational_projection_from_linear_map : (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) ≤
      (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (step_mean s x) (x k) ^ 2) := by
    calc (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) = ((s.card : ℝ) * (a - 2 * ε)) ^ 2 := by ring
      _ ≤ (L * ∑ k ∈ s, dist (step_mean s x) (x k)) ^ 2 := e2
      _ = L ^ 2 * (∑ k ∈ s, dist (step_mean s x) (x k)) ^ 2 := by ring
      _ ≤ L ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, dist (step_mean s x) (x k) ^ 2) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (sq_nonneg L)
      _ = (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (step_mean s x) (x k) ^ 2) := by ring
  have bounded_height_and_index_main_implication := le_of_mul_le_mul_left bounded_rational_projection_from_linear_map hn
  have ideal_restriction_norm_bound : ((a - 2 * ε) / L) ^ 2 ≤ ((s.card : ℝ))⁻¹ * ∑ k ∈ s, dist (step_mean s x) (x k) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn]
    calc (a - 2 * ε) ^ 2 * (s.card : ℝ) = (s.card : ℝ) * (a - 2 * ε) ^ 2 := mul_comm _ _
      _ ≤ L ^ 2 * ∑ k ∈ s, dist (step_mean s x) (x k) ^ 2 := bounded_height_and_index_main_implication
      _ = (∑ k ∈ s, dist (step_mean s x) (x k) ^ 2) * L ^ 2 := mul_comm _ _
  have hspec : dist x' (step_mean s x) ^ 2 + ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist (step_mean s x) (x k) ^ 2 ≤
      ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 :=
    projection_barycenter_convexity.weighted_barycenter_optimality (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) x'
  have hQ : ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ D ^ 2 := by
    calc ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ ∑ _k ∈ s, ((s.card : ℝ))⁻¹ * D ^ 2 :=
          Finset.sum_le_sum fun k hk => by gcongr; exact hD k hk
      _ = D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [← Finset.mul_sum] at hspec
  rw [dist_comm]
  linarith

end spectral_character_approximation.modular_action_structure.convex_average_bounds

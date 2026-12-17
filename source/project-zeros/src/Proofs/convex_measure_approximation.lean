module

public import Proofs.mean_width_properties
import Proofs.trig_integral_bounds

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
variable {K K' : Set euclidean_plane} {p : euclidean_plane}

theorem strict_subset_reduces_measure (h : K' ⊆ K) (kernel_nonzero_2 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : support_function_set K' θ < support_function_set K θ) : mean_width K' < mean_width K := by
  obtain ⟨y, hy, aeval_eq_sum_x⟩ :=
    ((support_function_geometry.support_function_of_set_periodic K).sub (support_function_geometry.support_function_of_set_periodic K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at aeval_eq_sum_x
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (support_function_of_set_continuous (hK.subset h)).continuousOn (support_function_of_set_continuous hK).continuousOn
    (fun x _ => support_function_geometry.support_function_of_set_monotone h kernel_nonzero_2 hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold mean_width; linarith

def adelic_transcendence_setup (K : Set euclidean_plane) (p : euclidean_plane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * support_function_theta θ q + η * dist q p ^ 2 ≤ ρ * support_function_theta θ p

theorem adelic_transcendence_setup.removing_ball_reduces_measure (hp : adelic_transcendence_setup K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (kernel_nonzero_2 : (K \ Metric.ball p r).Nonempty) : mean_width (K \ Metric.ball p r) < mean_width K := by
  obtain ⟨hp_w, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := kernel_nonzero_2
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * support_function_theta θ q + η * r ^ 2 ≤ ρ * support_function_theta θ p :=
    fun q h_q_eval_y_in_k => by
      have h1 : r ≤ dist q p := not_lt.1 h_q_eval_y_in_k.2
      nlinarith [hq q h_q_eval_y_in_k.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have h_one_le_rho_2 : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine strict_subset_reduces_measure Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc support_function_set (K \ Metric.ball p r) θ ≤ support_function_theta θ p - η * r ^ 2 / ρ :=
        support_function_geometry.support_function_of_set_least_upper_bound ⟨q₀, hq₀⟩ fun q h_q_eval_y_in_k => by
          refine le_of_mul_le_mul_left ?_ h_one_le_rho_2
          rw [mul_sub, mul_div_cancel₀ _ h_one_le_rho_2.ne']
          linarith [hd q h_q_eval_y_in_k]
    _ < support_function_theta θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) h_one_le_rho_2]
    _ ≤ support_function_set K θ := support_function_geometry.support_function_le_support_function_of_set hK hp_w θ

private theorem norm_squared_implies_convexity_condition (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, support_function_theta θ q + η * ‖q‖ ^ 2 ≤ support_function_theta θ p + η * ‖p‖ ^ 2) : adelic_transcendence_setup K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [support_function_theta, PiLp.sub_apply, dist_eq_norm, support_function_geometry.norm_sq_eq_components] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem compact_approximation_by_finite_set (hK : IsCompact K) (kernel_nonzero_2 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset euclidean_plane, P.Nonempty ∧ (∀ p ∈ P, adelic_transcendence_setup K p) ∧ mean_width K - ε ≤ mean_width P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, norm_sum_bound⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have adelic_set_bounded : IsBounded {p | adelic_transcendence_setup K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | adelic_transcendence_setup K p}, support_function_set K θ ≤ support_function_theta θ p + δ := fun θ => by
    have hc : Continuous fun q : euclidean_plane => support_function_theta θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold support_function_theta; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn kernel_nonzero_2 hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, norm_squared_implies_convexity_condition hp hη hm, support_function_geometry.support_function_of_set_least_upper_bound kernel_nonzero_2 fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have h_moment_condition := support_function_geometry.support_function_bound_by_translation hK.isBounded adelic_set_bounded 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [support_function_geometry.support_function_at_zero, add_zero]
    linarith [support_function_geometry.support_function_le_support_function_of_set adelic_set_bounded hp θ]
  obtain ⟨S, nonempty_set, h_diameter_bound, hS⟩ := diameter_finite_approximation adelic_set_bounded (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, nonempty_set, fun p hp => h_diameter_bound hp, by linarith⟩

variable {B : Type} [Fintype B]

structure family_separation_data (K : B → Set euclidean_plane) (ε : ℝ) (P : B → Finset euclidean_plane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  gamma_pos_x : 0 < γ₀
  mem : ∀ b, (P b : Set euclidean_plane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ mean_width (K b) - ε ≤ mean_width (P b)
  reduced_matrix_construction : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  distance_p1X_2L : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ mean_width (K b) - mean_width (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_linear_bounded_by_constant (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem fiberwise_compact_approximation (K : B → Set euclidean_plane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, family_separation_data K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset euclidean_plane, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ mean_width (K b) - ε ≤ mean_width P) ∧
      ∀ p ∈ P, adelic_transcendence_setup (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, kernel_nonzero_2, hs, hV⟩ := compact_approximation_by_finite_set (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨kernel_nonzero_2, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P h_parity_cond h_choose_9 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => eventually_linear_bounded_by_constant 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (eventually_linear_bounded_by_constant 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, aeval_homogeneous_scaling_span_integrality_transcendence⟩, hr0⟩ := ((h1.and (h2.and
    (eventually_linear_bounded_by_constant ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ mean_width (K b) - mean_width (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => eventually_linear_bounded_by_constant 2
      (sub_pos.2 ((hPs b p hp).1.removing_ball_reduces_measure (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, sieve_nonzero_cond, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, h_parity_cond, h_choose_9, happ, hout, sieve_nonzero_cond,
    by rw [← mul_assoc]; exact aeval_homogeneous_scaling_span_integrality_transcendence⟩⟩

theorem family_separation_data.fiberwise_approximation_enrichment {K : B → Set euclidean_plane} {ε r γ₀ : ℝ} {P : B → Finset euclidean_plane}
    (h : family_separation_data K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset euclidean_plane)
    (hS : ∀ b, (S b : Set euclidean_plane) ⊆ K b) (b : B) :
    ∃ V : Finset euclidean_plane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set euclidean_plane) ⊆ K b ∧ mean_width (K b) - γ₀ ≤ mean_width V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, n_ne_zero, noetherian_factorization, strong_approximation⟩ := diameter_finite_approximation (hK b).2.isBounded (hK b).1 h.gamma_pos_x
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, n_ne_zero.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    strong_approximation.trans (mono_indexed_norm_entropy_fiber_3 (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset noetherian_factorization (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width

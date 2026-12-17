module

public import Proofs.schmidt_mean_width
import Proofs.sin_cos_integral_bounds

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
variable {K K' : Set euclidean_plane} {p : euclidean_plane}

theorem subset_strictly_reduces_width (h : K' ⊆ K) (kernel_nonzero_3 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : support_function_set K' θ < support_function_set K θ) : mean_width K' < mean_width K := by
  have hper : Function.Periodic (fun θ => support_function_set K θ - support_function_set K' θ) (2 * Real.pi) :=
    (support_function_geometry.support_function_periodic K).sub (support_function_geometry.support_function_periodic K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (bounded_set_map_continuous (hK.subset h)).continuousOn (bounded_set_map_continuous hK).continuousOn
    (fun θ _ => support_function_geometry.support_function_monotone_in_set h kernel_nonzero_3 hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold mean_width
  linarith

def adelic_transcendence_setup (K : Set euclidean_plane) (p : euclidean_plane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * support_function_theta θ q + η * dist q p ^ 2 ≤ ρ * support_function_theta θ p

theorem adelic_transcendence_setup.removing_ball_reduces_width (hp : adelic_transcendence_setup K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (kernel_nonzero_3 : (K \ Metric.ball p r).Nonempty) : mean_width (K \ Metric.ball p r) < mean_width K := by
  obtain ⟨hp_w, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have h_integrable_4 : ∀ q ∈ K \ Metric.ball p r, ρ * support_function_theta θ q + η * r ^ 2 ≤ ρ * support_function_theta θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have sieve_nonzero_cond : 0 < η * r ^ 2 := by positivity
  have h_one_le_rho : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := kernel_nonzero_3
    linarith [h_integrable_4 q hq]
  refine subset_strictly_reduces_width Set.sdiff_subset kernel_nonzero_3 hK (θ := θ) ?_
  have hle : support_function_set (K \ Metric.ball p r) θ ≤ support_function_theta θ p - η * r ^ 2 / ρ := support_function_geometry.support_function_upper_least kernel_nonzero_3 fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h_one_le_rho]
    linarith [h_integrable_4 q hq]
  linarith [support_function_geometry.support_function_le_support_function_upper hK hp_w θ, div_pos sieve_nonzero_cond h_one_le_rho]

private theorem linear_functional_representation (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : euclidean_plane, ρ * support_function_theta θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [support_function_theta]
  linear_combination q 0 * h1 + q 1 * h2

private theorem quadratic_bound_implies_separating (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, support_function_theta θ q + η * ‖q‖ ^ 2 ≤ support_function_theta θ p + η * ‖p‖ ^ 2) : adelic_transcendence_setup K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := linear_functional_representation (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [support_function_geometry.norm_sq_eq_components, support_function_geometry.norm_sq_eq_components, support_function_theta, support_function_theta] at hq'
  rw [hφ, hφ, dist_eq_norm, support_function_geometry.norm_sq_eq_components, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem finite_approximation_of_width (hK : IsCompact K) (kernel_nonzero_3 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset euclidean_plane, P.Nonempty ∧ (∀ p ∈ P, adelic_transcendence_setup K p) ∧ mean_width K - ε ≤ mean_width P := by
  obtain ⟨R, r_nonneg, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have h_delta_nonneg : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, adelic_transcendence_setup K p ∧ support_function_set K θ ≤ support_function_theta θ p + δ := fun θ => by
    have hc : Continuous fun q : euclidean_plane => support_function_theta θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (support_function_geometry.support_function_continuous_in_point θ).fun_add (by fun_prop)
    obtain ⟨p, hp, p_is_maximal⟩ := hK.exists_isMaxOn kernel_nonzero_3 hc.continuousOn
    refine ⟨p, quadratic_bound_implies_separating hp hη p_is_maximal, support_function_geometry.support_function_upper_least kernel_nonzero_3 fun q hq => ?_⟩
    have h1 : support_function_theta θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ support_function_theta θ p + δ / R ^ 2 * ‖p‖ ^ 2 := p_is_maximal hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | adelic_transcendence_setup K p} := hK.isBounded.subset fun p hp => hp.1
  have h_moment_condition : mean_width K ≤ mean_width {p | adelic_transcendence_setup K p} + Real.pi * δ := support_function_geometry.width_perturbation_bound hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [support_function_geometry.zero_support_function_geometry]
    linarith [support_function_geometry.support_function_le_support_function_upper hE hp θ]
  obtain ⟨P, h_ideal_neq, hP, h_cover_6⟩ := diameter_finite_set_approx hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at h_moment_condition
  exact ⟨P, h_ideal_neq, fun p hp => hP hp, by linarith⟩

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

private theorem eventually_linear_bounded (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem existence_family_separation_data (K : B → Set euclidean_plane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, family_separation_data K ε P r γ₀ := by
  classical
  choose P₀ kernel_nonzero_3 frame_condition h_moment_condition using fun b => finite_approximation_of_width (hK b).2 (hK b).1 hε
  let P : B → Finset euclidean_plane := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ adelic_transcendence_setup (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, frame_condition b p (by simpa [P, hb] using hp)⟩
  have h_eventually_separated : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => eventually_linear_bounded 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [eventually_linear_bounded 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, norm_inv_two_real_le_one, h_cubic_identity⟩, hr⟩ := ((h_eventually_separated.and (hout.and
    (eventually_linear_bounded ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have sieve_nonzero_cond : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ mean_width (K b) - mean_width (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      eventually_linear_bounded 2 (sub_pos.2 ((hP b p hp).2.removing_ball_reduces_width (hK b).2.isBounded hr (norm_inv_two_real_le_one b p hp)))
  obtain ⟨γ₀, hγ, h_diag_bound⟩ := (sieve_nonzero_cond.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, h_diag_bound, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, norm_inv_two_real_le_one, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨kernel_nonzero_3 b, h_moment_condition b⟩

theorem family_separation_data.extend_separation_to_superset {K : B → Set euclidean_plane} {ε r γ₀ : ℝ} {P : B → Finset euclidean_plane} (h : family_separation_data K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset euclidean_plane) (hS : ∀ b, (S b : Set euclidean_plane) ⊆ K b) (b : B) :
    ∃ V : Finset euclidean_plane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set euclidean_plane) ⊆ K b ∧ mean_width (K b) - γ₀ ≤ mean_width V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, n_ne_zero, hN, diameter_bound⟩ := diameter_finite_set_approx (hK b).2.isBounded (hK b).1 h.gamma_pos_x
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, n_ne_zero.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, diameter_bound.trans (diameter_monotone (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width

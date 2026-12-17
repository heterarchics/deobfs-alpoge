module

public import Proofs.step_function_infimum

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem chain_threshold_structure.bounded_monotone_is_lipschitz {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : chain_threshold_structure φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem linear_map_is_lipschitz (t : ℝ≥0) : chain_threshold_structure fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem parallel_translation_additivity (x V : step_function_structure_entropy_decomposition_determinant L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [add2_comm, add2_comm x, add2_comm x, scalar_mul_eq_comp t (linear_map_is_lipschitz t), scalar_mul_eq_comp s (linear_map_is_lipschitz s),
    comp_add_join_right _ _ _ _ (e ▸ linear_map_is_lipschitz (s + t)), scalar_mul_eq_comp (s + t) (linear_map_is_lipschitz _)]
  simp only [e]

theorem distance_inequality_via_lipschitz {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : chain_threshold_structure fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.function_growth_bounds
    obtain ⟨C', hC'⟩ := (linear_map_is_lipschitz K).function_growth_bounds
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : step_function_structure_entropy_decomposition_determinant L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [add2_comm z (comp φ hφ V), comp_add_join_right _ _ _ _ (e ▸ linear_map_is_lipschitz K), add2_comm z,
      scalar_mul_eq_comp K (linear_map_is_lipschitz K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using shift_isometry (comp _ hρ V) _ (comp _ hρ V) _

def iterative_join (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def smoothed_step_function (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem step_function_monotone_orthogonal_pair_lattice_steps : Monotone (iterative_join s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem step_function_bounded_orthogonal_pair_lattice_steps_2 (a : ℝ) : |iterative_join s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 : chain_threshold_structure (iterative_join s ρ) := .bounded_monotone_is_lipschitz (step_function_monotone_orthogonal_pair_lattice_steps s ρ) (step_function_bounded_orthogonal_pair_lattice_steps_2 s ρ)

theorem step_function_jump_bound {g a : ℝ} (hg : g ∈ s) (h : a < g) : iterative_join s ρ a + ρ ≤ iterative_join s ρ g := by
  classical
  rw [iterative_join, iterative_join, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := step_function_monotone_orthogonal_pair_lattice_steps (s.erase g) ρ h.le
  simp only [iterative_join] at this
  linarith

theorem smoothed_step_function_bounded (n : ℕ) (a : ℝ) : |smoothed_step_function s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem smoothed_step_function_is_lipschitz (n : ℕ) : chain_threshold_structure (smoothed_step_function s ρ n) :=
  .bounded_monotone_is_lipschitz (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (smoothed_step_function_bounded s ρ n)

theorem monotone_scaled_linear_minus_approx (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - smoothed_step_function s ρ n a := by
  intro a b h
  have clamp_to_unit_interval : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : smoothed_step_function s ρ n b - smoothed_step_function s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [smoothed_step_function, smoothed_step_function, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((clamp_to_unit_interval _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem approx_converges_to_limit (a : ℝ) : Tendsto (fun n => smoothed_step_function s ρ n a) atTop (𝓝 (iterative_join s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem comp_converges_in_limit (V : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun n => comp _ (smoothed_step_function_is_lipschitz s ρ n) V) atTop (𝓝 (comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (smoothed_step_function s ρ n a - iterative_join s ρ a) ^ 2 ∂V.ad_equiv_t_scalar_action) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.ad_equiv_t_scalar_action)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((smoothed_step_function_is_lipschitz s ρ n).mono.measurable.sub (step_function_monotone_orthogonal_pair_lattice_steps s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [smoothed_step_function_bounded s ρ n a, step_function_bounded_orthogonal_pair_lattice_steps_2 s ρ a])) 2
    · simpa using ((approx_converges_to_limit s ρ a).sub_const (iterative_join s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_comp_sq_integral _ _ (smoothed_step_function_is_lipschitz s ρ _) (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_add_left_continuous {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((infop_continuous.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem inf_dist_bounded_by_comp (V x y : step_function_structure_entropy_decomposition_determinant L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s ρ) V) (y ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s ρ) V) := by
  refine ge_of_tendsto' (((comp_converges_in_limit s ρ V).tendsto_add_left_continuous x).dist ((comp_converges_in_limit s ρ V).tendsto_add_left_continuous y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (distance_inequality_via_lipschitz _ (monotone_scaled_linear_minus_approx s ρ n) V x y)

theorem step_monotone_under_comp {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem step_bound_under_comp {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem step_comparability_under_comp {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_monotone_under_comp hφ V g).trans ((comp φ hφ V).anti h))
    fun h => step_bound_under_comp hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem step_trichotomy_with_offset {x Z : step_function_structure_entropy_decomposition_determinant L} {A α β : ℝ} (hx : bounded_support_step x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (distance_p1X_2L : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((step_infimum_bounded_by_sum_step x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [add_step]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem step_comparability_with_comp_offset {x : step_function_structure_entropy_decomposition_determinant L} {A : ℝ≥0} (hx : bounded_support_step x A) (V : step_function_structure_entropy_decomposition_determinant L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 s (2 * A)) V).step t ≤ V.step g := by
  refine step_trichotomy_with_offset hx (α := iterative_join s (2 * A) g - 2 * A) (step_monotone_under_comp _ V g)
    (fun a ha => step_bound_under_comp _ V fun b hb => ?_) (by simp) t
  have := step_function_jump_bound s (2 * A) hg hb
  push_cast at this
  linarith
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

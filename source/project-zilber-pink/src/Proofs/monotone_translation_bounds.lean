module

public import Proofs.step_function_convolution_3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem chain_threshold_structure.monotone_bounded_in_class {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : chain_threshold_structure φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem linear_map_in_class (t : ℝ≥0) : chain_threshold_structure fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem composition_sums_to_linear {φ ψ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : step_function_structure_entropy_decomposition_determinant L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : chain_threshold_structure (ψ + φ) := by rw [e]; exact linear_map_in_class K
  rw [op_commutativity (z ⊞₂ _), op_commutativity z, comp_add_box_sum _ _ hψ hφ h, scalar_mult_as_composition K (linear_map_in_class K),
    op_commutativity]
  congr

theorem scalar_translation_compose (x V : step_function_structure_entropy_decomposition_determinant L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [scalar_mult_as_composition s (linear_map_in_class s), scalar_mult_as_composition t (linear_map_in_class t)]
  exact composition_sums_to_linear _ _ (by ext; simp; ring) x V

theorem translation_distance_comparison {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.function_growth_bounds
  have hψ : chain_threshold_structure fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := composition_sums_to_linear (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using antitone_dist_along_ray_normed_cone_structure (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def iterative_join (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def ramp_sum_definition (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem step_indicator_monotone {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem abs_sum_bounded_by_card {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem monotone_step_function : Monotone (iterative_join s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => step_indicator_monotone ρ hab

theorem step_function_bounded_orthogonal_pair_lattice_steps_3 (a : ℝ) : |iterative_join s ρ a| ≤ s.card * ρ :=
  abs_sum_bounded_by_card s ρ fun g => by split_ifs <;> simp

theorem step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 : chain_threshold_structure (iterative_join s ρ) := chain_threshold_structure.monotone_bounded_in_class (monotone_step_function s ρ) (step_function_bounded_orthogonal_pair_lattice_steps_3 s ρ)

theorem step_function_gap_at_elements {g a : ℝ} (hg : g ∈ s) (h : a < g) : iterative_join s ρ a + ρ ≤ iterative_join s ρ g := by
  unfold iterative_join
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => step_indicator_monotone ρ (g := g') h.le]

private theorem clamped_increment_bound {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem approx_step_function_bounded (n : ℕ) (a : ℝ) : |ramp_sum_definition s ρ n a| ≤ s.card * ρ :=
  abs_sum_bounded_by_card s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem approx_step_function_is_lipschitz (n : ℕ) : chain_threshold_structure (ramp_sum_definition s ρ n) :=
  chain_threshold_structure.monotone_bounded_in_class (fun a b hab => by unfold ramp_sum_definition; gcongr) (approx_step_function_bounded s ρ n)

theorem approx_step_function_sublinear (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - ramp_sum_definition s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => clamped_increment_bound ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [ramp_sum_definition]
  push_cast
  linarith

theorem approx_step_function_converges (a : ℝ) : Tendsto (fun n => ramp_sum_definition s ρ n a) atTop (𝓝 (iterative_join s ρ a)) := by
  unfold ramp_sum_definition iterative_join
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem comp_approx_converges (V : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun n => comp _ (approx_step_function_is_lipschitz s ρ n) V) atTop (𝓝 (comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (ramp_sum_definition s ρ n a - iterative_join s ρ a) ^ 2 ∂V.measure_m_equals_opaque_constant) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.measure_m_equals_opaque_constant)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((approx_step_function_is_lipschitz s ρ n).mono.measurable.sub (monotone_step_function s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (approx_step_function_bounded s ρ n a) (step_function_bounded_orthogonal_pair_lattice_steps_3 s ρ a))) 2
    · simpa using ((approx_step_function_converges s ρ a).sub_const (iterative_join s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← dist_squared_as_integral_inner_product_integral_identities _ _ (approx_step_function_is_lipschitz s ρ n) (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s ρ) V, Real.sqrt_sq dist_nonneg]

theorem inf_dist_bound_by_comp (V x y : step_function_structure_entropy_decomposition_determinant L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s ρ) V) (y ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s ρ) V) := by
  have hc (z : step_function_structure_entropy_decomposition_determinant L) := (op_continuous.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (comp_approx_converges s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (translation_distance_comparison (approx_step_function_is_lipschitz s ρ n) (approx_step_function_sublinear s ρ n) V x y)

theorem step_of_comp_le_comp_step {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [comp_step_formula]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem comp_step_bound_from_preimage {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [comp_step_formula]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem comp_step_comparability {φ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (V : step_function_structure_entropy_decomposition_determinant L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((step_of_comp_le_comp_step hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (comp_step_bound_from_preimage hφ V fun b hbg => hb b hbg.le)

theorem sum_step_comparability {x Z : step_function_structure_entropy_decomposition_determinant L} {A α β : ℝ} (hx : bounded_support_step x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (val_power_bound : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := step_inf_le_join_step x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [add_step_in_D]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem element_step_comparability {x : step_function_structure_entropy_decomposition_determinant L} {A : ℝ≥0} (hx : bounded_support_step x A) (V : step_function_structure_entropy_decomposition_determinant L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s (2 * A)) V).step t ≤ V.step g := by
  refine sum_step_comparability (α := iterative_join s (2 * A) g - 2 * A) hx
    (step_of_comp_le_comp_step (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s (2 * A)) V g)
    (fun a ha => comp_step_bound_from_preimage (step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := step_function_gap_at_elements s (2 * A) hg hb
  push_cast at this
  linarith
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

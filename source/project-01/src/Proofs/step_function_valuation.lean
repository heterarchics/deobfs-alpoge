module

public import Proofs.distinguished_subset
public import Proofs.orthogonal_pair_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem step_value_inequality_with_distance (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (step_distance_lower_bound x y a hr)
  have := val_monotone_modular_lattice_metric_2 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem step_val_limit_inequality {L' : Type*} [valued_complete_lattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → step_function_structure_entropy_decomposition_determinant L}
    {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (step_val_left_continuous_orthogonal_pair_lattice_steps_2 y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := step_value_inequality_with_distance x₀ (x n) a hr
  have h₂ := step_value_inequality_with_distance (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem step_val_limit_equality {L' : Type*} [valued_complete_lattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → step_function_structure_entropy_decomposition_determinant L}
    {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.ad_equiv_t_scalar_action = y₀.ad_equiv_t_scalar_action :=
  unique_by_step _ fun a => by
    rw [real_icI_eq_val_step]
    exact le_antisymm (step_val_limit_inequality hy hx (fun n b => (h n b).ge) a)
      (step_val_limit_inequality hx hy (fun n b => (h n b).le) a)

theorem scalar_mul_monotone_in_step_functions (t : ℝ≥0) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [admissible_smul_unfold, admissible_smul_unfold, scale_step_eq_div, scale_step_eq_div]
  split_ifs
  exacts [le_rfl, h _]

theorem monotone_orthogonal_pair_lattice_steps_2 (A : ℝ≥0) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : x.is_unit_dilation A ≤ y.is_unit_dilation A := fun a => by
  rw [restrict_step_eq_ite, restrict_step_eq_ite]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem scalar_mul_commute_orthogonal_pair_lattice_steps {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    t • x.is_unit_translation c = (t • x).is_unit_translation (t * c) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [smul_step_eq_step_div ht, shift_step_eq_translate, shift_step_eq_translate, smul_step_eq_step_div ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem continuous_orthogonal_pair_lattice_steps_3 {α : Type*} {l : Filter α} {x : α → step_function_structure_entropy_decomposition_determinant L} {c : α → ℝ} {x₀ : step_function_structure_entropy_decomposition_determinant L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).is_unit_translation (c n)) l (𝓝 (x₀.is_unit_translation c₀)) := by
  have bound : ∀ n, dist ((x n).is_unit_translation (c n)) (x₀.is_unit_translation c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(top_val L) :=
    fun n => (dist_triangle _ (x₀.is_unit_translation (c n)) _).trans (add_le_add (shift_preserves_distance_orthogonal_pair_lattice_steps _ _ _).le
      (dist_bound_via_shift (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(top_val L))

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

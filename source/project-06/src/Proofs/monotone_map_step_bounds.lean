module

public import Proofs.distinguished_subset
public import Proofs.step_indicator_integral_2
public import Proofs.stepwise_coupling_mass
public import Proofs.telescoping_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

theorem monotone_map_preserves_rel_bound {f : L → L'} (hf : Monotone f)
    (realized_L_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := realized_L_lipschitz a (a ⊓ b) inf_le_left
  have h₂ := val_monotone_modular_lattice_metric_2 (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem monotone_map_preserves_step_limit {f : L → L'} (hf : Monotone f)
    (realized_L_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → step_function_structure_entropy_decomposition_determinant L} {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos_modular_lattice_metric_2 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_triangle_inequality_modular_lattice_metric_3 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := monotone_map_preserves_rel_bound hf realized_L_lipschitz (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_mono_left_modular_lattice_metric_2 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [step_distance_lower_bound x₀ (x n) a hr, step_distance_lower_bound (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem dist_sq_bound_bounded_steps {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.step_mean - x.step_mean) := by
  have e : ∫ p, |p.1 - p.2| ∂joint_step_measure x y = y.step_mean - x.step_mean := by
    rw [x_mean_via_measure x y, y_mean_via_measure x y, ← integral_sub (pair_snd_integrable x y) (pair_fst_integrable x y)]
    refine integral_congr_ae ((stepwise_le_implies_pairwise_le h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (dist_squared_bound_by_copair_integral hx hy).1

theorem dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ≥0} (hy : bounded_support_step y R) : dist x (x.is_unit_dilation R) ≤ 2 * dist x y := by
  have h₁ := (clamp_operator_lipschitz (L := L) R).dist_le_mul y x
  rw [hy.scale_by_idempotent, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.is_unit_dilation R)]

theorem dist_truncation_monotone (x : step_function_structure_entropy_decomposition_determinant L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.is_unit_dilation B) ≤ 2 * dist x (x.is_unit_dilation A) :=
  dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 ((truncation_has_bounded_support x A).mono h)

theorem bounded_steps_iff_const_bound {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} : bounded_support_step x R ↔
    (∀ a, (const (-R) : step_function_structure_entropy_decomposition_determinant L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : step_function_structure_entropy_decomposition_determinant L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_step_eq_ite] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((const_step_eq_top_le ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (const_step_eq_bot_gt ha).le)⟩

theorem bounded_support_step.width_le_r_times_sqrt {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (hR : 0 ≤ R) : poly_resultant x ≤ R * √(top_val L) := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_2 x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt valued_complete_lattice.weighted_sum_nonnegativity]
  exact second_moment_bound_by_R (h.low _ le_rfl) h.high

theorem step_weighted_sum_inequality {J : Type*} (s : Finset J) {V y : step_function_structure_entropy_decomposition_determinant L} {z : J → step_function_structure_entropy_decomposition_determinant L}
    (pos : ∀ a, ∑ j ∈ s, inner_product_form (is_unit_of_is_unit_submodule (V.step a)) (z j) ≤ inner_product_form (is_unit_of_is_unit_submodule (V.step a)) y) (hm : y.step_mean = ∑ j ∈ s, (z j).step_mean)
    (h : inner_product_form V y ≤ ∑ j ∈ s, inner_product_form V (z j)) (a : ℝ) : inner_product_form (is_unit_of_is_unit_submodule (V.step a)) y ≤ ∑ j ∈ s, inner_product_form (is_unit_of_is_unit_submodule (V.step a)) (z j) := by
  obtain ⟨bundle, h_bundle_exists⟩ : ∃ bundle : step_function_structure_entropy_decomposition_determinant L → ℝ → ℝ,
      ∀ w b, bundle w b = inner_product_form (is_unit_of_is_unit_submodule (V.step b)) w - if b ≤ 0 then w.step_mean else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = inner_product_form (is_unit_of_is_unit_submodule (V.step b)) y - ∑ j ∈ s, inner_product_form (is_unit_of_is_unit_submodule (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (bundle w) := fun w => funext (h_bundle_exists w) ▸ step_difference_integrable_orthogonal_pair_lattice_steps_2 V w
  have eq : ∀ w, ∫ b, bundle w b = inner_product_form V w := fun w => by simp only [h_bundle_exists, ← bilinear_form_integral_formula]
  have split : ε = fun b => bundle y b - ∑ j ∈ s, bundle (z j) b := funext fun b => by
    simp only [hε, h_bundle_exists, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have is_step_fn_2 : Integrable fun b => ∑ j ∈ s, bundle (z j) b := integrable_finsetSum s fun j _ => int _
  have h_integrable_sq_error : Integrable ε := split ▸ (int y).sub is_step_fn_2
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) is_step_fn_2, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg h_integrable_sq_error).1 zero
  have cont : ∀ w : step_function_structure_entropy_decomposition_determinant L, Tendsto (fun b => inner_product_form (is_unit_of_is_unit_submodule (V.step b)) w) (𝓝[<] a) (𝓝 (inner_product_form (is_unit_of_is_unit_submodule (V.step a)) w)) :=
    fun w => ((inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left w)).tendsto _).comp (step_embedding_left_continuous_orthogonal_pair_lattice_steps_2 V a)
  have h_tendsto_eps : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq h_tendsto_eps tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! kernel_nonzero
    have := measure_mono_null (s := Ioo l a) (fun b hb => kernel_nonzero b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

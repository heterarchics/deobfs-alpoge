module

public import Proofs.distinguished_subset_steps
public import Proofs.sign_function_integral
public import Proofs.step_coupling_identity
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

theorem monotone_map_preserves_relative_bound {f : L → L'} (hf : Monotone f)
    (minimizer_stability : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold valued_lattice.rel
  linarith [minimizer_stability a (a ⊓ b) inf_le_left]

theorem step_bound_preserved_under_limits {f : L → L'} (hf : Monotone f)
    (minimizer_stability : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → step_function_structure_entropy_decomposition_determinant L} {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos_modular_lattice_metric_3 ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := rel_map_triangle_inequality x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (rel_triangle_ineq (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((rel_antitone_right_submodule_relation_properties _ (h n (a - r))).trans (monotone_map_preserves_relative_bound hf minimizer_stability _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), rel_map_triangle_inequality (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem dist_bound_by_value_difference {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.step_mean - x.step_mean) := by
  refine (distance_bound_by_relative_integral hx hy).1.trans_eq ?_
  rw [y_mean_via_measure x y, x_mean_via_measure x y, ← integral_sub (pair_snd_integrable x y) (pair_fst_integrable x y)]
  exact congrArg _ (integral_congr_ae ((stepwise_le_implies_ae_le h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ≥0} (hy : bounded_support_step y R) :
    dist x (x.is_rat_trunc R) ≤ 2 * dist x y := by
  have hl : dist (y.is_rat_trunc R) (x.is_rat_trunc R) ≤ dist y x := by simpa using (clamp_operator_lipschitz R).dist_le_mul y x
  rw [hy.norm_bound_idempotent] at hl
  linarith [dist_triangle x y (x.is_rat_trunc R), dist_comm x y]

theorem dist_truncation_monotone_ratio (x : step_function_structure_entropy_decomposition_determinant L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.is_rat_trunc B) ≤ 2 * dist x (x.is_rat_trunc A) :=
  dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 ((shift_preserves_orthogonal_pair_lattice_steps x A).mono (by exact_mod_cast h))

theorem bounded_iff_step_between_constants {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} : bounded_support_step x R ↔
    (∀ a, (const (-R) : step_function_structure_entropy_decomposition_determinant L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : step_function_structure_entropy_decomposition_determinant L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_step_eq_ite] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [const_step_value ha] using h₁ a,
      fun a ha => by simpa [const_step_eq_bot_when_c_lt_a ha] using h₂ a⟩

theorem bounded_support_step.norm_bound_by_radius_times_sqrt_dim {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (hR : 0 ≤ R) :
    norm_from_origin x ≤ R * √(top_val L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (step_bounded_by_radius (h.low (-R) le_rfl) h.high))

theorem step_preserves_subadditivity {J : Type*} (s : Finset J) {V y : step_function_structure_entropy_decomposition_determinant L} {z : J → step_function_structure_entropy_decomposition_determinant L}
    (pos : ∀ a, ∑ j ∈ s, inner_product_form (of_submodule (V.step a)) (z j) ≤ inner_product_form (of_submodule (V.step a)) y)
    (hm : y.step_mean = ∑ j ∈ s, (z j).step_mean) (h : inner_product_form V y ≤ ∑ j ∈ s, inner_product_form V (z j)) (a : ℝ) :
    inner_product_form (of_submodule (V.step a)) y ≤ ∑ j ∈ s, inner_product_form (of_submodule (V.step a)) (z j) := by
  have hint := fun w : step_function_structure_entropy_decomposition_determinant L => inner_product_step_integrable V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => inner_product_form (of_submodule (V.step c)) y - ∑ j ∈ s, inner_product_form (of_submodule (V.step c)) (z j)
  have hg : g = fun c => (inner_product_form (of_submodule (V.step c)) y - if c ≤ 0 then y.step_mean else 0) -
      ∑ j ∈ s, (inner_product_form (of_submodule (V.step c)) (z j) - if c ≤ 0 then (z j).step_mean else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have smul_zero_eq_zero_indexed_family_kernel_3 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← pairing_integral_formula_orthogonal_pair_lattice_steps]
    linarith
  have hcont : Continuous fun u : step_function_structure_entropy_decomposition_determinant L => inner_product_form u y - ∑ j ∈ s, inner_product_form u (z j) := by
    unfold inner_product_form norm_from_origin
    fun_prop
  by_contra kernel_nonzero_2
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (step_step_left_continuous V a)).eventually_ne
      (sub_pos.2 (not_le.1 kernel_nonzero_2)).ne'
  have := measure_mono_null hcU (ae_iff.1 smul_zero_eq_zero_indexed_family_kernel_3)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

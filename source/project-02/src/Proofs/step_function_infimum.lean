module

public import Proofs.stepwise_coupling_mass
public import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem step_infimum_bounded_by_sum_step (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [add_step]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem step_determines_element_orthogonal_pair_lattice_steps_2 {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.step_mean ≤ x.step_mean) : x = y := by
  ext a
  exact valued_lattice.val_antisymm (h a) (by rw [← real_icI_eq_val_step, ← real_icI_eq_val_step, stepwise_le_equal_total_mass h hm])

theorem binary_op_characterization {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.step_mean ≤ x.step_mean + y.step_mean) : x ⊞₂ y = z :=
  step_determines_element_orthogonal_pair_lattice_steps_2 (inf_step_le_z_step h) (by rwa [sup_additivity_of_v])

theorem binary_op_associativity_orthogonal_pair_lattice_steps {x y z : step_function_structure_entropy_decomposition_determinant L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine binary_op_characterization (fun s t => ?_) (by simp only [sup_additivity_of_v, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [add_step]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, valued_complete_lattice.inf_iSup_distrib (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := step_infimum_bounded_by_sum_step y z (c - t - a) t
  have h₃ := step_infimum_bounded_by_sum_step x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem step_val_tendsto_zero (y : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := valued_complete_lattice.val_antitone_tendsto_iInf y.anti
  rwa [y.bot, valued_complete_lattice.val_bot] at this

theorem step_function_properties_from_valuation_bounds {L' J : Type*} [valued_complete_lattice L'] [Fintype J] (y : J → step_function_structure_entropy_decomposition_determinant L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, top_val L - val (s a) ≤ ∑ j, (top_val L' - val ((y j).step a))) : step_function_props s := by
  have frame_derivative_formula : Antitone fun a => val (s a) := fun a b h => val_monotone_modular_lattice_metric_2 (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine valued_lattice.val_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (step_val_left_continuous_orthogonal_pair_lattice_steps_2 (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := val_monotone_modular_lattice_metric_2 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine valued_complete_lattice.val_ge_diameter_eq_top ?_
    have lim : Tendsto (fun n : ℕ => top_val L - ∑ j, (top_val L' - val ((y j).step (-n)))) atTop (𝓝 (top_val L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (val_step_neg_tendsto_top (y j)).const_sub (top_val L')).const_sub (top_val L)
    refine le_of_tendsto' lim fun n => ?_
    have := val_monotone_modular_lattice_metric_2 (le_iSup s (-n))
    linarith [lo (-n)]
  · refine valued_complete_lattice.val_nonpos_eq_bot ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => step_val_tendsto_zero (y j)
    exact ge_of_tendsto' lim fun a => (val_monotone_modular_lattice_metric_2 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).h_integrable_on)
      (measurable_id.mul frame_derivative_formula.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (padic_val_nonneg_from_norm_bound _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).h_integrable_3).neg
      (measurable_id.mul (measurable_const.sub frame_derivative_formula.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (val_le_top _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem integral_representation_of_value (x : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ a, (val (x.step a) - if a ≤ 0 then top_val L else 0) := by
  simpa [step_fun_top_equals_const_one, pairing_const_left, top_val] using meet_val_integral_formula ⊤ x

theorem value_bounded_by_norm (hm : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean| ≤ norm_from_origin x := by
  have h := inner_le_norm_mul_norm_normed_cone_structure_2 (is_unit_of_is_unit_submodule (⊤ : L)) x
  have h₁ : norm_from_origin (is_unit_of_is_unit_submodule (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) zero_le_one).1 (by rw [norm_sq_of_L_eq_val, one_pow]; exact hm)
  rwa [h₁, step_fun_top_equals_const_one, pairing_const_left, one_mul, one_mul] at h

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

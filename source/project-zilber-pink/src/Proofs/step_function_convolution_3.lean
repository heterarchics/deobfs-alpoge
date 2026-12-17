module

public import Proofs.step_coupling_identity
public import Proofs.sign_function_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem step_inf_le_join_step (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [add_step_in_D]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem step_determines_element_orthogonal_pair_lattice_steps_3 {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.step_mean ≤ x.step_mean) :
    x = y :=
  antisymmetry_with h hm

theorem convolution_eq_of_step_bound {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.step_mean ≤ x.step_mean + y.step_mean) : x ⊞₂ y = z :=
  step_determines_element_orthogonal_pair_lattice_steps_3 (inf_step_le_z_step h) (by rw [sup_additivity_of_v]; exact hm)

theorem convolution_associativity_orthogonal_pair_lattice_steps {x y z : step_function_structure_entropy_decomposition_determinant L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine convolution_eq_of_step_bound (fun a b => ?_) (by simp only [sup_additivity_of_v]; linarith)
  rw [add_step_in_D x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [add_step_in_D]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [valued_complete_lattice.inf_distrib_iSup_directed (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((step_inf_le_join_step y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem step_tendsto_zero_orthogonal_pair_lattice_steps_4 (y : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, valued_complete_lattice.val_bot] using valued_complete_lattice.antitone_val_tendsto_iInf y.anti

theorem antitone_decomposition_criterion {L' J : Type*} [valued_complete_lattice L'] [Fintype J] (y : J → step_function_structure_entropy_decomposition_determinant L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, lift_sum_formula L - val (s a) ≤ ∑ j, (lift_sum_formula L' - val ((y j).step a))) : step_function_props s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine valued_lattice.antisymmetry_of_val (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (step_val_left_continuous_dual_step_coupling_integrals (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine valued_complete_lattice.val_ge_diameter_eq_top (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => lift_sum_formula L - ∑ j, (lift_sum_formula L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => valued_complete_lattice.monotone_val_tendsto_iSup (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, step_function_structure_entropy_decomposition_determinant.top] at h
      simpa [lift_sum_formula] using (tendsto_const_nhds (x := lift_sum_formula L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := lift_sum_formula L')).sub (h j))
    · linarith [lo (-a), valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup s (-a))]
  · refine valued_complete_lattice.nonpositive_implies_bot (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => step_tendsto_zero_orthogonal_pair_lattice_steps_4 (y j)
    · exact (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).h_integrable_on)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).h_integrable_4.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (valued_complete_lattice.val_le_diameter _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem value_as_integral (x : step_function_structure_entropy_decomposition_determinant L) :
    x.step_mean = ∫ a, (val (x.step a) - if a ≤ 0 then lift_sum_formula L else 0) := by
  simpa only [eval_top_equals_norm, top_inf_eq, lift_sum_formula] using inner_product_step_of_set (⊤ : L) x

theorem abs_value_bound_by_norm (hm : lift_sum_formula L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean| ≤ p_adic_norm_formula x := by
  have h := inner_le_norm_mul_norm_normed_cone_structure_3 (lift_equiv (⊤ : L)) x
  rwa [eval_top_equals_norm, (pow_eq_one_iff_of_nonneg (a := p_adic_norm_formula (lift_equiv (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((step_second_moment_eq_val ⊤).trans hm), one_mul] at h

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

import Proofs.theta_series_analytic

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.E
open matrix_quadratic_form_bounds Matrix Complex Filter Topology approximation_growth_bounds.P
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ} {v : upper_triangle_function g} {w w' : ℝ} {f f' : upper_triangle_function g → ℂ}

def auxiliary_element_data (v : upper_triangle_function g) (w : ℝ) (f : upper_triangle_function g → ℂ) : Prop := AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w * perturbation_weight v Δ

theorem delta_nonneg_gaussian_approximation (v Δ : upper_triangle_function g) : 0 ≤ perturbation_weight v Δ := Finset.sum_nonneg fun _ _ => by positivity

theorem o_lower_and_upper_bounds (g : ℕ) : 65536 ≤ q_nonneg g ∧ 4 ^ g ≤ q_nonneg g ∧ 2 * g ≤ q_nonneg g ∧ q_nonneg g ^ 16 ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 8) := by
  have a : 4 ^ g ≤ q_nonneg g := (pow_mul 2 2 g).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  refine ⟨Nat.pow_le_pow_right (n := 2) (i := 4 ^ 2) two_pos (Nat.pow_le_pow_left (Nat.le_add_left 4 g) 2), a,
    (Nat.lt_two_pow_self.le.trans (pow_mul 2 2 g).le).trans a, (pow_mul 2 _ 16).ge.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  show _ ≤ 2 ^ (g + 8)
  clear a
  induction g with
  | zero => norm_num
  | succ g ih => rw [show g + 1 + 8 = g + 8 + 1 by ring, pow_succ 2]; nlinarith [g.zero_le, sq_nonneg g]

theorem o_real_lower_bounds (g : ℕ) : (65536 : ℝ) ≤ q_nonneg g ∧ (2 * g : ℝ) ≤ q_nonneg g :=
  ⟨by exact_mod_cast (o_lower_and_upper_bounds g).1, by exact_mod_cast (o_lower_and_upper_bounds g).2.2.1⟩

theorem diagonal_entry_positive (boolean_component_weight : v ∈ divisibility_structure g) (i : Fin g) : 0 < tail_2 v i i :=
  pos_of_mul_pos_left ((one_pos.trans (boolean_component_weight.1 i)).trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

theorem sym_pair_exists_with_min_property (i j : Fin g) : ∃ p : finset_inr_univ g, (∀ u : upper_triangle_function g, sym u i j = u p ∧ sym u j i = u p) ∧
    ∀ y : Fin g → ℝ, min (y p.1.1) (y p.1.2) = min (y i) (y j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨⟨(i, j), h.le⟩, fun u => ⟨dif_pos h.le, dif_neg h.not_ge⟩, fun _ => rfl⟩
  · exact ⟨⟨(i, i), le_rfl⟩, fun u => ⟨dif_pos le_rfl, dif_pos le_rfl⟩, fun _ => rfl⟩
  · exact ⟨⟨(j, i), h.le⟩, fun u => ⟨dif_neg h.not_ge, dif_pos h.le⟩, fun _ => min_comm _ _⟩

theorem sym_symm_analysis_matrix_tools (u : upper_triangle_function g) (i j : Fin g) : sym u i j = sym u j i :=
  (sym_pair_exists_with_min_property i j).elim fun _ h => (h.1 u).1.trans (h.1 u).2.symm

theorem sym_eq_v_of_le (boolean_component_weight : v ∈ divisibility_structure g) (Δ : upper_triangle_function g) (i j : Fin g) : ‖sym Δ i j‖ ≤ min (tail_2 v i i) (tail_2 v j j) ^ 2 * perturbation_weight v Δ := by
  obtain ⟨p, h, h'⟩ := sym_pair_exists_with_min_property i j
  rw [(h Δ).1, ← h' fun i => tail_2 v i i, ← div_le_iff₀' (pow_pos (lt_min (diagonal_entry_positive boolean_component_weight _) (diagonal_entry_positive boolean_component_weight _)) 2)]
  exact Finset.single_le_sum (f := fun p : finset_inr_univ g => ‖Δ p‖ / min (tail_2 v p.1.1 p.1.1) (tail_2 v p.1.2 p.1.2) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ p)

namespace auxiliary_element_data
theorem s_nonneg (h : auxiliary_element_data v w f) : 0 ≤ w := (norm_nonneg _).trans h.2.1
theorem const (z : ℂ) : auxiliary_element_data v ‖z‖ fun _ => z :=
  ⟨analyticAt_const, le_rfl, fun Δ => by simpa using mul_nonneg (norm_nonneg z) (delta_nonneg_gaussian_approximation v Δ)⟩
theorem mono (h : auxiliary_element_data v w f) (e : w ≤ w') : auxiliary_element_data v w' f :=
  ⟨h.1, h.2.1.trans e, fun Δ => (h.2.2 Δ).trans (mul_le_mul_of_nonneg_right e (delta_nonneg_gaussian_approximation v Δ))⟩
theorem congr (h : auxiliary_element_data v w f) (e : f =ᶠ[𝓝 v] f') : auxiliary_element_data v w f' :=
  ⟨h.1.congr e, e.eq_of_nhds ▸ h.2.1, e.fderiv_eq (𝕜 := ℂ) ▸ h.2.2⟩
theorem add (h : auxiliary_element_data v w f) (h' : auxiliary_element_data v w' f') : auxiliary_element_data v (w + w') fun u => f u + f' u :=
  ⟨h.1.add h'.1, norm_add_le_of_le h.2.1 h'.2.1, fun Δ => by
    rw [fderiv_fun_add h.1.differentiableAt h'.1.differentiableAt, add_mul]
    exact norm_add_le_of_le (h.2.2 Δ) (h'.2.2 Δ)⟩
theorem mul (h : auxiliary_element_data v w f) (h' : auxiliary_element_data v w' f') : auxiliary_element_data v (2 * (w * w')) fun u => f u * f' u :=
  ⟨h.1.mul h'.1, (norm_mul_le_of_le h.2.1 h'.2.1).trans (by linarith [mul_nonneg h.s_nonneg h'.s_nonneg]), fun Δ => by
    rw [fderiv_fun_mul h.1.differentiableAt h'.1.differentiableAt]
    exact (norm_add_le_of_le (norm_mul_le_of_le h.2.1 (h'.2.2 Δ)) (norm_mul_le_of_le h'.2.1 (h.2.2 Δ))).trans_eq (by ring)⟩
theorem comp (h : auxiliary_element_data v w f) {φ : ℂ → ℂ} {d : ℂ} (a : AnalyticAt ℂ φ (f v)) (hd : HasDerivAt φ d (f v)) (b : ‖φ (f v)‖ ≤ w')
    (c : ‖d‖ * w ≤ w') : auxiliary_element_data v w' fun u => φ (f u) :=
  ⟨a.comp h.1, b, fun Δ => by
    rw [HasFDerivAt.fderiv (f := fun u => φ (f u)) (hd.comp_hasFDerivAt v h.1.differentiableAt.hasFDerivAt)]
    exact (norm_mul_le_of_le le_rfl (h.2.2 Δ)).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right c (delta_nonneg_gaussian_approximation v Δ)))⟩
theorem sandwich_mul_distrib (h : auxiliary_element_data v w f) (z : ℂ) : auxiliary_element_data v (‖z‖ * w) fun u => z * f u :=
  h.comp (φ := fun t => z * t) (by fun_prop) (hasDerivAt_const_mul z) (norm_mul_le_of_le le_rfl h.2.1) le_rfl
theorem sub_2 (h : auxiliary_element_data v w f) (h' : auxiliary_element_data v w' f') : auxiliary_element_data v (w + w') fun u => f u - f' u := by
  simpa [sub_eq_add_neg] using h.add (h'.sandwich_mul_distrib (-1))
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} (h : ∀ i, auxiliary_element_data v w (F i)) :
    auxiliary_element_data v (s.card * w) fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (v := v) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, add_comm] using (h a).add ih
theorem unit_factor_two (h : auxiliary_element_data v w f) (e : w ≤ 1 / 2) : 1 + f v ≠ 0 ∧ ‖(1 + f v)⁻¹‖ ≤ 2 := by
  have : 1 / 2 ≤ ‖1 + f v‖ := by
    have := norm_sub_le (1 + f v) (f v)
    rw [add_sub_cancel_right, norm_one] at this
    linarith [h.2.1]
  exact ⟨norm_pos_iff.1 (by linarith), by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (by linarith)⟩
theorem action_preserves_membership (h : auxiliary_element_data v w f) (e : w ≤ 1 / 2) : auxiliary_element_data v 2 fun u => (1 + f u)⁻¹ :=
  h.comp (φ := fun t => (1 + t)⁻¹) ((analyticAt_const.add analyticAt_id).inv (h.unit_factor_two e).1)
    ((hasDerivAt_inv (h.unit_factor_two e).1).comp_const_add 1 _) (h.unit_factor_two e).2 (by
      rw [norm_neg, ← inv_pow, norm_pow]
      nlinarith [(h.unit_factor_two e).2, pow_le_pow_left₀ (norm_nonneg _) (h.unit_factor_two e).2 2, h.s_nonneg])
theorem approx_log (h : auxiliary_element_data v w f) (e : w ≤ 1 / 2) : auxiliary_element_data v (2 * w) fun u => log (1 + f u) :=
  have s := mem_slitPlane_of_norm_lt_one (z := f v) (by linarith [h.2.1])
  h.comp (φ := fun t => Complex.log (1 + t)) ((analyticAt_const.add analyticAt_id).clog s)
    ((hasDerivAt_log s).comp_const_add 1 _) ((norm_log_one_add_half_le_self (h.2.1.trans e)).trans
      (by linarith [h.2.1, h.s_nonneg])) (mul_le_mul_of_nonneg_right (h.unit_factor_two e).2 h.s_nonneg)
end auxiliary_element_data

theorem sym_entry_analytic_bound (boolean_component_weight : v ∈ divisibility_structure g) (i j : Fin g) : auxiliary_element_data v (3 * q_nonneg g ^ 2 * tail_2 v j j ^ 2) fun u => sym u i j := by
  obtain ⟨p, h, -⟩ := sym_pair_exists_with_min_property i j
  have e : (fun u : upper_triangle_function g => sym u i j) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p := funext fun u => (h u).1
  have a := boolean_component_weight.1 j
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ v, (norm_le_abs_re_add_abs_im _).trans ?_, fun Δ => ?_⟩
  · have b := boolean_component_weight.2.1 j i
    have c := boolean_component_weight.2.2.2 p
    rw [tail_2, sym_symm_analysis_matrix_tools] at b
    rw [← (h v).1] at c
    nlinarith
  · rw [e, ContinuousLinearMap.fderiv]
    refine ((congrArg norm (h Δ).1).ge.trans (sym_eq_v_of_le boolean_component_weight Δ i j)).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀
      (lt_min (diagonal_entry_positive boolean_component_weight _) (diagonal_entry_positive boolean_component_weight _)).le (min_le_right _ _) 2).trans ?_) (delta_nonneg_gaussian_approximation v Δ))
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [(o_real_lower_bounds g).1])

theorem fixed_point_norm_bound {D : triplet_structure g} (hD : ∀ i j, ‖D i j‖ ≤ 1 / q_nonneg g) {x e : Fin g → ℂ} {t : ℝ} (h : ∀ j, x j = e j - ∑ k, x k * D k j)
    (he : ∀ j, ‖e j‖ ≤ t) (j : Fin g) : ‖x j‖ ≤ 2 * t := by
  have : Nonempty (Fin g) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => ‖x j‖
  have a := (congrArg norm (h m)).le.trans (norm_sub_le_of_le (he m)
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (hm k) (hD k m)))
  have b : g * (1 / q_nonneg g : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith [(o_real_lower_bounds g).1])]; linarith [(o_real_lower_bounds g).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  nlinarith [hm j, norm_nonneg (x m)]

theorem det_analytic_on_univ {A : upper_triangle_function g → triplet_structure g} (h : ∀ i j, AnalyticAt ℂ (fun u => A u i j) v) : AnalyticAt ℂ (fun u => (A u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem one_plus_D_det_and_inverse_analytic {D : upper_triangle_function g → triplet_structure g} (h : ∀ i j, auxiliary_element_data v (1 / q_nonneg g) fun u => D u i j) :
    (1 + D v).det ≠ 0 ∧ ∀ i j, auxiliary_element_data v 2 fun u => (1 + D u)⁻¹ i j := by
  have hD := fun i j => (h i j).2.1
  have d0 : (1 + D v).det ≠ 0 := fun e => by
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 e
    rw [vecMul_add, vecMul_one] at hx
    exact x0 (funext fun j => norm_le_zero_iff.1 ((fixed_point_norm_bound hD (e := 0) (t := 0)
      (fun j => eq_sub_of_add_eq (congrFun hx j)) (by simp) j).trans_eq (mul_zero 2)))
  have a1 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u) i j) v := fun i j => analyticAt_const.add (h i j).1
  have a2 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u)⁻¹ i j) v := fun i j => by
    have e : ∀ A : triplet_structure g, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
    refine (((det_analytic_on_univ a1).inv d0).mul (det_analytic_on_univ (A := fun u => (1 + D u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
      (Eventually.of_forall fun u => e _)
    by_cases h : a = j
    · exact (analyticAt_const (v := (Pi.single i 1 : Fin g → ℂ) b)).congr
        (Eventually.of_forall fun u => (updateRow_apply.trans (if_pos h)).symm)
    · exact (a1 a b).congr (Eventually.of_forall fun u => (updateRow_apply.trans (if_neg h)).symm)
  have e : ∀ i j, (fun u => (1 + D u)⁻¹ i j) =ᶠ[𝓝 v] fun u => (1 : triplet_structure g) i j - ∑ k, (1 + D u)⁻¹ i k * D u k j := fun i j =>
    ((det_analytic_on_univ a1).continuousAt.eventually_ne d0).mono fun u hu => by
      have := nonsing_inv_mul _ hu.isUnit
      rw [Matrix.mul_add, Matrix.mul_one] at this
      exact eq_sub_of_add_eq (congrFun (congrFun this i) j)
  have b : ∀ i j, ‖(1 + D v)⁻¹ i j‖ ≤ 2 := fun i j => (fixed_point_norm_bound hD (t := 1) (fun j => (e i j).eq_of_nhds)
    (fun j => by rw [one_apply]; split_ifs <;> simp) j).trans_eq (mul_one 2)
  refine ⟨d0, fun i j => ⟨a2 i j, b i j, fun Δ => fixed_point_norm_bound hD (x := fun j => fderiv ℂ (fun u => (1 + D u)⁻¹ i j) v Δ)
    (e := fun j => -∑ k, (1 + D v)⁻¹ i k * fderiv ℂ (fun u => D u k j) v Δ) (fun j => ?_) (fun j => ?_) j⟩⟩
  · rw [(((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (a2 i k).differentiableAt.hasFDerivAt.fun_mul
      (h k j).1.differentiableAt.hasFDerivAt).const_sub _).congr_of_eventuallyEq (e i j)).fderiv]
    simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]
  · rw [norm_neg]
    refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (b i k) ((h k j).2.2 Δ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left (delta_nonneg_gaussian_approximation v Δ) (div_le_one_of_le₀ (by linarith [(o_real_lower_bounds g).2]) (Nat.cast_nonneg _))

theorem tm_instance (weighted_step_sum : analytic_framework_hypotheses) : TM := fun g _ _ _ _ => ⟨fun z _ _ => auxiliary_element_data.const z, fun i j _ boolean_component_weight => sym_entry_analytic_bound boolean_component_weight i j,
  fun h => ⟨fun e v boolean_component_weight => auxiliary_element_data.mono (h v boolean_component_weight) (e v boolean_component_weight), fun e v boolean_component_weight => auxiliary_element_data.congr (h v boolean_component_weight)
    (e.eventuallyEq_of_mem ((weighted_step_sum g).2.2.2.2.1.mem_nhds boolean_component_weight)), fun h' => ⟨fun v boolean_component_weight => auxiliary_element_data.add (h v boolean_component_weight) (h' v boolean_component_weight),
      fun v boolean_component_weight => auxiliary_element_data.mul (h v boolean_component_weight) (h' v boolean_component_weight)⟩, fun e => ⟨fun v boolean_component_weight => auxiliary_element_data.action_preserves_membership (h v boolean_component_weight) (e v boolean_component_weight),
        fun v boolean_component_weight => auxiliary_element_data.approx_log (h v boolean_component_weight) (e v boolean_component_weight)⟩⟩,
  fun _ h => ⟨fun v boolean_component_weight => (one_plus_D_det_and_inverse_analytic fun i j => h i j v boolean_component_weight).1, fun i j v boolean_component_weight => (one_plus_D_det_and_inverse_analytic fun i j => h i j v boolean_component_weight).2 i j⟩⟩

end approximation_growth_bounds.E

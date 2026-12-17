module

public import Proofs.sublattice_minimizer_bounds
public import Proofs.step_integral_minimizer
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_integral
public import Proofs.midpoint_convexity_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_integral_minimizer
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {P : Sublattice L} {d : L → ℝ}

private theorem antitone_val_preserved {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => valued_lattice.val_monotone_modular_lattice_metric_4 (h e)

theorem integral_bound_from_local_slope {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (antitone_integral_bounds_entropy_decomposition_determinant_3 anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have norm_self_positive : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) norm_self_positive.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ norm_self_positive.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ norm_self_positive]
    nlinarith
  linarith

theorem antitone_integral_identity {s : ℝ → L} (anti : Antitone s) (max : ∀ a, is_minimizer P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := fundamental_theorem_from_bounds (V := fun b => -(d (s b) - b * val (s b)))
    (antitone_val_preserved anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have double_poly_map := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem step_satisfies_predicate (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : is_minimizer ⊤ (fun S => inner_product_form (of_submodule S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (step_characterization x a T).1⟩

theorem bottom_valuation_zero (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (of_submodule ⊥) x = 0 := by
  rw [step_bot_eq_zero, zero_cone_shift_subtraction_properties]

private theorem valuation_equals_sqrt (S : L) : norm_from_origin (of_submodule S) = √(val S) := by
  rw [← step_second_moment_eq_val S, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]

private theorem integral_congr_ae_on_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem antitone_val_inf_step (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  antitone_val_preserved fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem antitone_indicator_nonpositive {v : ℝ} (boolean_component_weight : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integral_indicator_nonpositive {v : ℝ} (boolean_component_weight : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (antitone_indicator_nonpositive boolean_component_weight).intervalIntegrable (antitone_indicator_nonpositive boolean_component_weight).intervalIntegrable,
    integral_congr_ae_on_interval (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    integral_congr_ae_on_interval (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem bound_by_sqrt_val (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (of_submodule S) x ≤ norm_from_origin x * √(val S) :=
  (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans (by rw [valuation_equals_sqrt, mul_comm]))

theorem read_rho_well_defined {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    step_function_props fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have and_of_pred : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨and_of_pred, fun a => ?_, ?_, ?_, (integrability_of_step_weighted and_of_pred lo hi).1,
    (integrability_of_step_weighted and_of_pred lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => and_of_pred (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : good_sublattice_structure P d) (anti : Antitone s) (max : ∀ a, is_minimizer P d a (s a)) {R : ℝ}
  {x : step_function_structure_entropy_decomposition_determinant L} (hx : bounded_support_step x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem local_bound_on_interval {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    inner_product_form (of_submodule (s a)) x ≤ d (s a) ∧ inner_product_form (of_submodule (s a)) x - inner_product_form (of_submodule ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, inner_product_form (of_submodule S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [inner_symm_normed_cone_structure, step_integral_formula_orthogonal_pair_lattice_steps_2 hR (hx.low _ le_rfl) hx.high, step_mean_eq_val]
    simp only [pairing_of_L_eq_inf_val]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (antitone_val_preserved fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := antitone_integral_identity anti max h₂
  have kth_power_subalgebra_galois_action := antitone_integral_identity anti max (show -R ≤ R by linarith)
  have drop_first_var_aeval := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, valued_complete_lattice.val_bot] at drop_first_var_aeval
  have ceiling_quotient_formula := (max (-R)).2 ⊤ hd.top_mem
  have pair_nb_condition := F (s a)
  have size_bound_condition_good_triples_height := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    integral_congr_ae_on_interval h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    integral_congr_ae_on_interval h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at pair_nb_condition
  rw [integral_congr_ae_on_interval (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at size_bound_condition_good_triples_height
  constructor <;> linarith

theorem norm_bound_by_constant (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y) :
    norm_from_origin x ≤ |B| := by
  have make_step_parameter : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have valuation_subring_matrix_transfer : ∀ c, -R < c → inner_product_form (of_submodule (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (local_bound_on_interval hd anti max hx mid hc h2).1
    · rw [hx.high c h2, bottom_valuation_zero, hd.bot]
  have lie_adjoint_and_bilinear_forms : ∀ c ≤ R, inner_product_form (of_submodule (x.step c)) x - inner_product_form (of_submodule ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (local_bound_on_interval hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      norm_from_origin x ^ 2 ≤ |B| * norm_from_origin x + (|B| + norm_from_origin x) * √(2 * (R + δ) * (δ * top_val L)) := by
    intro δ hδ h_iterated_derivations
    have fin := hx.step_approx_finite_range hδ
    have h_step_eq : ∀ a, (x.quantize_step δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have continuity_of_L_on_real_domain : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have h_kronecker_lt_one : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have cross_product_proportionality : inner_product_form x (x.quantize_step δ 0 hδ) ≤ B * norm_from_origin (x.quantize_step δ 0 hδ) := by
      rw [inner_symm_normed_cone_structure, eval_as_sup_over_principal_ideals]
      refine (monotone_comparison_step_integral_minimizer (bottom_valuation_zero x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [h_step_eq]; exact make_step_parameter _)
      · simp only [h_step_eq]; exact valuation_subring_matrix_transfer _ (by linarith [continuity_of_L_on_real_domain a])
      · simp only [h_step_eq]; exact lie_adjoint_and_bilinear_forms _ (by linarith [h_kronecker_lt_one a])
    have h_approx_cond_14 : ∀ a, (x.translate_step (-δ)).step a ≤ (x.quantize_step δ 0 hδ).step a := fun a => by
      rw [shift_step_eq_translate, h_step_eq]; exact x.anti (by linarith [h_kronecker_lt_one a])
    have mdiff_from : x.step_mean - (x.quantize_step δ 0 hδ).step_mean ≤ δ * top_val L := by
      have k := monotone_in_step_orthogonal_pair_lattice_steps h_approx_cond_14
      rw [shift_mean_adds_constant] at k
      linarith
    have integral_step_mean_diff : ∫ p, |p.1 - p.2| ∂joint_step_measure (x.quantize_step δ 0 hδ) x = x.step_mean - (x.quantize_step δ 0 hδ).step_mean := by
      rw [y_mean_via_measure (x.quantize_step δ 0 hδ) x, x_mean_via_measure (x.quantize_step δ 0 hδ) x,
        ← integral_sub (pair_snd_integrable _ _) (pair_fst_integrable _ _)]
      exact integral_congr_ae ((stepwise_le_implies_ae_le (step_approx_le_step x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have defect_log : dist (x.quantize_step δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * top_val L) := by
      have k := (distance_bound_by_relative_integral (hx.quantize_step hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [integral_step_mean_diff] at k
      exact k.trans (mul_le_mul_of_nonneg_left mdiff_from (by linarith))
    have K_d_leq_m : dist x (x.quantize_step δ 0 hδ) ≤ √(2 * (R + δ) * (δ * top_val L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt defect_log)
    have i_two_ge_one := inner_lipschitz_in_second_arg x x (x.quantize_step δ 0 hδ)
    rw [norm_sq_eq_sq_norm] at i_two_ge_one
    have ny : norm_from_origin (x.quantize_step δ 0 hδ) ≤ norm_from_origin x + dist x (x.quantize_step δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg_normed_cone_structure_3 (x.quantize_step δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left K_d_leq_m (norm_nonneg_normed_cone_structure_3 x),
      mul_le_mul_of_nonneg_left K_d_leq_m (abs_nonneg B)]
  have main : norm_from_origin x ^ 2 ≤ |B| * norm_from_origin x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * norm_from_origin x + (|B| + norm_from_origin x) * √(2 * (R + δ) * (δ * top_val L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [norm_nonneg_normed_cone_structure_3 x, abs_nonneg B]
end Cut

private theorem integrable_limit_nonneg {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (quaternion_complex_linear_matrix : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ quaternion_complex_linear_matrix))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrability_of_weighted_step {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → step_function_structure_entropy_decomposition_determinant L}
    (hx : ∀ n, norm_from_origin (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (top_val L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (norm_from_origin (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (hx n) 2)
  have boolean_component_weight := antitone_val_preserved anti
  refine ⟨integrable_limit_nonneg (fun n => measurable_id.mul (antitone_val_preserved (x n).anti).measurable)
    (measurable_id.mul boolean_component_weight.measurable)
    (fun t ht => mul_nonneg ht.le (val_nonneg_orthogonal_pair_lattice_steps_3 _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (lintegral_step_bound_step_integral_minimizer _).trans (sq n), ?_⟩
  have hn := integrable_limit_nonneg (G := fun t => t * (top_val L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((antitone_val_preserved (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (boolean_component_weight.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (valued_lattice.val_monotone_modular_lattice_metric_4 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (lintegral_neg_step_bound _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendsto_midpoint (S : L) (h : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (inner_product_form (of_submodule S) h)) := by
  rw [inner_product_step_of_set]
  exact intervalIntegral_tendsto_integral (lattice_meet_integrable S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : good_sublattice_structure P d) {h : step_function_structure_entropy_decomposition_determinant L} (max : ∀ a, is_minimizer P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem d_leq_for_P {S : L} (hS : S ∈ P) : d S ≤ inner_product_form (of_submodule S) h := by
  have hu := antitone_val_inf_step h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := val_nonneg_orthogonal_pair_lattice_steps_3 S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := integral_bound_from_local_slope
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have char_coeff_map_range := hd.sup _ (mem b) _ (max c).1
        have height_max_height_cardinality_instances := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have deg_lex_monomial_order := valued_lattice.val_add_modular (S ⊓ h.step b) (h.step c)
        rw [e1] at char_coeff_map_range deg_lex_monomial_order
        linear_combination char_coeff_map_range + height_max_height_cardinality_instances + c * deg_lex_monomial_order
    have char_coeff_map_range := hd.sup _ hS _ (max (-n)).1
    have height_max_height_cardinality_instances := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have deg_lex_monomial_order := congrArg ((-(n : ℝ)) * ·) (valued_lattice.val_add_modular S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact valued_lattice.val_monotone_modular_lattice_metric_4 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (val_nonneg_orthogonal_pair_lattice_steps_3 _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (antitone_indicator_nonpositive vS).intervalIntegrable,
      integral_indicator_nonpositive vS hn]
    linarith
  have T := (tendsto_midpoint S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (step_tendsto_zero_orthogonal_pair_lattice_steps_5 h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem leq_d_step (a : ℝ) : inner_product_form (of_submodule (h.step a)) h ≤ d (h.step a) := by
  have vS := val_nonneg_orthogonal_pair_lattice_steps_3 (h.step a)
  refine le_of_tendsto (tendsto_midpoint _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (antitone_val_inf_step h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (antitone_indicator_nonpositive vS).intervalIntegrable,
    integral_indicator_nonpositive vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := antitone_integral_identity h.anti max h2
  have drop_first_var_aeval := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, valued_complete_lattice.val_bot] at drop_first_var_aeval
  rw [integral_congr_ae_on_interval h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    integral_congr_ae_on_interval h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem sqrt_bound_for_P (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (of_submodule S) (step_integral_minimizer.step_range_finite_step_integral_minimizer S) (fun a => by
    rw [indicator_step_value]
    split_ifs <;> assumption)
  rwa [step_integral_minimizer.step_integral_eq_f h0, valuation_equals_sqrt] at k

theorem good_sublattice_structure.existence_of_optimal_path (hd : good_sublattice_structure P d) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, (∀ S ∈ P, d S ≤ inner_product_form (of_submodule S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = inner_product_form (of_submodule (h.step a)) h) ∧ norm_from_origin h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.direct_limit_exists
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    sqrt_bound_for_P hd.bot hd.bot_mem hd.top_mem hB hS
  let witt_index_inr_inr_inr_inl : ℕ → step_function_structure_entropy_decomposition_determinant L := fun n => step_function_structure_entropy_decomposition_determinant.intro_2 _ (read_rho_well_defined anti left (R := (n : ℝ) + 1) (by positivity))
  have mk_renaming_perm : ∀ n : ℕ, bounded_support_step (witt_index_inr_inr_inr_inl n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (witt_index_inr_inr_inr_inl n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, norm_from_origin (witt_index_inr_inr_inr_inl n) ≤ |B| := fun n =>
    norm_bound_by_constant hd anti max (mk_renaming_perm n) (cm n) (by positivity) hB
  have sq := integrability_of_weighted_step anti cn cm
  let h : step_function_structure_entropy_decomposition_determinant L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => d_leq_for_P hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (d_leq_for_P hd max hB' (max a).1) (leq_d_step hd max a)⟩, ?_⟩
  have h_abs_bound_7 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.is_rat_trunc n).step a = s a := fun n a h1 h2 => by
    rw [restrict_step_eq_ite]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (shift_approximates_x h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have tuple_x : dist (h.is_rat_trunc n) 0 ≤ |B| := norm_bound_by_constant hd anti max (shift_preserves_orthogonal_pair_lattice_steps h n) (h_abs_bound_7 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.is_rat_trunc n) 0
  show dist h 0 ≤ _
  linarith

end step_integral_minimizer
end entropy_decomposition_determinant

module

public import Proofs.good_sublattice_minimization
public import Proofs.step_integral
public import Proofs.telescoping_integral_bounds
public import Proofs.path_step_valuation
public import Proofs.midpoint_convexity_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_integral_minimizer
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {P : Sublattice L} {d : L → ℝ}

theorem antitone_integral_bound {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := antitone_integral_bounds_entropy_decomposition_determinant_2 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem antitone_step_integral_identity {s : ℝ → L} (anti : Antitone s) (max : ∀ a, is_minimizer P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := fundamental_thm_calculus_from_bounds (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => val_monotone_modular_lattice_metric_2 (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem step_satisfies_maximality (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : is_minimizer ⊤ (fun S => inner_product_form (is_unit_of_is_unit_submodule S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (step_optimality_condition x a S).1⟩

theorem eval_bot_is_zero (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule ⊥) x = 0 := by rw [step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]

theorem dist_f_le (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule S) x ≤ norm_from_origin x * √(val S) := by
  have := eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 S ⊥ x
  rw [eval_bot_is_zero, sub_zero, valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub bot_le, valued_complete_lattice.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

theorem read_is_well_defined {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    step_function_props fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have anticomm_relation : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨anticomm_relation, fun a => le_antisymm (le_iInf₂ fun b hb => anticomm_relation (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrability_of_antitone_step anticomm_relation low high).1, (integrability_of_antitone_step anticomm_relation low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : good_sublattice_structure P d) (anti : Antitone s) (max : ∀ a, is_minimizer P d a (s a)) {R : ℝ} {x : step_function_structure_entropy_decomposition_determinant L}
  (hx : bounded_support_step x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem eval_step_bound_in_interval {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    inner_product_form (is_unit_of_is_unit_submodule (s a)) x ≤ d (s a) ∧ inner_product_form (is_unit_of_is_unit_submodule (s a)) x - inner_product_form (is_unit_of_is_unit_submodule ⊤) x ≤ d (s a) - d ⊤ := by
  have T_r_determine_point : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv frame_derivative_formula => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans frame_derivative_formula)]
  constructor
  · have e₁ := antitone_step_integral_identity anti max h₂
    have e₂ := antitone_step_integral_identity x.anti (step_satisfies_maximality x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : inner_product_form (is_unit_of_is_unit_submodule (s R)) x ≤ R * val (s R) := by
      refine (valuation_monotone_in_argument _ (y := const R) fun b => ?_).trans_eq (by rw [dist_symm_normed_cone_structure, pairing_const_left, mass_of_L_eq_val])
      rcases le_or_gt b R with h | h
      · rw [const_step_eq_top_le h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [T_r_determine_point a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, valued_complete_lattice.val_bot] at h₃
    linarith
  · have e₁ := antitone_step_integral_identity anti max h₁.le
    have e₂ := antitone_step_integral_identity x.anti (step_satisfies_maximality x) h₁.le
    rw [T_r_determine_point (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

theorem norm_x_le_abs_B (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y) : norm_from_origin x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (eval_step_bound_in_interval hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, eval_bot_is_zero, hd.bot]
  have neg : ∀ a ≤ 0, inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x - inner_product_form (is_unit_of_is_unit_submodule ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (eval_step_bound_in_interval hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), inner_product_form (x.is_unit_modulation δ 0 hδ) x ≤ B * norm_from_origin (x.is_unit_modulation δ 0 hδ) := fun δ hδ => by
    rw [eval_as_supremum]
    refine (monotone_integral_inequality (eval_bot_is_zero x) hd.bot (hx.round_step_finite_range hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.round_step_finite_range hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.is_unit_modulation (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (floor_shift_dist_bound _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(top_val L)
  have sq : inner_product_form x x ≤ B * norm_from_origin x := le_of_tendsto_of_tendsto'
    (((inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [dist_self_eq_norm_sq] at sq
  nlinarith [le_abs_self B, norm_nonneg_normed_cone_structure_2 x, abs_nonneg B]
end Cut

theorem integrability_of_weighted_val {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → step_function_structure_entropy_decomposition_determinant L} (hx : ∀ n, norm_from_origin (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (top_val L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have lp_element_measurable : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => val_monotone_modular_lattice_metric_2 (ht h)
  have integrable_limit_nonneg : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (norm_from_origin (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (hx n) 2)))
  refine ⟨integrable_limit_nonneg (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (lp_element_measurable _ (x n).anti))
    (measurable_id.mul (lp_element_measurable _ anti)) (fun a ha => mul_nonneg ha.le (padic_val_nonneg_from_norm_bound _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => lintee_step_val_bound_by_weak_norm_sq _, ?_⟩
  have neg := integrable_limit_nonneg (fun n a => a * (top_val L - val ((x n).step (-a)))) (fun a => a * (top_val L - val (s (-a))))
    (fun n => measurable_id.mul (((lp_element_measurable _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((lp_element_measurable _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (val_le_top _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => integral_step_bound_step_integral_minimizer _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : good_sublattice_structure P d) {h : step_function_structure_entropy_decomposition_determinant L} (max : ∀ a, is_minimizer P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem d_le_eval_at_S {S : L} (hS : S ∈ P) : d S ≤ inner_product_form (is_unit_of_is_unit_submodule S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => val_monotone_modular_lattice_metric_2 (inf_le_inf_left S (h.anti e))
  have lipschitz_from_holder : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := valued_lattice.val_add_lattice (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := antitone_integral_bound (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) lipschitz_from_holder
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (val_monotone_modular_lattice_metric_2 inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (padic_val_nonneg_from_norm_bound (S ⊓ h.step n))
    have anticomm_relation : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, padic_val_nonneg_from_norm_bound S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (valued_lattice.val_add_lattice S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable anticomm_relation.intervalIntegrable, h₆]
    linarith
  have lim := (((step_val_tendsto_zero_at_infinity h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (meet_val_integrable S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← meet_val_integral_formula] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem eval_step_le_d_step (a : ℝ) : inner_product_form (is_unit_of_is_unit_submodule (h.step a)) h ≤ d (h.step a) := by
  have lim := (((step_val_tendsto_zero_at_infinity h).sqrt).const_mul (norm_from_origin h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := antitone_step_integral_identity h.anti max hn
  have e₂ := antitone_step_integral_identity h.anti (step_satisfies_maximality h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := dist_f_le (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (padic_val_nonneg_from_norm_bound (h.step n))
  rw [hd.bot, valued_complete_lattice.val_bot] at h₃
  linarith
end Max

theorem d_le_B_sqrt_val (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (is_unit_of_is_unit_submodule S) (step_finite_range S) fun a => by rw [indicator_step_eq_ite]; split_ifs <;> assumption
  rwa [integral_of_bottom_zero_eq_eval h0, ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _), norm_sq_of_L_eq_val] at this

theorem good_sublattice_structure.exists_g_matching_F_H (hd : good_sublattice_structure P d) {B : ℝ}
    (hB : ∀ y : step_function_structure_entropy_decomposition_determinant L, (range y.step).Finite → (∀ a, y.step a ∈ P) → degree_integral_orthogonal_pair_lattice_steps d y ≤ B * norm_from_origin y) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L, (∀ S ∈ P, d S ≤ inner_product_form (is_unit_of_is_unit_submodule S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = inner_product_form (is_unit_of_is_unit_submodule (h.step a)) h) ∧
      norm_from_origin h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.inverse_limit_existence
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → step_function_structure_entropy_decomposition_determinant L := fun n => .of_fintype_sum _ (read_is_well_defined anti left (pos n).le)
  have exists_bounded : ∀ n, bounded_support_step (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, norm_from_origin (x n) ≤ |B| := fun n => norm_x_le_abs_B hd anti max (exists_bounded n) (mid n) (pos n) hB
  have int := integrability_of_weighted_val anti norm mid
  let h : step_function_structure_entropy_decomposition_determinant L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ inner_product_form (is_unit_of_is_unit_submodule S) h := fun S hS =>
    d_le_eval_at_S (h := h) hd max (fun _ => d_le_B_sqrt_val hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (eval_step_le_d_step (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.is_unit_dilation (n + 1 : ℕ) = x n := fun n => by
    ext a
    rw [restrict_step_eq_ite, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((truncation_converges_orthogonal_pair_lattice_steps h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end step_integral_minimizer
end entropy_decomposition_determinant

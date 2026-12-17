import Proofs.liouville_chart_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate

namespace covering_lift_and_add_action
open Complex
open scoped Real

theorem finite_add_action_orbit_decomposition (Λ : Type) [Finite Λ] [AddAction ℤ Λ] : ∃ (k : ℕ) (y : Fin k → Λ) (e : Fin k → ℕ),
    (∀ i, 0 < e i ∧ ∀ m : ℤ, m +ᵥ y i = y i ↔ (e i : ℤ) ∣ m) ∧ ∀ x, ∃! i, ∃ m : ℤ, m +ᵥ y i = x := by
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin (AddAction.orbitRel.Quotient ℤ Λ)
  have hp : ∀ (y : Λ) (m : ℤ), m +ᵥ y = y ↔ (AddAction.period (1 : ℤ) y : ℤ) ∣ m := fun y m => by
    rw [← AddAction.zsmul_vadd_eq_iff_period_dvd, zsmul_eq_mul, mul_one, Int.cast_id]
  refine ⟨k, fun i => (ε.symm i).out, fun i => AddAction.period (1 : ℤ) (ε.symm i).out, fun i => ⟨?_, hp _⟩,
    fun x => ⟨ε (Quotient.mk _ x), ?_, ?_⟩⟩
  · obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℤ => m +ᵥ (ε.symm i).out
    have h' : (-b + a) +ᵥ (ε.symm i).out = (ε.symm i).out := by rw [add_vadd, h, neg_vadd_vadd]
    refine Nat.pos_of_ne_zero fun h0 => hab ?_
    dsimp only at h0
    rw [hp, h0, Nat.cast_zero, zero_dvd_iff] at h'
    omega
  · simp only [Equiv.symm_apply_apply]
    exact AddAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk _ x)).symm)
  · rintro i ⟨m, hm⟩
    rw [← ε.symm_apply_eq, ← Quotient.out_eq (ε.symm i)]
    exact (Quotient.sound (AddAction.orbitRel_apply.2 ⟨m, hm⟩)).symm

variable {Y : Type} [TopologicalSpace Y] {q : Y → ℂ} {r : ℝ} {y₀ : Y} {G : ℂ → Y}

def log_half_plane (r : ℝ) : Set ℂ := {w | w.re < Real.log r}

theorem exp_mem_punctured_ball_iff (hr : 0 < r) {w : ℂ} : exp w ∈ ball (0 : ℂ) r \ {0} ↔ w ∈ log_half_plane r := by
  simp [log_half_plane, norm_exp, Real.lt_log_iff_exp_lt hr, exp_ne_zero]

theorem strip_periodic_shift (w : ℂ) (m : ℤ) : w + m * (2 * π * I) ∈ log_half_plane r ↔ w ∈ log_half_plane r := by
  simp [log_half_plane]

def good_element_condition_growth_sequence_moments (q : Y → ℂ) (r : ℝ) (y₀ : Y) (G : ℂ → Y) : Prop :=
  ContinuousOn G (log_half_plane r) ∧ (∀ w ∈ log_half_plane r, q (G w) = exp w) ∧ ∀ w ∉ log_half_plane r, G w = y₀

theorem unique_lift_at_point (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0})) (y₀ : Y) {w : ℂ}
    (hw : w ∈ log_half_plane r) {x : Y} (hx : q x = exp w) : ∃! G, good_element_condition_growth_sequence_moments q r y₀ G ∧ G w = x := by
  classical
  have hc : Convex ℝ (log_half_plane r) := convex_halfSpace_re_lt _
  have := hc.contractibleSpace ⟨w, hw⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, hu⟩ := hq.existsUnique_continuousMap_lifts (A := log_half_plane r)
    ⟨fun a => exp a, by fun_prop⟩ (a₀ := ⟨w, hw⟩) hx fun a => (exp_mem_punctured_ball_iff hr).2 a.2
  refine ⟨fun v => if h : v ∈ log_half_plane r then F ⟨v, h⟩ else y₀, ⟨⟨?_, fun v frame_derivative_formula => ?_, fun v frame_derivative_formula => ?_⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun a => by simp [a.2]
  · simpa [frame_derivative_formula] using congrFun hF ⟨v, frame_derivative_formula⟩
  · simp [frame_derivative_formula]
  · simp [hw, h0]
  · rintro G ⟨⟨h1, h2, h3⟩, h4⟩
    have hG := hu ⟨(log_half_plane r).domRestrict G, h1.domRestrict⟩ ⟨h4, funext fun a => h2 a a.2⟩
    funext v
    by_cases frame_derivative_formula : v ∈ log_half_plane r
    · simp [frame_derivative_formula, ← hG]
    · simp [frame_derivative_formula, h3 v frame_derivative_formula]

theorem good_element_condition_growth_sequence_moments.shift (hG : good_element_condition_growth_sequence_moments q r y₀ G) (m : ℤ) : good_element_condition_growth_sequence_moments q r y₀ fun w => G (w + m * (2 * π * I)) :=
  ⟨hG.1.comp (by fun_prop) fun w hw => (strip_periodic_shift w m).2 hw,
    fun w hw => by rw [hG.2.1 _ ((strip_periodic_shift w m).2 hw), exp_add, exp_int_mul_two_pi_mul_I, mul_one],
    fun w hw => hG.2.2 _ fun h => hw ((strip_periodic_shift w m).1 h)⟩

instance lifts_add_action : AddAction ℤ {G // good_element_condition_growth_sequence_moments q r y₀ G} where
  vadd m G := ⟨fun w => G.1 (w + m * (2 * π * I)), G.2.shift m⟩
  zero_vadd G := Subtype.ext (funext fun w => congrArg G.1 (by simp))
  add_vadd m n G := Subtype.ext (funext fun w => congrArg G.1 (by push_cast; ring))

theorem add_action_lift_eval (m : ℤ) (G : {G // good_element_condition_growth_sequence_moments q r y₀ G}) (w : ℂ) : (m +ᵥ G).1 w = G.1 (w + m * (2 * π * I)) := rfl

theorem lifts_finite (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0}))
    (hf : ∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) (y₀ : Y) : Finite {G // good_element_condition_growth_sequence_moments q r y₀ G} := by
  have hw : ((Real.log r - 1 : ℝ) : ℂ) ∈ log_half_plane r := by
    rw [log_half_plane, mem_ofPred_eq, ofReal_re]
    exact sub_one_lt _
  have := (hf _ ((exp_mem_punctured_ball_iff hr).2 hw)).to_subtype
  refine Finite.of_injective (fun G => (⟨G.1 _, G.2.2.1 _ hw⟩ : q ⁻¹' {exp ((Real.log r - 1 : ℝ) : ℂ)}))
    fun G G' h => Subtype.ext ?_
  exact (unique_lift_at_point hr hq y₀ hw (G.2.2.1 _ hw)).unique ⟨G.2, rfl⟩ ⟨G'.2, (congrArg Subtype.val h).symm⟩

theorem exp_nat_mul_log_eq_pow (e : ℕ) {s : ℂ} (hs : s ≠ 0) : exp (e * log s) = s ^ e := by rw [exp_nat_mul, exp_log hs]

theorem e_log_mem_strip (hr : 0 < r) {e : ℕ} {s : ℂ} (hs : s ∈ punctured_disk e r) : e * log s ∈ log_half_plane r := by
  rw [← exp_mem_punctured_ball_iff hr, exp_nat_mul_log_eq_pow e hs.1]
  exact ⟨by simpa using hs.2, pow_ne_zero _ hs.1⟩

omit [TopologicalSpace Y] in
theorem periodic_G_e_log_exp_eq_e_w {e : ℕ} (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) (w : ℂ) :
    G (e * log (exp w)) = G (e * w) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
  rw [hn, ← hp n (e * w)]
  congr 1
  push_cast
  ring

theorem continuous_G_comp_e_log (hr : 0 < r) (hG : ContinuousOn G (log_half_plane r)) {e : ℕ}
    (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) :
    ContinuousOn (fun s => G (e * log s)) (punctured_disk e r) := by
  intro s hs
  have ho : IsOpen (log_half_plane r) := isOpen_lt continuous_re continuous_const
  have h1 : ContinuousAt (fun w => G (e * w)) (log s) :=
    ContinuousAt.comp (g := G) (hG.continuousAt (ho.mem_nhds (e_log_mem_strip hr hs))) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  have h2 : map exp (𝓝 (log s)) = 𝓝 s := by
    rw [isOpenMap_exp.map_nhds_eq continuous_exp.continuousAt, exp_log hs.1]
  rw [ContinuousAt, ← h2, tendsto_map'_iff]
  exact Tendsto.congr (fun w => (periodic_G_e_log_exp_eq_e_w hp w).symm) h1

end covering_lift_and_add_action

open covering_lift_and_add_action Complex in
theorem main_result_local_branched_cover_decomposition : factor_through_subvariety := by
  intro Y _ q r hr hq hf
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => h.elim x⟩
  | inr h =>
  obtain ⟨y₀⟩ := h
  have := lifts_finite hr hq hf y₀
  obtain ⟨k, y, e, he, hy⟩ := finite_add_action_orbit_decomposition {G // good_element_condition_growth_sequence_moments q r y₀ G}
  have hp : ∀ i (n : ℤ) (w : ℂ), (y i).1 (w + (e i * n : ℤ) * (2 * Real.pi * I)) = (y i).1 w := fun i n w => by
    rw [← add_action_lift_eval, ((he i).2 _).2 (dvd_mul_right _ _)]
  have hq' : ∀ i, ∀ s ∈ punctured_disk (e i) r, q ((y i).1 (e i * log s)) = s ^ e i := fun i s hs => by
    rw [(y i).2.2.1 _ (e_log_mem_strip hr hs), exp_nat_mul_log_eq_pow _ hs.1]
  refine ⟨k, e, fun i s => (y i).1 (e i * log s), fun i => ⟨(he i).1, continuous_G_comp_e_log hr (y i).2.1 (hp i),
    hq' i⟩, fun x hx => existsUnique_of_exists_of_unique ?_ ?_⟩
  · have hx0 : exp (log (q x)) = q x := exp_log hx.2
    obtain ⟨G, ⟨hG, scaled_denominator_result⟩, -⟩ := unique_lift_at_point hr hq y₀ ((exp_mem_punctured_ball_iff hr).1 (hx0.symm ▸ hx)) hx0.symm
    obtain ⟨i, ⟨m, hm⟩, -⟩ := hy ⟨G, hG⟩
    have he0 : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i).1.ne'
    refine ⟨(i, exp ((log (q x) + m * (2 * Real.pi * I)) / e i)), ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [← norm_pow, ← exp_nat_mul, mul_div_cancel₀ _ he0, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hx0]
      simpa using hx.1
    · dsimp only
      rw [periodic_G_e_log_exp_eq_e_w (hp i), mul_div_cancel₀ _ he0, ← add_action_lift_eval, hm]
      exact scaled_denominator_result
  · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, hsx⟩ ⟨ht, htx⟩
    dsimp only at hs hsx ht htx
    have hst : exp (e j * log t) = exp (e i * log s) := by
      rw [exp_nat_mul_log_eq_pow _ hs.1, exp_nat_mul_log_eq_pow _ ht.1, ← hq' i s hs, ← hq' j t ht, hsx, htx]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hst
    have hw := e_log_mem_strip hr hs
    have hij : m +ᵥ y j = y i := Subtype.ext <|
      (unique_lift_at_point hr hq y₀ hw ((y i).2.2.1 _ hw)).unique
        ⟨(m +ᵥ y j).2, by rw [add_action_lift_eval, ← hm, htx, hsx]⟩ ⟨(y i).2, rfl⟩
    obtain rfl : j = i := (hy (y i)).unique ⟨m, hij⟩ ⟨0, zero_vadd _ _⟩
    obtain ⟨n, rfl⟩ := ((he j).2 m).1 hij
    have he0 : (e j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he j).1.ne'
    have hl : log t = log s + n * (2 * Real.pi * I) := mul_left_cancel₀ he0 (by rw [hm]; push_cast; ring)
    rw [← exp_log hs.1, ← exp_log ht.1, hl, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate

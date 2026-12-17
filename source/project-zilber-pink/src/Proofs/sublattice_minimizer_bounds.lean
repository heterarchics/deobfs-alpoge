module

public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace step_integral_minimizer
open valued_lattice
variable {L : Type*} [valued_complete_lattice L]

structure good_sublattice_structure (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  projection_image_open_perturbation : ∀ T c, (∀ ε > 0, ∃ S ∈ P, D1_lt_d S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def is_minimizer (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def sup_adjusted_value (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem is_minimizer.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : is_minimizer P d a S) (hS' : is_minimizer P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [valued_lattice.val_add_modular S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact valued_lattice.antisymmetry_of_val inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem nonpos_of_n_mul_bounded {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace good_sublattice_structure
variable (hd : good_sublattice_structure P d)
include hd

theorem limit_preserves_sup_adjusted_value_differentiability {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => D1_lt_d (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.projection_image_open_perturbation T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, const_integrable, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, const_integrable, h2i.trans_le hi.2⟩

theorem d_minus_a_val_bdd_above (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * lift_sum_formula L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 S, valued_complete_lattice.val_le_diameter S]

private theorem d_minus_a_val_nonempty (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem le_sup_adjusted_value (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ sup_adjusted_value P d a :=
  le_csSup (hd.d_minus_a_val_bdd_above a) ⟨S, hS, rfl⟩

private theorem lower_bound_sup_adjusted_value_differentiability {a : ℝ} {S : L} (hS : is_minimizer P d a S) :
    sup_adjusted_value P d a ≤ d S - a * val S :=
  csSup_le (d_minus_a_val_nonempty hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem approximation_by_reals (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, sup_adjusted_value P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (d_minus_a_val_nonempty hd a) (show sup_adjusted_value P d a - ε < sup_adjusted_value P d a by linarith)
  exact ⟨S, hS, h⟩

theorem antitone_of_support_function_sup_adjusted_value_differentiability_3 : Antitone (sup_adjusted_value P d) := fun a b hab ↦
  csSup_le (d_minus_a_val_nonempty hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.le_sup_adjusted_value a hS, mul_le_mul_of_nonneg_right hab (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 S)]

theorem derivative_approximation_val {a r : ℝ} (h : HasDerivAt (sup_adjusted_value P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, sup_adjusted_value P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.le_sup_adjusted_value (a + δ / 2) hS, hd.le_sup_adjusted_value (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem congruence_distance_bound {a : ℝ} (h : DifferentiableAt ℝ (sup_adjusted_value P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, sup_adjusted_value P d a - ε < d S - a * val S →
      sup_adjusted_value P d a - ε < d T - a * val T → D1_lt_d S T < η := by
  obtain ⟨ε, hε, boolean_component_weight⟩ := hd.derivative_approximation_val (a := a) (r := -deriv (sup_adjusted_value P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn nilpotent_approx_bound => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, valued_lattice.val_add_modular]
  have coprime_integer_valuation_unit := abs_le.1 (boolean_component_weight _ hu (by linarith [hd.le_sup_adjusted_value a hi, hd.sup S hS T hT]))
  have gl_inverse_right_action := abs_le.1 (boolean_component_weight _ hi (by linarith [hd.le_sup_adjusted_value a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [coprime_integer_valuation_unit.1, coprime_integer_valuation_unit.2, gl_inverse_right_action.1, gl_inverse_right_action.2]

theorem existence_of_sup_adjusted_value_differentiability {a : ℝ} (h : DifferentiableAt ℝ (sup_adjusted_value P d) a) : ∃ S, is_minimizer P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, sup_adjusted_value P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.approximation_by_reals a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, D1_lt_d (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, box_extension_bound⟩ := hd.congruence_distance_bound h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => box_extension_bound _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := valued_lattice.existence_of_phi_good_function_structure S hc
  have complex_sign_to_zmod2 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 (S n) T) hT)
  obtain ⟨h_intro_var_9, h_poly_ideal⟩ := hd.limit_preserves_sup_adjusted_value_differentiability (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := sup_adjusted_value P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (complex_sign_to_zmod2.const_mul a))
  exact ⟨T, h_intro_var_9, fun U hU => by linarith [hd.le_sup_adjusted_value a hU]⟩

theorem dense_differentiable_points : Dense {a | ∃ S, is_minimizer P d a S} := by
  have hmono : Monotone fun a => -sup_adjusted_value P d a := fun a b hab => neg_le_neg (hd.antitone_of_support_function_sup_adjusted_value_differentiability_3 hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.existence_of_sup_adjusted_value_differentiability (by simpa using ha.neg)

theorem extend_via_infimum {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, is_minimizer P d b (m b))
    (a : ℝ) : is_minimizer P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have kernel_nonzero : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [is_minimizer.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have complex_sign_to_zmod2 := valued_complete_lattice.antitone_val_tendsto_iInf hanti
  have moller_column_decomposition : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      D1_lt_d (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ complex_sign_to_zmod2.sub_const _).congr
    fun i => by rw [valued_lattice.dist_comm_modular_lattice_metric_3, valued_lattice.dist_of_le (iInf_le _ i)]
  obtain ⟨h_intro_var_9, h_poly_ideal⟩ := hd.limit_preserves_sup_adjusted_value_differentiability (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [lower_bound_sup_adjusted_value_differentiability hd (hm _ i.2.1), hd.antitone_of_support_function_sup_adjusted_value_differentiability_3 (le_of_lt i.2.2)]⟩) moller_column_decomposition
    ((tendsto_const_nhds (x := sup_adjusted_value P d a)).add (hcoe.mul complex_sign_to_zmod2))
  exact ⟨h_intro_var_9, fun U hU => by linarith [hd.le_sup_adjusted_value a hU]⟩

theorem direct_limit_exists : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, is_minimizer P d a (s a) := by
  have hG := hd.dense_differentiable_points
  have hex : ∀ b ∈ {a | ∃ S, is_minimizer P d a S}, ∃ S, is_minimizer P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, is_minimizer P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, is_minimizer P d a (s a) := fun a => by rw [hs]; exact hd.extend_via_infimum hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply valued_complete_lattice.val_ge_diameter_eq_top
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (nonpos_of_n_mul_bounded (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply valued_complete_lattice.nonpositive_implies_bot
    refine nonpos_of_n_mul_bounded (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, valued_complete_lattice.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end good_sublattice_structure
end step_integral_minimizer
end entropy_decomposition_determinant

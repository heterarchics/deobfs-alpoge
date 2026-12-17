module

public import Proofs.lipschitz_lattice_integrability
public import Proofs.lipschitz_measure_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice

variable {K : Type}

theorem ultraproduct_transfer_framework.expected_value_bound_probabilistic_independence_bounds_3 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : ultraproduct_transfer_framework ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace term_znkbkc
variable [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : term_znkbkc M hM)

theorem dg_is_bot : lower_semi_additive_function L.dg where
  bot := by rw [← map_bot L.c_of_sub_eval, L.norm_of_trivial_sub_zero]
  top := by rw [← TopHomClass.map_top L.c_of_sub_eval, L.norm_of_trivial_sub_zero]
  sub x y := by simpa using L.drop x y ∅
  rank_lower_semi_continuous := L.volume_le_of_limit

theorem evaluation_at_bot_is_bot (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.c_of_sub_eval, L.ev_nat_seq_eq]

def ev_join_meet_defect (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem quadratic_nonnegativity (s : K) (x y : L.S) : 0 ≤ L.ev_join_meet_defect s x y := by
  rw [ev_join_meet_defect, sub_nonneg, ← L.elem_val_eq s (x ⊓ y)]
  exact valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem sup_inf_val_ne_infty {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem sum_distance_bound_integrated_degree_energy {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.ev_join_meet_defect s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := sup_inf_val_ne_infty hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.ev_join_meet_defect s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.quadratic_nonnegativity _ x y)] at h
  linarith

section step_function_submodule_bounds
variable {L} {ξ : step_function_structure_entropy_decomposition_determinant L.S} {R : ℝ}

theorem dg_step_ae_finite_integrated_degree_energy_3 (h : L.integrated_degree ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((dg_is_bot L).D_measurable_along_path ξ) h).mono fun _ h => h.ne

theorem dg_step_integrable (h : L.integrated_degree ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((dg_is_bot L).D_measurable_along_path ξ).aemeasurable h

private theorem dg_step_support_subset (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.step_above_radius_is_top h, (dg_is_bot L).top]
  · simp [hξ.2 a h, (dg_is_bot L).bot]

theorem integral_dg_step_eq_total (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (h : L.integrated_degree ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integrated_degree ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (dg_step_support_subset hξ), integrated_degree,
    integral_toReal ((dg_is_bot L).D_measurable_along_path ξ).aemeasurable
      ((dg_step_ae_finite_integrated_degree_energy_3 h).mono fun _ h => h.lt_top)]

theorem total_variation_finite_of_integrable (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.integrated_degree ξ ≠ ∞ := by
  have e : L.integrated_degree ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (dg_step_support_subset hξ)).1
    int.1).lintegral_lt_top.ne

theorem total_variation_truncation_bound (A : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (ξ.is_rat_trunc A) ≤ L.integrated_degree ξ :=
  lintegral_mono fun a => by
    rw [restrict_step_eq_ite]
    split_ifs <;> simp [(dg_is_bot L).top, (dg_is_bot L).bot]

end step_function_submodule_bounds

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def approximation_step_frobenius_approximation_convergence (x : L.S) : ℝ := 𝔼 i, inner_product_form (z i) (of_submodule (L.ev (ν i) x))

def corrected_degree_def (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem is_upper_semicontinuous (hR : 0 ≤ R) (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) : lipschitz_condition_probabilistic_independence_bounds R (L.approximation_step_frobenius_approximation_convergence ν z) where
  bot := by
    have h0 : ∀ i, inner_product_form (z i) (of_submodule (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).lipschitz_function_exists hR).bot
    simp [approximation_step_frobenius_approximation_convergence, L.evaluation_at_bot_is_bot, h0]
  abs_le {V W} h := by
    have b : ∀ i, |inner_product_form (z i) (of_submodule (L.ev (ν i) W)) - inner_product_form (z i) (of_submodule (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.elem_val_eq] using ((hz i).lipschitz_function_exists hR).abs_le ((L.ev (ν i)).monotone h)
    rw [approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem ev_distance_lattice_ineq {y : M.F} (hR : 0 ≤ R) (hy : step_function_threshold_probabilistic_independence_bounds y R) (s : K) (x x' : L.S) :
    inner_product_form y (of_submodule (L.ev s x)) + inner_product_form y (of_submodule (L.ev s x')) ≤
      inner_product_form y (of_submodule (L.ev s (x ⊔ x'))) + inner_product_form y (of_submodule (L.ev s (x ⊓ x'))) + 2 * R * L.ev_join_meet_defect s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => interval_integrable_meet y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => meet_sum_inequality (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : inner_product_form y (of_submodule a) + inner_product_form y (of_submodule b) ≤ inner_product_form y (of_submodule (a ⊔ b)) + inner_product_form y (of_submodule (a ⊓ b)) := by
    simp only [hy.meet_val_sum_identity hR]
    nlinarith [valued_lattice.val_add_modular a b]
  have h₁ := (abs_le.1 ((hy.lipschitz_function_exists hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.lipschitz_function_exists hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.ev_join_meet_defect s x x' := by
    rw [ev_join_meet_defect, L.elem_val_eq]
    linarith [valued_lattice.val_add_modular a b, valued_lattice.val_add_modular x x', L.elem_val_eq s x, L.elem_val_eq s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.ev_join_meet_defect s x x' := by rw [ev_join_meet_defect, L.elem_val_eq]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem formula_integrated_degree_energy {x : L.S} (h : L.dg x ≠ ∞) :
    L.corrected_degree_def ν ϑ z x = (L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [corrected_degree_def, h]

omit [Nonempty ι] in
theorem top_eq_2 : L.corrected_degree_def ν ϑ z ⊤ = L.approximation_step_frobenius_approximation_convergence ν z ⊤ := by
  simp [corrected_degree_def, (dg_is_bot L).top]

omit [Nonempty ι] in
theorem le_integrated_degree_energy (h_threshold_pos : 0 ≤ ϑ) (x : L.S) : L.corrected_degree_def ν ϑ z x ≤ L.approximation_step_frobenius_approximation_convergence ν z x := by
  unfold corrected_degree_def
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg h_threshold_pos ENNReal.toReal_nonneg))

private theorem submodular_integrated_degree_energy (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) (x y : L.S) :
    L.corrected_degree_def ν ϑ z x + L.corrected_degree_def ν ϑ z y ≤ L.corrected_degree_def ν ϑ z (x ⊔ y) + L.corrected_degree_def ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [corrected_degree_def, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [corrected_degree_def, hy]
  obtain ⟨h₁, h₂⟩ := sup_inf_val_ne_infty hx hy
  rw [L.formula_integrated_degree_energy hx, L.formula_integrated_degree_energy hy, L.formula_integrated_degree_energy h₁, L.formula_integrated_degree_energy h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.approximation_step_frobenius_approximation_convergence ν z x + L.approximation_step_frobenius_approximation_convergence ν z y ≤
      L.approximation_step_frobenius_approximation_convergence ν z (x ⊔ y) + L.approximation_step_frobenius_approximation_convergence ν z (x ⊓ y) + 2 * R * 𝔼 i, L.ev_join_meet_defect (ν i) x y := by
    simp only [approximation_step_frobenius_approximation_convergence, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.ev_distance_lattice_ineq hR (hz i) (ν i) x y
  have hD := hν.expected_value_bound_probabilistic_independence_bounds_3 (f := fun s => L.ev_join_meet_defect s x y) (L.quadratic_nonnegativity · x y) (sum_distance_bound_integrated_degree_energy hx hy)
  have h0 := sum_distance_bound_integrated_degree_energy hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem upper_semicontinuous (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) :
    @UpperSemicontinuous L.S _ (valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.corrected_degree_def ν ϑ z) := by
  let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := L.S)
  have e : L.corrected_degree_def ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (lipschitz_envelope L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold corrected_degree_def
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (lipschitz_envelope_le_self _ N x)) h_threshold_pos.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.approximation_step_frobenius_approximation_convergence ν z x - t) / ϑ < (lipschitz_envelope L.dg N x).toReal := by
      rcases lt_or_ge ((L.approximation_step_frobenius_approximation_convergence ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.approximation_step_frobenius_approximation_convergence ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.formula_integrated_degree_energy h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ h_threshold_pos]
        linarith
      rw [← (dg_is_bot L).lipschitz_envelope_sup_equals_D x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((dg_is_bot L).lipschitz_envelope_finite N x)).1 hN⟩
    rw [div_lt_iff₀ h_threshold_pos] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg h_threshold_pos.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.is_upper_semicontinuous ν hR hz).lipschitz_bound_lipschitz_difference_bounds x y
  have b := ((dg_is_bot L).lipschitz_envelope_lipschitz N).minimizer_stability x y
  have c := ((dg_is_bot L).lipschitz_envelope_lipschitz N).minimizer_stability y x
  rw [dist_comm_modular_lattice_metric_3] at c
  change |_ - _| ≤ (R + ϑ * N) * D1_lt_d x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b h_threshold_pos.le, mul_le_mul_of_nonneg_left c h_threshold_pos.le]

private theorem finset_sum_le_ereal_mul {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem existence_of_optimal_step (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds h R ∧
      (∀ x, L.dg x ≠ ∞ → L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal ≤ inner_product_form (of_submodule x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.approximation_step_frobenius_approximation_convergence ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = inner_product_form (of_submodule (h.step a)) h := by
  have hg := L.is_upper_semicontinuous ν hR hz
  have hb : L.corrected_degree_def ν ϑ z ⊥ = 0 := by simp [corrected_degree_def, (dg_is_bot L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := valuation_bounded_step_existence (L.corrected_degree_def ν ϑ z) hb (by rw [L.top_eq_2]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.le_integrated_degree_energy h_threshold_pos.le a))
    (L.submodular_integrated_degree_energy hν hR hπ hz) (L.upper_semicontinuous h_threshold_pos hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (finset_sum_le_ereal_mul _ w fun i => L.le_integrated_degree_energy h_threshold_pos.le (S i))
        le_rfl).trans ?_
      rw [L.top_eq_2, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.top_val_eq_one hS w c x hx
  refine ⟨h, hg.step_bound_implies_property ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.top_eq_2] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.le_integrated_degree_energy h_threshold_pos.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.formula_integrated_degree_energy hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [corrected_degree_def, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.formula_integrated_degree_energy  hd).symm.trans (heq a))⟩

end term_znkbkc

end entropy_decomposition_determinant.probabilistic_independence_bounds

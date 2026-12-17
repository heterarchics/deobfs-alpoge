module

public import Proofs.bounded_path_discretization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice

variable {L : Type*} [valued_complete_lattice L]

structure lipschitz_condition_probabilistic_independence_bounds (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem step_function_threshold_probabilistic_independence_bounds.lipschitz_function_exists {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hz : step_function_threshold_probabilistic_independence_bounds z R) (hR : 0 ≤ R) :
    lipschitz_condition_probabilistic_independence_bounds R fun V => fin_sum_inclusion z (lift_equiv V) where
  bot := by rw [step_bot_eq_zero, inner_zero_right_normed_cone_structure_3]
  abs_le := fun {V W} hVW => by
    have hi := interval_integrable_meet z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := valued_lattice.val_add_modular (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left _ hVW)), by linarith⟩
    have h_matrix_eq : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) h_matrix_eq fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) h_matrix_eq ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.meet_val_sum_identity hR, hz.meet_val_sum_identity hR, abs_le]
    constructor <;> nlinarith

namespace lipschitz_condition_probabilistic_independence_bounds
variable {R : ℝ} {g : L → ℝ}

theorem lipschitz_bound_lipschitz_difference_bounds (hg : lipschitz_condition_probabilistic_independence_bounds R g) (V W : L) : |g V - g W| ≤ R * D1_lt_d V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [valued_lattice.D1_lt_d, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [valued_lattice.val_add_modular V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def codimension_irreducible_component_dimension_3 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem measure_monotone_in_upper (hg : lipschitz_condition_probabilistic_independence_bounds R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    codimension_irreducible_component_dimension_3 R g V S ≤ codimension_irreducible_component_dimension_3 R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [codimension_irreducible_component_dimension_3, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem measure_antitone_in_lower (hg : lipschitz_condition_probabilistic_independence_bounds R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    codimension_irreducible_component_dimension_3 R g V T ≤ codimension_irreducible_component_dimension_3 R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [codimension_irreducible_component_dimension_3, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem aux_at_bot_zero (hg : lipschitz_condition_probabilistic_independence_bounds R g) (V : L) : codimension_irreducible_component_dimension_3 R g V ⊥ = 0 := by
  simp [codimension_irreducible_component_dimension_3, hg.bot, valued_complete_lattice.val_bot]

private theorem exists_upper_bound_measure (hg : lipschitz_condition_probabilistic_independence_bounds R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * codimension_irreducible_component_dimension_3 R g V ⊤ ≤ ∑ i, w i * codimension_irreducible_component_dimension_3 R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((measure_antitone_in_lower hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (aux_at_bot_zero hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ codimension_irreducible_component_dimension_3 R g V (S i) := fun i h =>
      (aux_at_bot_zero hg _).ge.trans (measure_monotone_in_upper hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (measure_antitone_in_lower hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (measure_antitone_in_lower hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : lipschitz_condition_probabilistic_independence_bounds R g) (hR : 0 ≤ R) (hm : lift_sum_formula L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L)
    (hx : ∀ z, fin_sum_inclusion z x = ∑ i, w i * fin_sum_inclusion z (lift_equiv (S i)) - c * z.step_mean) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * p_adic_norm_formula x := by
  obtain ⟨V, -, hV⟩ := exists_upper_bound_measure hg n S hS w c
  have e : ∑ i, (w i : ℝ) * codimension_irreducible_component_dimension_3 R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [codimension_irreducible_component_dimension_3]; ring
  have cs : ∀ T : L, |fin_sum_inclusion (lift_equiv T) x| ≤ p_adic_norm_formula x := fun T => by
    have := step_second_moment_eq_val T ▸ (valued_complete_lattice.val_le_diameter T).trans hm.le
    exact (inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans
      (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 x) (by nlinarith [norm_nonneg_normed_cone_structure_3 (lift_equiv T)]))
  have hV' := hx (lift_equiv V)
  have hT := hx (lift_equiv ⊤)
  simp only [pairing_of_L_eq_inf_val, step_mean_eq_val, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [codimension_irreducible_component_dimension_3, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (fin_sum_inclusion (lift_equiv V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (fin_sum_inclusion (lift_equiv ⊤) x) |>.trans (cs ⊤)) hR]

theorem step_bound_implies_property (hg : lipschitz_condition_probabilistic_independence_bounds R g) {h : step_function_structure_entropy_decomposition_determinant L} (htop : g ⊤ ≤ fin_sum_inclusion (lift_equiv ⊤) h)
    (reduce_polynomial_identity_to_S : ∀ a, fin_sum_inclusion (lift_equiv (h.step a)) h ≤ g (h.step a)) : step_function_threshold_probabilistic_independence_bounds h R := by
  refine ⟨?_, fun a ha => valued_complete_lattice.nonpositive_implies_bot ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (valued_complete_lattice.val_ge_diameter_eq_top ?_).ge
    have h₁ := step_top_minus_stepped_difference_bound h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = lift_sum_formula L from rfl] at h₂
    nlinarith [reduce_polynomial_identity_to_S b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, valued_complete_lattice.val_bot] at h₁
    nlinarith [step_value_scaled_upper_bound h a, reduce_polynomial_identity_to_S a, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (h.step a)]

end lipschitz_condition_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds

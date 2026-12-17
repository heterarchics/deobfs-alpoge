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

theorem step_function_bounded_support_probabilistic_independence_bounds.lipschitz_from_holder {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hz : step_function_bounded_support_probabilistic_independence_bounds z R) (hR : 0 ≤ R) : lipschitz_condition_probabilistic_independence_bounds R fun V => inner_product_def z (is_unit_of_is_unit_submodule V) where
  bot := by simp [hz.meet_sum_expansion hR, valued_complete_lattice.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (meet_step_interval_integrable z W (-R) R).sub (meet_step_interval_integrable z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => inf_val_difference_bound (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (meet_step_interval_integrable z W _ _)
      (meet_step_interval_integrable z V _ _)] at h₁ h₂
    rw [hz.meet_sum_expansion hR, hz.meet_sum_expansion hR, abs_le]
    constructor <;> linarith

namespace lipschitz_condition_probabilistic_independence_bounds
variable {R : ℝ} {g : L → ℝ}

theorem abs_diff_le_scaled_val (hg : lipschitz_condition_probabilistic_independence_bounds R g) (V W : L) : |g V - g W| ≤ R * discr_abs_ge_one V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [val_pair_formula, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def codimension_irreducible_component_dimension_3 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem aux_monotone_in_T (hg : lipschitz_condition_probabilistic_independence_bounds R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    codimension_irreducible_component_dimension_3 R g V S ≤ codimension_irreducible_component_dimension_3 R g V T := by
  rw [codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem aux_antitone_in_V (hg : lipschitz_condition_probabilistic_independence_bounds R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    codimension_irreducible_component_dimension_3 R g V T ≤ codimension_irreducible_component_dimension_3 R g V S := by
  rw [codimension_irreducible_component_dimension_3, codimension_irreducible_component_dimension_3, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem aux_at_bot_zero (hg : lipschitz_condition_probabilistic_independence_bounds R g) (V : L) : codimension_irreducible_component_dimension_3 R g V ⊥ = 0 := by
  simp [codimension_irreducible_component_dimension_3, hg.bot, valued_complete_lattice.val_bot]

private theorem exists_lower_bound_antitone (hg : lipschitz_condition_probabilistic_independence_bounds R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * codimension_irreducible_component_dimension_3 R g V ⊤ ≤ ∑ i, w i * codimension_irreducible_component_dimension_3 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, exists_orthogonal_nilpotent_element⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => exists_orthogonal_nilpotent_element m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ codimension_irreducible_component_dimension_3 R g (S k) (S i) := fun i hi =>
      (hg.aux_at_bot_zero (S k)).ge.trans (hg.aux_monotone_in_T bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → codimension_irreducible_component_dimension_3 R g (S k) ⊤ ≤ codimension_irreducible_component_dimension_3 R g (S k) (S i) := fun i hi =>
      hg.aux_antitone_in_V le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * codimension_irreducible_component_dimension_3 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * codimension_irreducible_component_dimension_3 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : codimension_irreducible_component_dimension_3 R g ⊥ ⊤ ≤ 0 := (hg.aux_antitone_in_V le_top le_rfl).trans (hg.aux_at_bot_zero ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.aux_antitone_in_V le_top bot_le) (w i).coe_nonneg

theorem bound (hg : lipschitz_condition_probabilistic_independence_bounds R g) (hR : 0 ≤ R) (hm : top_val L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ z, inner_product_def z x = ∑ i, w i * inner_product_def z (is_unit_of_is_unit_submodule (S i)) - c * z.step_mean) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * hermitian_norm x := by
  obtain ⟨V, hV⟩ := hg.exists_lower_bound_antitone hS w c
  have mollified_bound : ∀ U : L, |inner_product_def (is_unit_of_is_unit_submodule U) x| ≤ hermitian_norm x := fun U => by
    refine (inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans (mul_le_of_le_one_left (sup_det_nonneg x) ?_)
    rw [← sq_le_one_iff₀ (sup_det_nonneg _), norm_sq_of_L_eq_val, ← hm]
    exact val_le_top U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (mollified_bound V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (mollified_bound ⊤)).1 hR
  simp only [hx, pairing_of_L_eq_inf_val, mass_of_L_eq_val, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [codimension_irreducible_component_dimension_3, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem auxiliary_bound_via_step (hg : lipschitz_condition_probabilistic_independence_bounds R g) {h : step_function_structure_entropy_decomposition_determinant L} (htop : g ⊤ ≤ inner_product_def (is_unit_of_is_unit_submodule ⊤) h)
    (reduce_polynomial_identity_to_S : ∀ a, inner_product_def (is_unit_of_is_unit_submodule (h.step a)) h ≤ g (h.step a)) : step_function_bounded_support_probabilistic_independence_bounds h R := by
  refine ⟨?_, fun a ha => valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_2 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (valued_complete_lattice.val_ge_max_implies_top ?_).ge
    have h₁ := energy_difference_bound h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (top_val L - val (h.step a)) := by
      rw [top_val] at *
      linarith [reduce_polynomial_identity_to_S a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := step_val_mul_le_energy h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, valued_complete_lattice.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [reduce_polynomial_identity_to_S a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end lipschitz_condition_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds

module

public import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

structure distinguished_subset {L : Type*} [valued_complete_lattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, valued_lattice.D1_lt_d a b < ε) → a ∈ 𝒟

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem product_interval_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    (joint_step_measure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_measure_marginal_fst, joint_cdf_quadrant_formula, rel]

theorem rel_map_triangle_inequality (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (joint_step_measure x y) :=
    ((fst_memLp_two_product_measure x y).sub (snd_memLp_two_product_measure x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [integral_distance_squared_formula, ← product_interval_formula]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem step_val_approximation_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := valued_complete_lattice.antitone_val_tendsto_iInf hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end step_function_structure_entropy_decomposition_determinant

namespace distinguished_subset
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {𝒟 : Set L} (h : distinguished_subset 𝒟)
include h

theorem sup_of_D_members_in_D {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.iSup_approx_by_finset a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [dist_comm_modular_lattice_metric_3, dist_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem iInf_in_D {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.iInf_approx_by_finset a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [dist_of_le (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem zero_step_in_distinguished_subset (t : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).step t ∈ 𝒟 := by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_step_eq_apply (c : ℝ≥0) {x : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact h.zero_step_in_distinguished_subset t
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
    exact hx _

theorem add_step_in_D {x y : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D, iInf_subtype']
  exact h.iInf_in_D fun _ => h.sup_of_D_members_in_D fun b => h.inf _ (hx b) _ (hy _)

theorem isClosed_D_step_set : IsClosed {y : step_function_structure_entropy_decomposition_determinant L | ∀ t, y.step t ∈ 𝒟} :=
  step_function_structure_entropy_decomposition_determinant.step_membership_closed_set fun a ha => h.lim a ha
end distinguished_subset

end entropy_decomposition_determinant

module
public import Proofs.field_element_sum_def
public import Proofs.field_isometry_surjection
public import Proofs.galois_ideal_short_vector
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
public import Proofs.scaled_valuation
public import Proofs.entropy_energy_lower_bound
public import Proofs.field_ext_property
public import Proofs.stochastic_independence
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open Classical in
theorem main_inequality_bound_entropy_energy_bounds {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) {Γ Δ : Type} {W₀ : saturation_set → Γ} {Z : saturation_set → Δ}
    (hW : Loc W₀) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (sep_implies_finite : Indep W₀ Z) (ν : h.geometric_data) {P₁ P₂ : Finset (transcendental_witness L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : transcendental_witness L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t p))
    (ht : ∀ p ∈ ν.supp, is_nonpositive_on_special_set (t p) ∧ field_surj_onto h (t p) ∧ stabilizer_of_coloring W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_f_prime_ne_zero : F'.step_mean = 0) (h_nonpos_special_3 : is_nonpositive_on_special_set F')
    (h_stabilizer_fixed_point_4 : stabilizer_of_coloring W₀ F') {Λ : ℝ} (hΛ : p_adic_norm_formula F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y) (h_dist_bound_21 : dist y ŷ ≤ E)
    (h_nonpositive_on_set_2 : is_nonpositive_on_special_set ŷ) (step_mean_zero_4 : ŷ.step_mean = 0) (stabilizer_fixed_pt_3 : stabilizer_of_coloring W₀ ŷ) (hU : h.corrected_integral_def ν y ≤ U)
    (h_witness_62 : is_nonpositive_on_special_set S) (hS0 : S.step_mean = 0) (map_c4_c6 : stabilizer_of_coloring Z S)
    (h_pair_7 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_kappa_ge_one : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * supported_by_K_only ^ 3 * R * Real.log (100 * supported_by_K_only * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * supported_by_K_only * (E + κ) * h.weighted_log_distance ν := by
  obtain ⟨g, I₀, J₀, hIJ, h_weight_bounded_2, divisibility_prop⟩ := renaming_stabilizer_and_projections.exists_disjoint_pair sep_implies_finite
  have h_red : ∀ x : h.W.M.F, p_adic_norm_formula (g • x) = p_adic_norm_formula x := fun x => by
    unfold p_adic_norm_formula
    conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 g]
    exact _root_.dist_smul g x 0
  have log_height_rational_bound : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 (g • x) := fun hx =>
    ⟨is_rat_invariant_under_group h hx g, Ext.finite_step_range_condition.field_ext_property_implies (is_rat_invariant_under_group h hx g).fin⟩
  have existence_special_eigenvector : ∀ p ∈ ν.supp, is_nonpositive_on_special_set (g • t p) ∧ field_surj_onto h (g • t p) ∧ stabilizer_of_coloring (loc_action g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (smul_F_eq_F_move (W := h.W) g hx).symm
  have h_inverse_transpose : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have exists_rat_bound : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := h_pair_7
    exact ⟨g • S₁, (log_height_rational_bound h1).1, (log_height_rational_bound h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have obtain_f_parts : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (log_height_rational_bound h1).1, (log_height_rational_bound h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := main_lower_bound_theorem_entropy_energy_bounds h hL (hW.loc_action g) (one_point_weighted_sum_probabilistic_independence_bounds.loc_action g) (sep_implies_finite.loc_action g) h_weight_bounded_2 divisibility_prop hIJ (scaled_valuation_def h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) existence_special_eigenvector h_inverse_transpose ((group_action_preserves_components g F').2.trans h_f_prime_ne_zero) (h_nonpos_special_3.g g)
    (h_stabilizer_fixed_point_4.smul g) ((h_red F').trans_le hΛ) (log_height_rational_bound hy).1 (log_height_rational_bound hy).2 ((_root_.dist_smul g y ŷ).trans_le h_dist_bound_21)
    (h_nonpositive_on_set_2.g g) ((group_action_preserves_components g ŷ).2.trans step_mean_zero_4) (stabilizer_fixed_pt_3.smul g) ((scaled_valuation_eval_eq h ν t hn g hy.fin).trans_le hU)
    (h_witness_62.g g) ((group_action_preserves_components g S).2.trans hS0) (map_c4_c6.smul g) exists_rat_bound obtain_f_parts hR hB hB₁ hE hκ h_kappa_ge_one hρ
  have e1 : ∀ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (g • ŷ ⊞₂ g • S) ((scaled_valuation_def h ν t g).n p) =
      h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← smul_add_distributive]
    show _ * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (g • (ŷ ⊞₂ S)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (g • t p)) = _
    rw [transfer_construction_under_lift, hn p hp']
  have e2 : ∀ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (a * (fin_sum_inclusion (g • ŷ ⊞₂ g • S) (g • F') + p_adic_norm_formula (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.normalized_log_norm_field_ext_galois_submodule p * (a * (fin_sum_inclusion (ŷ ⊞₂ S) F' + p_adic_norm_formula (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← smul_add_distributive, smul_preserves_distance, h_red]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, scaled_valuation_norm_eq h ν t hn g] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form

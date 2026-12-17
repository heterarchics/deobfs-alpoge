module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule
public import Proofs.witt_ideal_properties
public import Proofs.over_predicate_witt_ring
public import Proofs.supported_finsupp_span
public import Proofs.reindex_support_linear_map

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.finsupp_indicator_and_diagonal_map

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem neg_seq_preserves_property {w : ℕ → ℤ} {B : cost_structure p m} (h : X.SubmoduleExpression w B) : X.SubmoduleExpression (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ supported_submodule_module_map_teichmuller p m {l | (-k) l = w l} := by
    refine le_trans hk (span_mono_2 ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold equivariant_zeta_structure.divisibility_condition_algebra at h2 ⊢
  have h3 := equivariant_zeta_structure.neg_index_preserves_relation h2
  rwa [neg_neg] at h3

def finset_indicator_sum (s : Finset ℕ) : finsupp_zmod_p_pow p m := ∑ l ∈ s, (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)

theorem finset_indicator_at_member {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (finset_indicator_sum s : finsupp_zmod_p_pow p m) a = 1 := by
  unfold finset_indicator_sum
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem finset_indicator_in_support_set (s : Finset ℕ) : (finset_indicator_sum s : finsupp_zmod_p_pow p m) ∈ supported_submodule_module_map_teichmuller p m (s : Set ℕ) := by
  unfold finset_indicator_sum
  exact Submodule.sum_mem _ fun l hl => single_mem_supported_2 (Finset.mem_coe.2 hl)

theorem finset_indicator_satisfies_X (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.SubmoduleExpression k (q0_pow_2b_minus_1 (finset_indicator_sum s : finsupp_zmod_p_pow p m)) := by
  have hB : (q0_pow_2b_minus_1 (finset_indicator_sum s : finsupp_zmod_p_pow p m)).FG := Submodule.fg_span_singleton _
  have hle : q0_pow_2b_minus_1 (finset_indicator_sum s : finsupp_zmod_p_pow p m) ≤ supported_submodule_module_map_teichmuller p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (finset_indicator_in_support_set s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact equivariant_zeta_structure.SubmoduleExpression.of_constant_weight hB (c := 0) (le_trans hle (span_mono_2 fun l _ => by simp))
  | add f g hf hg =>
    have h := equivariant_zeta_structure.SubmoduleExpression.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.SubmoduleExpression (Finsupp.single a (1 : ℤ)) (q0_pow_2b_minus_1 (finset_indicator_sum s : finsupp_zmod_p_pow p m)) :=
        equivariant_zeta_structure.SubmoduleExpression.k_condition_implies_w_condition hB (X.unit_entry_implies_divisibility (finset_indicator_at_member ha))
      induction c using Int.induction_on with
      | zero => simpa using equivariant_zeta_structure.SubmoduleExpression.of_constant_weight hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (span_mono_2 fun l _ => by simp))
      | succ n ih =>
        have h := equivariant_zeta_structure.SubmoduleExpression.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := equivariant_zeta_structure.SubmoduleExpression.add ih (neg_seq_preserves_property X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine equivariant_zeta_structure.SubmoduleExpression.of_constant_weight hB (c := 0) (le_trans hle (span_mono_2 fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def diag_linear_map (v : finsupp_zmod_p_pow p m) : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem diag_linear_map_applied_to_indicator (v : finsupp_zmod_p_pow p m) : diag_linear_map v (finset_indicator_sum v.support) = v := by
  unfold diag_linear_map finset_indicator_sum
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem diag_linear_map_satisfies (v : finsupp_zmod_p_pow p m) (w : ℕ → ℤ) : weight_preserving (diag_linear_map v) w w := by
  intro l
  unfold diag_linear_map
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem satisfies_x (v : finsupp_zmod_p_pow p m) (k : ℕ →₀ ℤ) : X.divisibility_condition_algebra k (q0_pow_2b_minus_1 v) := by
  have h := equivariant_zeta_structure.SubmoduleExpression.map (finset_indicator_satisfies_X X v.support k) (diag_linear_map_satisfies v k)
  rw [Submodule.map_span, Set.image_singleton, diag_linear_map_applied_to_indicator] at h
  exact equivariant_zeta_structure.SubmoduleExpression.w_condition_implies_k_condition h

theorem zeta_multiplicativity (k : ℕ →₀ ℤ) (w : finsupp_zmod_p_pow p m) (j : ℕ) : eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => X.ζ (span_scaled_element w j) := by
  have h := satisfies_x X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold equivariant_zeta_structure.divisibility_condition_algebra at h
  unfold span_scaled_element
  exact h

end spectral_character_approximation.cone_evaluation_bounds.finsupp_indicator_and_diagonal_map

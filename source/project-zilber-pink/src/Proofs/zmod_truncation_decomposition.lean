module

public import Proofs.zeta_subgroup_relations
public import Proofs.hyperplane_complement
import Proofs.zmod_prime_power_divisibility

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

abbrev p_m_module_generator (p m : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) m ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) 1

theorem p_m_generator_fg : (p_m_module_generator p m).FG := (is_fg_module_map_teichmuller_3 _ _).sup (is_fg_module_map_teichmuller_3 _ _)

omit [Fact p.Prime] in
theorem element_in_span_singleton (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : height_inv_real_le_two a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem trunc_le_hyp_bound {a b : ℕ} (h : a ≠ b) (i : ℕ) : height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m) i ≤ hyp 1 b :=
  (element_in_span_singleton _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero.2 (Finsupp.single_eq_of_ne' h)

theorem trunc_zero_one_disjoint (i i' : ℕ) : Disjoint (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) i) (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) i') :=
  (isCompl_span_singleton_hyp 1 0).disjoint.mono (element_in_span_singleton _ i) (trunc_le_hyp_bound one_ne_zero i')

theorem trunc_sup_decomposition :
    height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1) =
    p_m_module_generator p m ⊔ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (m + 1) := by
  rw [p_m_module_generator, sup_right_comm, sup_eq_right.2 (divisibility_property_implication _ m.le_succ), succ_eq_span_singleton_module_map_teichmuller_3, succ_eq_span_singleton_module_map_teichmuller_3, height_inv_real_le_two,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem trunc_inf_decomposition :
    height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊓ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1) =
    p_m_module_generator p m ⊓ height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (m + 1))) ^ m • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) =
      (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0 := by
    rw [smul_add, smul_smul, ← pow_succ', box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, zero_smul, add_zero]
  rw [p_m_module_generator, sup_inf_assoc_of_le _ (divisibility_property_implication _ m.le_succ), (trunc_zero_one_disjoint _ _).symm.eq_bot, sup_bot_eq,
    succ_eq_span_singleton_module_map_teichmuller_3, succ_eq_span_singleton_module_map_teichmuller_3, height_inv_real_le_two, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (box_submodule_divisibility.pow_dvd_mul_iff_pow_sub_dvd le_rfl m a).1
    (box_submodule_divisibility.p_pow_divides_iff_zero.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F} (h : zeta_modular_properties m κ ζ)
include h

theorem zeta_sup_additivity : ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) m) ⊞₂ ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) 1) = ζ (p_m_module_generator p m) :=
  h.zeta_disjoint_join (.inl (is_fg_module_map_teichmuller_3 _ _)) (.inl (is_fg_module_map_teichmuller_3 _ _)) (trunc_zero_one_disjoint _ _)

theorem zeta_sup_add_decomposition :
    ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (m + 1)) ⊞₂ ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1)) =
    ζ (p_m_module_generator p m) ⊞₂ ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (is_fg_module_map_teichmuller_3 _ _)) (.inl (is_fg_module_map_teichmuller_3 _ _)), trunc_sup_decomposition, trunc_inf_decomposition,
    ← h.mod _ _ (.inl p_m_generator_fg) (.inl (is_fg_module_map_teichmuller_3 _ _))]

theorem zeta_triple_condition {l : ℕ} (hl : l = 0 ∨ l = 1) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l) (m + 1))) (ζ (hyp 1 l)) (ζ (p_m_module_generator p m)) := by
  refine h.transitive_via (is_fg_module_map_teichmuller_3 _ _) (hyp_satisfies_property 1 l) (by rw [succ_eq_span_singleton_module_map_teichmuller_3]; exact isCompl_span_singleton_hyp 1 l) (.inl p_m_generator_fg)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (divisibility_property_implication _ m.le_succ))
      (le_inf le_sup_right (trunc_le_hyp_bound one_ne_zero 1))
  · rw [sup_comm (p_m_module_generator p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (trunc_le_hyp_bound zero_ne_one m))
      (le_inf le_sup_right (divisibility_property_implication _ (by omega)))

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta

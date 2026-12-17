module

public import Proofs.zeta_map_complementary_subgroups
public import Proofs.co_ideal_hyperplane_complement
import Proofs.zmod_prime_pow_divisibility

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

abbrev p_m_module_generator (p m : ℕ) : cost_structure p m := span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) m ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) 1

theorem p_m_generator_fg : (p_m_module_generator p m).FG := (component_is_fg _ _).sup (component_is_fg _ _)

omit [Fact p.Prime] in
theorem module_elem_le_span (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : span_scaled_element a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem distinct_basis_elem_bound {a b : ℕ} (h : a ≠ b) (i : ℕ) : span_scaled_element (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m) i ≤ hyp 1 b :=
  (module_elem_le_span _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero.2 (by simp [h])))

theorem basis_zero_one_disjoint (i i' : ℕ) : Disjoint (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) i) (span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) i') :=
  (span_compl_hyp (1 : transfer_structure_congruence p m) 0).disjoint.mono (module_elem_le_span _ i) (distinct_basis_elem_bound one_ne_zero i')

theorem sup_decompose_m_plus_one : span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1) =
    p_m_module_generator p m ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1) := by
  rw [p_m_module_generator, sup_right_comm, sup_eq_right.2 (monotone_module_map_teichmuller _ m.le_succ), succ_eq_span_singleton_module_map_teichmuller_2, succ_eq_span_singleton_module_map_teichmuller_2, span_scaled_element, Nat.add_sub_cancel]
  have self := fun v : localization_at_prime_derivation_existence_localization p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem inf_decompose_m_plus_one : span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) (m + 1) ⊓ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1) =
    p_m_module_generator p m ⊓ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1) := by
  rw [p_m_module_generator, sup_inf_assoc_of_le _ (monotone_module_map_teichmuller _ m.le_succ), (basis_zero_one_disjoint (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (monotone_module_map_teichmuller _ m.le_succ) ?_)
  · rw [succ_eq_span_singleton_module_map_teichmuller_2, succ_eq_span_singleton_module_map_teichmuller_2]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero.1 (distinct_basis_elem_bound zero_ne_one (m + 1) (succ_eq_span_singleton_module_map_teichmuller_2 (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (box_submodule_divisibility.dvd_prime_pow_mul_cancel le_rfl m c).1 (box_submodule_divisibility.prime_pow_modulus_divides_iff_zero.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [succ_eq_span_singleton_module_map_teichmuller_2, span_scaled_element, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, _root_.zero_smul, add_zero]

variable {M : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {ζ : cost_structure p m → M.F} (h : zeta_modular_properties m κ ζ)
include h

theorem zeta_sup_additivity : ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) m) ⊞₂ ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) 1) = ζ (p_m_module_generator p m) :=
  h.zeta_map_disjoint_add (.inl (component_is_fg _ _)) (.inl (component_is_fg _ _)) (basis_zero_one_disjoint _ _)

theorem zeta_sup_additivity_m_plus_one : ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1)) ⊞₂ ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + (p ^ m : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1) (m + 1)) =
    ζ (p_m_module_generator p m) ⊞₂ ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (component_is_fg _ _)) (.inl (component_is_fg _ _)), h.mod _ _ (.inl p_m_generator_fg) (.inl (component_is_fg _ _)), sup_decompose_m_plus_one,
    inf_decompose_m_plus_one]

theorem zeta_triple_relation_l {l : ℕ} (hl : l = 0 ∨ l = 1) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds l) (m + 1))) (ζ (hyp 1 l)) (ζ (p_m_module_generator p m)) := by
  rw [succ_eq_span_singleton_module_map_teichmuller_2]
  refine h.step_bound_transfer (Submodule.fg_span_singleton _) (hyp_preserves_fg 1 l) (span_compl_hyp 1 l) (.inl p_m_generator_fg)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (module_elem_le_span _ _)) (le_inf le_sup_right (distinct_basis_elem_bound one_ne_zero _))
  · rw [sup_comm (p_m_module_generator p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (distinct_basis_elem_bound zero_ne_one _)) (le_inf le_sup_right (module_elem_le_span _ _))

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta

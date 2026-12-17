module

public import Proofs.submodule_index_structure

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.co_ideal_hyperplane_decomposition
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Finsupp.supported _ _ s

theorem hyp_one_eq_compl_singleton (a : ℕ) : hyp (1 : transfer_structure_congruence p m) a = co p m {a}ᶜ := by
  rw [co, Finsupp.supported_eq_span_single]; rfl

theorem span_singleton_eq_co_singleton (a : ℕ) : Submodule.span _ {(single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem mem_hyperplane_iff_eval_zero {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ hyp (1 : transfer_structure_congruence p m) a ↔ v a = 0 := by
  simp [hyp_one_eq_compl_singleton, Finsupp.mem_supported']

theorem co_finset_fg (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem co_finite_compl_is_principal {s : Set ℕ} (hs : sᶜ.Finite) : admissible_subgroup_condition (co p m s) := by
  rw [admissible_subgroup_condition, ← Nat.cofinite_eq_atTop]
  exact mem_of_superset hs.compl_mem_cofinite fun l hl =>
    show single_finsupp_probabilistic_independence_bounds l ∈ co p m s from Finsupp.single_mem_supported _ _ (by simpa using hl)

theorem co_compl_is_compl_pair (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
    rw [co, co, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩

theorem span_v_compl_hyp {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) :
    IsCompl (Submodule.span _ {v}) (hyp (1 : transfer_structure_congruence p m) a) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [(by simpa [h] using mem_hyperplane_iff_eval_zero.1 hw' : c = 0)]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨w a, rfl⟩, _,
      mem_hyperplane_iff_eval_zero.2 (by simp [h]), add_sub_cancel _ w⟩

theorem hyp_one_is_principal (a : ℕ) : admissible_subgroup_condition (hyp (1 : transfer_structure_congruence p m) a) :=
  hyp_one_eq_compl_singleton a ▸ co_finite_compl_is_principal (by simp)

def lift_equiv (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ :=
  k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem alg_indep_vanishing_implies_zero (k : ℕ →₀ ℤ) : lift_equiv k 0 = 0 := by
  ext; simp [lift_equiv]

theorem indicator_at_nonzero_eval (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) :
    lift_equiv k c l = if k l = c then 1 else 0 := by
  by_cases h : k l = c <;> simp [lift_equiv, h, hc]

theorem indicator_delta_left (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • lift_equiv k c = k := by
  ext l
  rw [Finsupp.finset_sum_apply]
  by_cases h0 : k l = 0
  · exact (Finset.sum_eq_zero fun c _ => by simp [lift_equiv, h0]).trans h0.symm
  · rw [Finset.sum_eq_single_of_mem (k l) (hs (Finsupp.mem_frange.2 ⟨h0, l, rfl⟩))
      fun c _ hc => by simp [lift_equiv, Ne.symm hc]]
    simp [lift_equiv, h0]

theorem complement_level_set_sup (k : ℕ →₀ ℤ) (c : ℤ) :
    co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]; congr; ext; simp

theorem decompose_by_level_set {k : ℕ →₀ ℤ} {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  conv_lhs => rw [e]
  refine iSup_le fun c' => ?_
  rcases eq_or_ne c' c with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _
      (Finsupp.supported_mono fun _ hl => Eq.trans_ne hl h))

end entropy_decomposition_determinant.module_map_teichmuller.co_ideal_hyperplane_decomposition

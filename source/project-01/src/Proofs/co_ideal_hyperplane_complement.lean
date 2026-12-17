module

public import Proofs.submodule_index_structure

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.co_ideal_hyperplane_decomposition
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : cost_structure p m := Finsupp.supported _ _ s

theorem hyp_singleton_complement (a : ℕ) : hyp (1 : transfer_structure_congruence p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem span_singleton_eq_co_singleton (a : ℕ) : Submodule.span _ {(single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem mem_hyperplane_iff_eval_zero {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ hyp (1 : transfer_structure_congruence p m) a ↔ v a = 0 := by
  simp [hyp_singleton_complement, Finsupp.mem_supported']

theorem co_finset_fg (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem cofinite_set_co_ideal_eventually_in_submodule {s : Set ℕ} (hs : sᶜ.Finite) : eventually_in_submodule (co p m s) := by
  rw [eventually_in_submodule, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem co_compl_is_compl (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

theorem span_one_compl_hyperplane {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyp (1 : transfer_structure_congruence p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using mem_hyperplane_iff_eval_zero.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (mem_hyperplane_iff_eval_zero.2 (by simp [h]))

theorem hyperplane_eventually_in_submodule (a : ℕ) : eventually_in_submodule (hyp (1 : transfer_structure_congruence p m) a) := hyp_singleton_complement (p := p) (m := m) a ▸ cofinite_set_co_ideal_eventually_in_submodule (by simp)

def is_unit_of_is_unit_submodule (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem indicator_zero_is_zero (k : ℕ →₀ ℤ) : is_unit_of_is_unit_submodule k 0 = 0 := by
  ext l
  simp [is_unit_of_is_unit_submodule]

theorem indicator_nonzero_eval (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : is_unit_of_is_unit_submodule k c l = if k l = c then 1 else 0 := by
  rw [is_unit_of_is_unit_submodule, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sum_ite_eq_left (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • is_unit_of_is_unit_submodule k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [is_unit_of_is_unit_submodule, h]
  · intro c _ hc
    simp [is_unit_of_is_unit_submodule, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem co_complement_sup_decomposition (k : ℕ →₀ ℤ) (c : ℤ) : co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem submodule_split_by_level_sets {k : ℕ →₀ ℤ} {N : cost_structure p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end entropy_decomposition_determinant.module_map_teichmuller.co_ideal_hyperplane_decomposition

module

public import Proofs.equiv_group_action_support

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m a b : ℕ}

def a1_2 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem indicator_pair_eq (h : a ≠ b) (l : ℕ) : a1_2 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [a1_2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega
theorem span_of_pair_from_indicator (h : a ≠ b) : level_set_submodule p m (a1_2 a b) 1 = .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} := by
  rw [level_set_submodule, Finsupp.supported_eq_span_single, show {l | a1_2 a b l = 1} = {a, b} from
    Set.ext fun l => by simp [indicator_pair_eq h, or_iff_not_imp_left], Set.image_pair]

theorem neg_invariant_teichmuller_bernstein_twists (v : finsupp_zmod_p_pow p m) : q0_pow_2b_minus_1 (-v) = q0_pow_2b_minus_1 v := by
  rw [q0_pow_2b_minus_1, ← Set.neg_singleton, Submodule.span_neg]
theorem witt_poly_step_fg (i : ℕ) (s : ZMod (p ^ (m + 1))) : (build_lattice_element i a b s).FG := by
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem span_pair_fg (v w : finsupp_zmod_p_pow p m) : (Submodule.span _ {v, w} : cost_structure p m).FG := by
  exact Submodule.fg_span (Set.toFinite _)
theorem le_span_pair (i : ℕ) (s : ZMod (p ^ (m + 1))) : build_lattice_element i a b s ≤ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} := by
  have ha : single_finsupp_probabilistic_independence_bounds a ∈ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} : cost_structure p m) := Submodule.subset_span (by simp)
  have hb : single_finsupp_probabilistic_independence_bounds b ∈ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} : cost_structure p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (nsmul_mem hb _))
theorem eq_at_zero_one {g : transfer_structure_congruence p m} (h₀ : probabilistic_independence_bounds.no_bad_pair_up_to_r g 0 = single_finsupp_probabilistic_independence_bounds a) (h₁ : probabilistic_independence_bounds.no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds b)
    (s : ZMod (p ^ (m + 1))) :
    span_two_element_submodule g s = build_lattice_element 0 a b s := by
  simp [span_two_element_submodule, build_lattice_element, h₀, h₁, Submodule.span_insert]

theorem hyp_one_join_span_eq_top [Fact p.Prime] : hyp 1 a ⊔ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} = (⊤ : cost_structure p m) := by
  refine top_unique ((isCompl_span_singleton_hyp (1 : transfer_structure_congruence p m) a).symm.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
theorem hyp_one_meet_span_eq [Fact p.Prime] (h : a ≠ b) :
    hyp 1 a ⊓ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} = (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds b) : cost_structure p m) := by
  rw [Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne h))),
    show Submodule.span _ {single_finsupp_probabilistic_independence_bounds a} ⊓ hyp 1 a = ⊥ from (isCompl_span_singleton_hyp (1 : transfer_structure_congruence p m) a).inf_eq_bot,
    sup_bot_eq]

private theorem preserves_join_teichmuller_bernstein_twists (g : transfer_structure_congruence p m) (N N' : cost_structure p m) : cyclic_permutation g (N ⊔ N') = cyclic_permutation g N ⊔ cyclic_permutation g N' :=
  Submodule.map_sup _ _ _

theorem unit_scaling_equivariance (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    cyclic_permutation (modify_at_index b u) (build_lattice_element i a b s) = build_lattice_element i a b (s * u.1) := by
  rw [build_lattice_element, build_lattice_element, preserves_join_teichmuller_bernstein_twists, equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, map_nsmul, map_nsmul, map_add, map_smul, scale_fixes_other_single u h,
    scale_single_at_b, smul_smul, smul_comm (p ^ (i + 1)) u.1]
  exact congrArg (_ ⊔ ·) (Submodule.span_singleton_smul_eq u.isUnit _)

def def_g_ab (p m a b : ℕ) : transfer_structure_congruence p m := unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * modify_at_index b (-1)
theorem g_ab_maps_a (h : a ≠ b) : (def_g_ab p m a b).1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a + single_finsupp_probabilistic_independence_bounds b := by
  rw [def_g_ab, transfer_structure_congruence.mul_apply_compose, scale_fixes_other_single _ h, erase_single_index, Finsupp.erase_single_ne h]
theorem negation_property_of_map (h : a ≠ b) : (def_g_ab p m a b).1 (single_finsupp_probabilistic_independence_bounds b) = -single_finsupp_probabilistic_independence_bounds b := by
  rw [def_g_ab, transfer_structure_congruence.mul_apply_compose, scale_single_at_b, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
    erase_fixes_other_single _ h.symm]
theorem zero_index_action (h : a ≠ b) : cyclic_permutation (def_g_ab p m a b) (build_lattice_element 0 a b 1) = build_lattice_element 0 a b 0 := by
  rw [build_lattice_element, build_lattice_element, preserves_join_teichmuller_bernstein_twists, equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, map_nsmul, map_nsmul, map_add, map_smul, g_ab_maps_a h, negation_property_of_map h,
  one_smul, add_neg_cancel_right, zero_smul, add_zero, smul_neg, neg_invariant_teichmuller_bernstein_twists]
theorem relation_holds_for_map (h : a ≠ b) : level_set_preservation_module_map_teichmuller (def_g_ab p m a b) (a1_2 a b) (a1_2 a b) := by
  refine (erase_relation ?_).mul (scale_relation _ b _)
  rw [Finsupp.erase_single_ne h, show a1_2 a b a = 1 by simp [indicator_pair_eq h], span_of_pair_from_indicator h]
  exact Submodule.subset_span (by simp)

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists

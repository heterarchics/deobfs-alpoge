module

public import Proofs.level_set_module_maps

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m a b : ℕ}

def a1_2 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem finsupp_pair_indicator_eval (h : a ≠ b) (l : ℕ) : a1_2 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [a1_2, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem span_of_indicator_pair (h : a ≠ b) : level_set_submodule p m (a1_2 a b) 1 = .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} := by
  have : {l | a1_2 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, finsupp_pair_indicator_eval h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [level_set_submodule, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem teichmuller_negation_invariance (v : localization_at_prime_derivation_existence_localization p m) : card_product_bound_T (-v) = card_product_bound_T v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem teichmuller_unit_scalar_invariance {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : localization_at_prime_derivation_existence_localization p m) : card_product_bound_T (n • u • v) = card_product_bound_T (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem witt_poly_step_fg (i : ℕ) (s : ZMod (p ^ (m + 1))) : (weighted_root_sum i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem span_two_elements_fg (v w : localization_at_prime_derivation_existence_localization p m) : (Submodule.span _ {v, w} : cost_structure p m).FG := Submodule.fg_span (Set.toFinite _)
theorem f_le_span_of_two (i : ℕ) (s : ZMod (p ^ (m + 1))) : weighted_root_sum i a b s ≤ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} := by
  have ha : single_finsupp_probabilistic_independence_bounds a ∈ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} : cost_structure p m) := Submodule.subset_span (by simp)
  have hb : single_finsupp_probabilistic_independence_bounds b ∈ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} : cost_structure p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem eval_eq_zero {g : transfer_structure_congruence p m} (h₀ : probabilistic_independence_bounds.adjugate_matrix_from_b g 0 = single_finsupp_probabilistic_independence_bounds a) (h₁ : probabilistic_independence_bounds.adjugate_matrix_from_b g 1 = single_finsupp_probabilistic_independence_bounds b) (s : ZMod (p ^ (m + 1))) :
    span_two_element_submodule g s = weighted_root_sum 0 a b s := by
  rw [span_two_element_submodule, weighted_root_sum, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem hyp_one_sup_span_eq_top [Fact p.Prime] : hyp 1 a ⊔ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} = (⊤ : cost_structure p m) :=
  top_le_iff.1 ((span_compl_hyp (1 : transfer_structure_congruence p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [eval_one_eq_basis])) _))
theorem hyp_one_inf_span_eq_line [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b} = (card_product_bound_T (single_finsupp_probabilistic_independence_bounds b) : cost_structure p m) := by
  have le : (card_product_bound_T (single_finsupp_probabilistic_independence_bounds b) : cost_structure p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (hyperbolic_fixed_point.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← eval_one_eq_basis a, (span_compl_hyp (1 : transfer_structure_congruence p m) a).inf_eq_bot, sup_bot_eq]

theorem mul_unit_scalar (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    sigma_fst_is_type_fn (modify_at_index b u) (weighted_root_sum i a b s) = weighted_root_sum i a b (s * u.1) := by
  rw [weighted_root_sum, weighted_root_sum, sigma_fst_is_type_fn, Submodule.map_sup, ← sigma_fst_is_type_fn, ← sigma_fst_is_type_fn, equiv_map_commute, equiv_map_commute, map_nsmul, map_nsmul, map_add, map_smul, modify_at_index_single_b,
    modify_at_index_single_other u h, teichmuller_unit_scalar_invariance u.isUnit, smul_smul]

def def_g_ab (p m a b : ℕ) : transfer_structure_congruence p m := elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * modify_at_index b (-1)
theorem g_ab_maps_a (h : a ≠ b) : (def_g_ab p m a b).1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a + single_finsupp_probabilistic_independence_bounds b := by
  rw [def_g_ab, transfer_structure_congruence.mul_apply_compose, modify_at_index_single_other _ h, shift_apply_at_index, Finsupp.erase_single_ne h]
theorem g_ab_maps_b (h : a ≠ b) : (def_g_ab p m a b).1 (single_finsupp_probabilistic_independence_bounds b) = -single_finsupp_probabilistic_independence_bounds b := by
  rw [def_g_ab, transfer_structure_congruence.mul_apply_compose, modify_at_index_single_b, map_smul, erase_id_at_single_other _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem g_ab_one (h : a ≠ b) : sigma_fst_is_type_fn (def_g_ab p m a b) (weighted_root_sum 0 a b 1) = weighted_root_sum 0 a b 0 := by
  rw [weighted_root_sum, weighted_root_sum, sigma_fst_is_type_fn, Submodule.map_sup, ← sigma_fst_is_type_fn, ← sigma_fst_is_type_fn, equiv_map_commute, equiv_map_commute, map_nsmul, map_nsmul, map_add, map_smul, g_ab_maps_a h,
    g_ab_maps_b h, smul_neg (p ^ (0 + 1)), teichmuller_negation_invariance, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem g_ab (h : a ≠ b) : level_set_preservation_module_map_teichmuller (def_g_ab p m a b) (a1_2 a b) (a1_2 a b) := by
  refine (witt_vector_add_eq ?_).mul (modify_at_index_weight _ b _)
  rw [Finsupp.erase_single_ne h, finsupp_pair_indicator_eval h a, ite_eq_left (by simp), span_of_indicator_pair h]
  exact Submodule.subset_span (by simp)

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists

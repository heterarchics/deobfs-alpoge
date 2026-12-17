module

public import Proofs.elementary_row_level_set
public import Proofs.finitely_gen_submodule

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : cost_structure p m} {u v : localization_at_prime_derivation_existence_localization p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_apply_compose (g g' : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem equiv_map_commute (g : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : sigma_fst_is_type_fn g (card_product_bound_T v) = card_product_bound_T (g.1 v) := by
  rw [card_product_bound_T, map_preserves_span_module_map_teichmuller, Set.image_singleton]

theorem elementary_op_fixes_vanishing (u : localization_at_prime_derivation_existence_localization p m) (h : v a = 0) : (elementary_row_equiv a u).1 v = v := by rw [elementary_row_equiv_apply, h, zero_smul, add_zero]

theorem elementary_op_preserves_subspace (u : localization_at_prime_derivation_existence_localization p m) (h : N ≤ hyp 1 a) : sigma_fst_is_type_fn (elementary_row_equiv a u) N = N := by
  ext v
  refine ⟨?_, fun ratio_le_sum_cross => ⟨v, ratio_le_sum_cross, elementary_op_fixes_vanishing u (hyperbolic_fixed_point.1 (h ratio_le_sum_cross))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (elementary_op_fixes_vanishing u (hyperbolic_fixed_point.1 (h hw))).symm ▸ hw

theorem elementary_op_negation_inverse (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : elementary_row_equiv a (-u) = (elementary_row_equiv a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← elementary_row_additive, neg_add_cancel, Z_update_trivial])

theorem elementary_op_preserves_invariant_subspace (h : ∀ v ∈ N, v a • u.erase a ∈ N) : sigma_fst_is_type_fn (elementary_row_equiv a u) N = N := by
  refine le_antisymm ?_ fun v ratio_le_sum_cross => ⟨(elementary_row_equiv a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [elementary_row_equiv_apply, Finsupp.erase_neg, smul_neg]
    exact N.add_mem ratio_le_sum_cross (N.neg_mem (h v ratio_le_sum_cross))
  · change (elementary_row_equiv a u * elementary_row_equiv a (-u)).1 v = v
    rw [elementary_op_negation_inverse, mul_inv_cancel]; rfl

theorem mem_single_coordinate_iff {w : ℤ} : v ∈ level_set_submodule p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem witt_vector_add_eq (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    level_set_preservation_module_map_teichmuller (elementary_row_equiv a (q • single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m)) k k := fun w => by
  refine elementary_op_preserves_invariant_subspace fun v ratio_le_sum_cross => mem_single_coordinate_iff.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [mem_single_coordinate_iff.1 ratio_le_sum_cross a ha]

theorem ghost_component_bound_of_le {w : ℤ} (h : N ≤ level_set_submodule p m k w) : diophantine_approximation_main_2 k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem ghost_component_bound_sup (h : diophantine_approximation_main_2 k N) (h' : diophantine_approximation_main_2 k N') : diophantine_approximation_main_2 k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem ghost_component_bound_single (h : N ≤ hyp 1 a) : diophantine_approximation_main_2 (Finsupp.single a 1) N := by
  refine ghost_component_bound_of_le (w := 0) fun v ratio_le_sum_cross => mem_single_coordinate_iff.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact hyperbolic_fixed_point.1 (h ratio_le_sum_cross)

theorem single_in_image_of_vanishing (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : diophantine_approximation_main_2 k (card_product_bound_T (q • single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)) := by
  refine ghost_component_bound_of_le (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_single_coordinate_iff.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem witt_poly_step_formula (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : weighted_root_sum i a b s =
    card_product_bound_T ((p : ZMod (p ^ (m + 1))) ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊔ card_product_bound_T ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b) := by
  simp only [weighted_root_sum, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem valuation_fg (v : localization_at_prime_derivation_existence_localization p m) : (card_product_bound_T v).FG := Submodule.fg_span_singleton v
theorem witt_poly_step_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (weighted_root_sum i a b s).FG := (valuation_fg _).sup (valuation_fg _)
theorem cross_coefficient_bound (h : v c = 0) : card_product_bound_T v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 h)
theorem witt_poly_step_le_hyp (ha : c ≠ a) (hb : c ≠ b) : weighted_root_sum i a b s ≤ hyp 1 c :=
  sup_le (cross_coefficient_bound (by simp [ha, hb])) (cross_coefficient_bound (by simp [hb]))

theorem ghost_component_bound_witt_poly_zero (k : ℕ →₀ ℤ) : diophantine_approximation_main_2 k (weighted_root_sum i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [witt_poly_step_formula, zero_smul, add_zero]
  exact ghost_component_bound_sup (single_in_image_of_vanishing _ _ _) (single_in_image_of_vanishing _ _ _)

theorem witt_poly_shift_additivity (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    sigma_fst_is_type_fn (elementary_row_equiv a (q • single_finsupp_probabilistic_independence_bounds b)) (weighted_root_sum i a b s) = weighted_root_sum i a b (s + q) := by
  have e : (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) a = 1 := by simp [h]
  rw [witt_poly_step_formula, witt_poly_step_formula, map_preserves_sup_module_map_teichmuller, equiv_map_commute, equiv_map_commute, map_smul, map_smul, elementary_op_fixes_vanishing (v := single_finsupp_probabilistic_independence_bounds b) _ (by simp [h]), elementary_row_equiv_apply, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def prime_subgroup (q : ZMod (p ^ (m + 1))) (c d : ℕ) : cost_structure p m := card_product_bound_T (q • single_finsupp_probabilistic_independence_bounds c) ⊔ card_product_bound_T (q • single_finsupp_probabilistic_independence_bounds d)

theorem pair_valuation_sup_fg : (prime_subgroup q c d).FG := (valuation_fg _).sup (valuation_fg _)
theorem ghost_component_bound_pair_valuation (k : ℕ →₀ ℤ) : diophantine_approximation_main_2 k (prime_subgroup q c d) := ghost_component_bound_sup (single_in_image_of_vanishing _ _ _) (single_in_image_of_vanishing _ _ _)
theorem pair_valuation_le_hyp (hc : a ≠ c) (hd : a ≠ d) : prime_subgroup q c d ≤ hyp 1 a :=
  sup_le (cross_coefficient_bound (by simp [hc])) (cross_coefficient_bound (by simp [hd]))
theorem mem_span_iff_linear_comb_torus_twist_zeta_2 {w : localization_at_prime_derivation_existence_localization p m} : w ∈ card_product_bound_T u ⊔ card_product_bound_T v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem span_le_unit_span : prime_subgroup q c d ≤ prime_subgroup 1 c d := by
  simp only [prime_subgroup, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_unit_span_iff_decomposition (h : c ≠ d) : v ∈ prime_subgroup 1 c d ↔ v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d = v := by
  simp only [prime_subgroup, one_smul, mem_span_iff_linear_comb_torus_twist_zeta_2]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem is_compl_unit_span_meet (h : c ≠ d) : IsCompl (prime_subgroup 1 c d : cost_structure p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v ratio_le_sum_cross hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (mem_unit_span_iff_decomposition h).1 ratio_le_sum_cross, hyperbolic_fixed_point.1 hv'.1, hyperbolic_fixed_point.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d, ?_, v - (v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d), ⟨?_, ?_⟩, by abel⟩
    · exact (mem_unit_span_iff_decomposition h).2 (by simp [h, h.symm])
    · exact hyperbolic_fixed_point.2 (by simp [h])
    · exact hyperbolic_fixed_point.2 (by simp [h.symm])

theorem span_pow_eq_iSup (c d i : ℕ) : (prime_subgroup ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : cost_structure p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), linear_form_shift (probabilistic_independence_bounds.adjugate_matrix_from_b 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem annihilator_mul_span_eq_span (h : c ≠ d) : sigma_fst_is_type_fn (elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d)) (prime_subgroup q c d) = prime_subgroup q c d := by
  refine elementary_op_preserves_invariant_subspace fun v ratio_le_sum_cross => ?_
  obtain ⟨x, y, rfl⟩ := mem_span_iff_linear_comb_torus_twist_zeta_2.1 ratio_le_sum_cross
  exact mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨0, x, by simp [h]⟩

structure four_distinct_indices (a b c d : ℕ) : Prop where
  a_anticommutes_with_b : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  span_2 : b ≠ c
  mollified_bound : b ≠ d
  cd : c ≠ d

theorem four_distinct_indices.symm (h : four_distinct_indices a b c d) : four_distinct_indices c d a b := ⟨h.cd, h.ac.symm, h.span_2.symm, h.ad.symm, h.mollified_bound.symm, h.a_anticommutes_with_b⟩
theorem exists_four_distinct_indices (h : a ≠ b) : ∃ c d, four_distinct_indices a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def bilinear_product_of_scaled_basis_elements (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : transfer_structure_congruence p m := elementary_row_equiv c (q • single_finsupp_probabilistic_independence_bounds a) * elementary_row_equiv d (q • single_finsupp_probabilistic_independence_bounds b)

theorem bilinear_product_action (h : four_distinct_indices a b c d) (v : localization_at_prime_derivation_existence_localization p m) :
    (bilinear_product_of_scaled_basis_elements q a b c d).1 v = v + (v c * q) • single_finsupp_probabilistic_independence_bounds a + (v d * q) • single_finsupp_probabilistic_independence_bounds b := by
  obtain ⟨a_anticommutes_with_b, ac, ad, span_2, mollified_bound, cd⟩ := h
  rw [bilinear_product_of_scaled_basis_elements, mul_apply_compose, elementary_row_equiv_apply, elementary_row_equiv_apply, Finsupp.erase_of_notMem_support (by simp [mollified_bound.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) c = v c := by simp [span_2.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem bilinear_product_commutes (h : four_distinct_indices a b c d) :
    elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d) * bilinear_product_of_scaled_basis_elements q a b c d = bilinear_product_of_scaled_basis_elements q a b c d * (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply_compose, bilinear_product_action h, elementary_row_equiv_apply]
  obtain ⟨a_anticommutes_with_b, ac, ad, span_2, mollified_bound, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := single_finsupp_probabilistic_independence_bounds b) (by simp [a_anticommutes_with_b]),
    Finsupp.erase_of_notMem_support (f := single_finsupp_probabilistic_independence_bounds d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, span_2, mollified_bound, a_anticommutes_with_b.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem quotient_span_decomposition (h : four_distinct_indices a b c d) : sigma_fst_is_type_fn (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (weighted_root_sum 0 c d s) =
    card_product_bound_T ((p : ZMod (p ^ (m + 1))) ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b) + (single_finsupp_probabilistic_independence_bounds c + s • single_finsupp_probabilistic_independence_bounds d)) ⊔
      card_product_bound_T ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b + (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds d) := by
  rw [witt_poly_step_formula, map_preserves_sup_module_map_teichmuller, equiv_map_commute, equiv_map_commute, bilinear_product_action h, bilinear_product_action h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem quotient_map_eq_target (h : four_distinct_indices a b c d) :
    ((sigma_fst_is_type_fn (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (weighted_root_sum 0 c d s)).map (proj_comp_distrib c)).map (proj_comp_distrib d) = weighted_root_sum i a b s := by
  rw [quotient_span_decomposition h, witt_poly_step_formula]
  simp only [Submodule.map_sup, card_product_bound_T, Submodule.map_span, Set.image_singleton]
  obtain ⟨a_anticommutes_with_b, ac, ad, span_2, mollified_bound, cd⟩ := h
  congr 3 <;> simp [proj_comp_distrib, ac.symm, ad.symm, span_2.symm, mollified_bound.symm, cd, cd.symm]
  abel

theorem join_absorbs_in_N (h : v ∈ N) : card_product_bound_T (u + v) ⊔ N = card_product_bound_T u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem quotient_span_join_eq_target_join (h : four_distinct_indices a b c d) :
    sigma_fst_is_type_fn (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (weighted_root_sum 0 c d s) ⊔ prime_subgroup 1 c d = weighted_root_sum i a b s ⊔ prime_subgroup 1 c d := by
  rw [quotient_span_decomposition h, witt_poly_step_formula, sup_sup_distrib_right, sup_sup_distrib_right (c := prime_subgroup 1 c d), join_absorbs_in_N, join_absorbs_in_N]
  · exact mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨0, p, by simp⟩
  · exact mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨1, s, by simp⟩

theorem zmod_pow_divisibility (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem zmod_pow_mul_pow_zero (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem lattice_meet_pow_identity (h : four_distinct_indices a b c d) (hi : i ≤ m) :
    sigma_fst_is_type_fn (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (weighted_root_sum 0 c d s) ⊓ prime_subgroup 1 c d =
      prime_subgroup ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := zmod_pow_mul_pow_zero (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [quotient_span_decomposition h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) span_le_unit_span)
  · rintro v ⟨ratio_le_sum_cross, hC⟩
    obtain ⟨x, y, rfl⟩ := mem_span_iff_linear_comb_torus_twist_zeta_2.1 ratio_le_sum_cross
    have ha := hyperbolic_fixed_point.1 (pair_valuation_le_hyp h.ac h.ad hC)
    have hb := hyperbolic_fixed_point.1 (pair_valuation_le_hyp h.span_2 h.mollified_bound hC)
    obtain ⟨a_anticommutes_with_b, ac, ad, span_2, mollified_bound, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, a_anticommutes_with_b, a_anticommutes_with_b.symm, ac.symm,
      ad.symm, span_2.symm, mollified_bound.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := zmod_pow_divisibility (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := zmod_pow_divisibility (hi.trans m.le_succ) hb'
    refine mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • single_finsupp_probabilistic_independence_bounds c - hy • single_finsupp_probabilistic_independence_bounds d - ha' • single_finsupp_probabilistic_independence_bounds a - hb' • single_finsupp_probabilistic_independence_bounds b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • single_finsupp_probabilistic_independence_bounds a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_span_iff_linear_comb_torus_twist_zeta_2.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • single_finsupp_probabilistic_independence_bounds b

theorem lattice_join_meet_simplify (h : four_distinct_indices a b c d) : (weighted_root_sum i a b s ⊔ prime_subgroup q c d) ⊓ prime_subgroup 1 c d = prime_subgroup q c d := by
  have e : weighted_root_sum i a b s ⊓ prime_subgroup 1 c d = ⊥ := ((is_compl_unit_span_meet h.cd).disjoint.symm.mono_left
    (le_inf (witt_poly_step_le_hyp h.ac.symm h.span_2.symm) (witt_poly_step_le_hyp h.ad.symm h.mollified_bound.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ span_le_unit_span, e, sup_bot_eq]

end entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta

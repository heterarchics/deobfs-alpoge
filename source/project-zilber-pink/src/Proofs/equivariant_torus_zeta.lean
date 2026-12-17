module

public import Proofs.level_set_submodule
public import Proofs.finitely_generated_submodule
import Proofs.equiv_group_action_support

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : theta_function_properties_trace_identities_and_valuation_bounds p m} {u v : localization_at_prime_derivation_existence_localization p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_apply_compose (g g' : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem equivariant_torus_zeta_congruence (g : transfer_structure_congruence p m) (v : localization_at_prime_derivation_existence_localization p m) : map_submodule_by_linear g (closure_transfer_across_spans v) = closure_transfer_across_spans (g.1 v) := module_map_teichmuller.equivariant_torus_zeta_congruence g v

private theorem erase_scalar_mul_fixes_set (h : ∀ v ∈ N, v a • u.erase a ∈ N) : map_submodule_by_linear (unit_from_truncation a u) N = N :=
  g_map_eq_of_equiv fun v => ⟨fun boolean_component_weight => by simpa [elementary_row_equiv_apply] using N.sub_mem boolean_component_weight (h _ boolean_component_weight),
    fun boolean_component_weight => N.add_mem boolean_component_weight (h v boolean_component_weight)⟩

theorem erase_scalar_mul_fixes_set_bounded (u : localization_at_prime_derivation_existence_localization p m) (h : N ≤ hyp 1 a) : map_submodule_by_linear (unit_from_truncation a u) N = N :=
  erase_scalar_mul_fixes_set fun v boolean_component_weight => by simp [hyp_one_iff_vanishes.1 (h boolean_component_weight)]

theorem erase_scalar_mul_fixes_set_public (h : ∀ v ∈ N, v a • u.erase a ∈ N) : map_submodule_by_linear (unit_from_truncation a u) N = N := erase_scalar_mul_fixes_set h

theorem erase_relation (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    level_set_preservation_module_map_teichmuller (unit_from_truncation a (q • single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m)) k k :=
  module_map_teichmuller.erase_relation (mem_single_support_iff.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem bounded_by_delta_implies_property {w : ℤ} (h : N ≤ level_set_submodule p m k w) : diophantine_approximation_main_3 k N := module_map_teichmuller.bounded_by_delta_implies_property h

theorem property_closed_under_join (h : diophantine_approximation_main_3 k N) (h' : diophantine_approximation_main_3 k N') : diophantine_approximation_main_3 k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem single_a_satisfies_property (h : N ≤ hyp 1 a) : diophantine_approximation_main_3 (Finsupp.single a 1) N :=
  bounded_by_delta_implies_property (w := 0) fun v boolean_component_weight => mem_single_support_iff.2 fun l hl => by
    have := hyp_one_iff_vanishes.1 (h boolean_component_weight)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem scalar_vector_satisfies_property (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    diophantine_approximation_main_3 k (closure_transfer_across_spans (q • single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)) :=
  bounded_by_delta_implies_property ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem real_to_complex_eq_smul (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : real_to_complex i a b s =
    closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊔
      closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b) := by
  simp only [real_to_complex, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem valuation_fg (v : localization_at_prime_derivation_existence_localization p m) : (closure_transfer_across_spans v).FG := Submodule.fg_span_singleton v
theorem witt_poly_step_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (real_to_complex i a b s).FG := (valuation_fg _).sup (valuation_fg _)
theorem cross_index_norm_bound (h : v c = 0) : closure_transfer_across_spans v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 h)
theorem bounded_by_hyp (ha : c ≠ a) (hb : c ≠ b) : real_to_complex i a b s ≤ hyp 1 c :=
  sup_le (cross_index_norm_bound (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (cross_index_norm_bound (by simp [Finsupp.single_apply, hb.symm]))

theorem ghost_component_bound_witt_poly_zero (k : ℕ →₀ ℤ) : diophantine_approximation_main_3 k (real_to_complex i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [real_to_complex_eq_smul, zero_smul, add_zero]
  exact property_closed_under_join (scalar_vector_satisfies_property _ _ _) (scalar_vector_satisfies_property _ _ _)

theorem annihilator_scalar_shift (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    map_submodule_by_linear (unit_from_truncation a (q • single_finsupp_probabilistic_independence_bounds b)) (real_to_complex i a b s) = real_to_complex i a b (s + q) := by
  rw [real_to_complex_eq_smul, real_to_complex_eq_smul, map_sup_distributes_module_map_teichmuller, equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence]
  congr 2 <;> simp [elementary_row_equiv_apply, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def filter_add_step (q : ZMod (p ^ (m + 1))) (c d : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := closure_transfer_across_spans (q • single_finsupp_probabilistic_independence_bounds c) ⊔ closure_transfer_across_spans (q • single_finsupp_probabilistic_independence_bounds d)

theorem pair_valuation_sup_fg : (filter_add_step q c d).FG := (valuation_fg _).sup (valuation_fg _)
theorem finsupp_eval_on_span (k : ℕ →₀ ℤ) : diophantine_approximation_main_3 k (filter_add_step q c d) :=
  property_closed_under_join (scalar_vector_satisfies_property _ _ _) (scalar_vector_satisfies_property _ _ _)
theorem span_le_hyp (hc : a ≠ c) (hd : a ≠ d) : filter_add_step q c d ≤ hyp 1 a :=
  sup_le (cross_index_norm_bound (by simp [Finsupp.single_apply, hc.symm]))
    (cross_index_norm_bound (by simp [Finsupp.single_apply, hd.symm]))
theorem mem_span_iff_linear_comb_torus_twist_zeta_3 {w : localization_at_prime_derivation_existence_localization p m} :
    w ∈ closure_transfer_across_spans u ⊔ closure_transfer_across_spans v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem span_le_unit_span : filter_add_step q c d ≤ filter_add_step 1 c d := by
  simp only [filter_add_step, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_span_single_gen_iff (h : c ≠ d) : v ∈ filter_add_step 1 c d ↔ v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d = v := by
  rw [filter_add_step, mem_span_iff_linear_comb_torus_twist_zeta_3]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem span_is_compl_hyp_inf (h : c ≠ d) : IsCompl (filter_add_step 1 c d : theta_function_properties_trace_identities_and_valuation_bounds p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v boolean_component_weight hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (mem_span_single_gen_iff h).1 boolean_component_weight, hyp_one_iff_vanishes.1 h1, hyp_one_iff_vanishes.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d, (mem_span_single_gen_iff h).2 ?_,
      v - (v c • single_finsupp_probabilistic_independence_bounds c + v d • single_finsupp_probabilistic_independence_bounds d), Submodule.mem_inf.2 ⟨hyp_one_iff_vanishes.2 ?_, hyp_one_iff_vanishes.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem span_pow_eq_sup_of_evals (c d i : ℕ) : (filter_add_step ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : theta_function_properties_trace_identities_and_valuation_bounds p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem annihilator_span_idempotent (h : c ≠ d) : map_submodule_by_linear (unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) (filter_add_step q c d) = filter_add_step q c d :=
  erase_scalar_mul_fixes_set_public fun v boolean_component_weight => by
    obtain ⟨x, y, rfl⟩ := mem_span_iff_linear_comb_torus_twist_zeta_3.1 boolean_component_weight
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure four_distinct_indices (a b c d : ℕ) : Prop where
  ad_orthogonality : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  quarter_min : b ≠ c
  extract_witness_from_existential_bounded_field_degree_framework : b ≠ d
  cd : c ≠ d

theorem four_distinct_indices.symm (h : four_distinct_indices a b c d) : four_distinct_indices c d a b :=
  ⟨h.cd, h.ac.symm, h.quarter_min.symm, h.ad.symm, h.extract_witness_from_existential_bounded_field_degree_framework.symm, h.ad_orthogonality⟩
theorem relation_exists_pair (h : a ≠ b) : ∃ c d, four_distinct_indices a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem four_distinct_indices.spectrum_ncard (h : four_distinct_indices a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def bilinear_product_of_scaled_basis_elements (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : transfer_structure_congruence p m := unit_from_truncation c (q • single_finsupp_probabilistic_independence_bounds a) * unit_from_truncation d (q • single_finsupp_probabilistic_independence_bounds b)

theorem linear_map_formula_torus_twist_zeta (h : four_distinct_indices a b c d) (v : localization_at_prime_derivation_existence_localization p m) :
    (bilinear_product_of_scaled_basis_elements q a b c d).1 v = v + (v c * q) • single_finsupp_probabilistic_independence_bounds a + (v d * q) • single_finsupp_probabilistic_independence_bounds b := by
  simp [bilinear_product_of_scaled_basis_elements, mul_apply_compose, elementary_row_equiv_apply, Finsupp.erase_single_ne, Finsupp.single_apply, h.spectrum_ncard]
  module

theorem generator_product_commutes (h : four_distinct_indices a b c d) :
    unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d) * bilinear_product_of_scaled_basis_elements q a b c d =
      bilinear_product_of_scaled_basis_elements q a b c d * (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply_compose, linear_map_formula_torus_twist_zeta h, elementary_row_equiv_apply, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.spectrum_ncard, ne_eq, not_false_eq_true]
  module

theorem annihilator_span_decomposition (h : four_distinct_indices a b c d) :
    map_submodule_by_linear (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (real_to_complex 0 c d s) =
    closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b) + (single_finsupp_probabilistic_independence_bounds c + s • single_finsupp_probabilistic_independence_bounds d)) ⊔
      closure_transfer_across_spans ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b + (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds d) := by
  rw [real_to_complex_eq_smul, map_sup_distributes_module_map_teichmuller, equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, linear_map_formula_torus_twist_zeta h, linear_map_formula_torus_twist_zeta h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.spectrum_ncard, ne_eq,
    not_false_eq_true] <;> module

theorem quotient_map_recovery (h : four_distinct_indices a b c d) :
    ((map_submodule_by_linear (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (real_to_complex 0 c d s)).map (existence_of_commuting_projection c)).map (existence_of_commuting_projection d) =
      real_to_complex i a b s := by
  rw [annihilator_span_decomposition h, real_to_complex_eq_smul]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [existence_of_commuting_projection, Finsupp.single_apply, h.spectrum_ncard] <;> module

theorem sup_join_absorb (h : v ∈ N) : closure_transfer_across_spans (u + v) ⊔ N = closure_transfer_across_spans u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem join_shift_pow_eq_join (h : four_distinct_indices a b c d) :
    map_submodule_by_linear (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (real_to_complex 0 c d s) ⊔ filter_add_step 1 c d =
      real_to_complex i a b s ⊔ filter_add_step 1 c d := by
  have h1 : single_finsupp_probabilistic_independence_bounds c + s • single_finsupp_probabilistic_independence_bounds d ∈ filter_add_step 1 c d := mem_span_iff_linear_comb_torus_twist_zeta_3.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds d ∈ filter_add_step 1 c d :=
    mem_span_iff_linear_comb_torus_twist_zeta_3.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [annihilator_span_decomposition h, real_to_complex_eq_smul, sup_assoc, sup_join_absorb h2, sup_left_comm, sup_join_absorb h1, sup_left_comm,
    ← sup_assoc]

theorem pow_divisibility_from_vanishing (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem meet_shift_pow_eq_pow (h : four_distinct_indices a b c d) (hi : i ≤ m) :
    map_submodule_by_linear (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (real_to_complex 0 c d s) ⊓ filter_add_step 1 c d =
      filter_add_step ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [annihilator_span_decomposition h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_span_iff_linear_comb_torus_twist_zeta_3.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b) - h2 • (s • single_finsupp_probabilistic_independence_bounds b) +
        hQ • (s • single_finsupp_probabilistic_independence_bounds d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_span_iff_linear_comb_torus_twist_zeta_3.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • single_finsupp_probabilistic_independence_bounds b - hQ • single_finsupp_probabilistic_independence_bounds d⟩))) span_le_unit_span)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := mem_span_iff_linear_comb_torus_twist_zeta_3.1 hw
  have ha := congrArg (· a) ((mem_span_single_gen_iff h.cd).1 hw')
  have hb := congrArg (· b) ((mem_span_single_gen_iff h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.spectrum_ncard, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := pow_divisibility_from_vanishing (by omega) ha.symm
  obtain ⟨z, hz⟩ := pow_divisibility_from_vanishing (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact mem_span_iff_linear_comb_torus_twist_zeta_3.2 ⟨x', z, by linear_combination (norm := module) -(hz • single_finsupp_probabilistic_independence_bounds d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • single_finsupp_probabilistic_independence_bounds b) - hQP • (z • single_finsupp_probabilistic_independence_bounds b + x' • single_finsupp_probabilistic_independence_bounds a)⟩

theorem absorption_join_meet (h : four_distinct_indices a b c d) : (real_to_complex i a b s ⊔ filter_add_step q c d) ⊓ filter_add_step 1 c d = filter_add_step q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ span_le_unit_span, disjoint_iff.1
    ((span_is_compl_hyp_inf h.cd).disjoint.symm.mono_left
      (le_inf (bounded_by_hyp h.ac.symm h.quarter_min.symm) (bounded_by_hyp h.ad.symm h.extract_witness_from_existential_bounded_field_degree_framework.symm))), sup_bot_eq]

end entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta

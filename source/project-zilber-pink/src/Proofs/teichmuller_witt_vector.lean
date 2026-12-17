module

public import Proofs.modular_form_construction

public import Proofs.finsupp_degree_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (dilatransvection_to_triangular shear_map_formula finsupp_range_decomposition_independent_family_triangular_decomposition_3 submodules_as_images_under_common_map finrank_low_degree_submodule shear_preserves_degree)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (degree_preservation_inv ring_hom_image_preserves divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition degree_preservation_mul permuted_matrix_is_unit_independent_family_triangular_decomposition_3 degree_preservation_map_submodule)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (generator_in_span_modular_pair_constructions single_mem_finitely_supported_submodule closure_transfer_across_spans span_eq_finsupp_support_subset)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (exists_surjective_renaming_reduction)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ}
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

theorem prime_at_least_two (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def zmod_char_group_homomorphism : transfer_structure_congruence p j →* eventually_identity_linear_equiv_subgroup (ZMod p) := (exists_surjective_renaming_reduction (p := p) (n := j)).choose

private theorem zmod_homomorphism_surjective_with_lift : Function.Surjective (zmod_char_group_homomorphism (p := p) (j := j)) ∧
    (∀ (g : transfer_structure_congruence p j) a, (zmod_char_group_homomorphism g).1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a)) ∧
    ∀ h m, eventually_identity_linear_equiv_subgroup.monotone_predicate_le h m → ∃ g : transfer_structure_congruence p j, zmod_char_group_homomorphism g = h ∧ eventually_identity_linear_equiv_subgroup.monotone_predicate_le g m :=
  (exists_surjective_renaming_reduction (p := p) (n := j)).choose_spec

theorem zmod_homomorphism_commutes_with_map (g : transfer_structure_congruence p j) (a : localization_at_prime_derivation_existence_localization p j) : (zmod_char_group_homomorphism g).1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a) :=
  zmod_homomorphism_surjective_with_lift.2.1 g a

theorem zmod_lift_decomposition {h : eventually_identity_linear_equiv_subgroup (ZMod p)} (hh : eventually_identity_linear_equiv_subgroup.monotone_predicate_le h d) :
    ∃ g : transfer_structure_congruence p j, zmod_char_group_homomorphism g = h ∧ eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d :=
  zmod_homomorphism_surjective_with_lift.2.2 h d hh

theorem teichmuller_nat_cast (n : ℕ) : distribution_concentration_property p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [distribution_concentration_property, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem teichmuller_val_lift (x : ZMod p) : distribution_concentration_property p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [teichmuller_nat_cast, ZMod.natCast_zmod_val]

theorem coeff_eq_teichmuller_of_coeff (a : localization_at_prime_derivation_existence_localization p j) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 a l = distribution_concentration_property p 0 (a l) := rfl

theorem coeff_of_single (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  ext m; rw [coeff_eq_teichmuller_of_coeff, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast teichmuller_nat_cast (p := p) (j := j) 1
  · exact_mod_cast teichmuller_nat_cast (p := p) (j := j) 0

theorem coeff_map_additive (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a + b) = reduce_mod_p_probabilistic_independence_bounds_3 a + reduce_mod_p_probabilistic_independence_bounds_3 b := by
  ext l; simp only [coeff_eq_teichmuller_of_coeff, Finsupp.add_apply, digit_zero_additive_probabilistic_independence_bounds_3]

theorem coeff_map_smul_scaled_grid_lattice (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) :
    reduce_mod_p_probabilistic_independence_bounds_3 (c • a) = distribution_concentration_property p 0 c • reduce_mod_p_probabilistic_independence_bounds_3 a := by
  ext l; simp only [coeff_eq_teichmuller_of_coeff, Finsupp.smul_apply, smul_eq_mul, digit_zero_multiplicative_probabilistic_independence_bounds_3]

private theorem coeff_sub_independent_family_triangular_decomposition (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a - b) = reduce_mod_p_probabilistic_independence_bounds_3 a - reduce_mod_p_probabilistic_independence_bounds_3 b :=
  eq_sub_of_add_eq (by rw [← coeff_map_additive, sub_add_cancel])

theorem coeff_surjective_independent_family_triangular_decomposition : Function.Surjective (reduce_mod_p_probabilistic_independence_bounds_3 : localization_at_prime_derivation_existence_localization p j → finsupp_zmod_p p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [coeff_eq_teichmuller_of_coeff, Finsupp.mapRange_apply, teichmuller_val_lift]⟩

theorem coeff_support_subset {a : localization_at_prime_derivation_existence_localization p j} (h : a.support ⊆ s) : reduce_mod_p_probabilistic_independence_bounds_3 a ∈ closure_transfer_across_spans (ZMod p) s :=
  generator_in_span_modular_pair_constructions.2 (Finsupp.support_mapRange.trans h)

theorem coeff_ghost_component (g : transfer_structure_congruence p j) (l : ℕ) :
    (zmod_char_group_homomorphism g).1 (Finsupp.single l 1) = reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l) := by
  rw [← coeff_of_single, zmod_homomorphism_commutes_with_map]

theorem endo_coeff_nonzero (g : transfer_structure_congruence p j) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l) ≠ 0 := by
  rw [← coeff_ghost_component, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem degree_bound_preserved_under (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (zmod_char_group_homomorphism g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [coeff_ghost_component, apply_group_element_at_index, hg.1 l hl, ← single_finsupp_probabilistic_independence_bounds, coeff_of_single]
  · rw [coeff_ghost_component]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem trunc_monotone {d d' : ℕ} (h : d ≤ d') : local_data_structure_p_adic_valuation_galois_2 p d ≤ local_data_structure_p_adic_valuation_galois_2 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem span_image_eq_map_submodule (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l)) '' s) =
      (closure_transfer_across_spans (ZMod p) s).map (zmod_char_group_homomorphism g).1.toLinearMap := by
  rw [span_eq_finsupp_support_subset, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (coeff_ghost_component g l).symm)

theorem mem_restricted_ghost_iff : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition ↔
    eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧ s ⊆ Finset.range d ∧ cartan_matrix_condition = (closure_transfer_across_spans (ZMod p) s).map (zmod_char_group_homomorphism g).1.toLinearMap := by
  rw [good_pair_condition_probabilistic_independence_bounds_4, span_image_eq_map_submodule]

theorem full_range_ghost_cone (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : good_pair_condition_probabilistic_independence_bounds_4 g (Finset.range d) d (local_data_structure_p_adic_valuation_galois_2 p d) :=
  mem_restricted_ghost_iff.2 ⟨hg, subset_rfl, (degree_preservation_map_submodule (degree_bound_preserved_under hg)).symm⟩

theorem good_map_empty_set_bot (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : good_pair_condition_probabilistic_independence_bounds_4 g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem good_map_singleton_span (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {i : ℕ} (hi : i < d) :
    good_pair_condition_probabilistic_independence_bounds_4 g {i} d (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end conditional_lift_independence

open conditional_lift_independence

namespace good_pair_condition_probabilistic_independence_bounds_4

theorem good_map_finrank_eq_card (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) : Module.finrank (ZMod p) cartan_matrix_condition = s.card := by
  obtain ⟨-, -, rfl⟩ := mem_restricted_ghost_iff.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_low_degree_submodule]

theorem mono (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) {d' : ℕ} (hd : d ≤ d') : good_pair_condition_probabilistic_independence_bounds_4 g s d' cartan_matrix_condition :=
  ⟨divisibility_monotone_in_degree_evaluation_maps_and_complement_decomposition h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem height_sup_le_bounded_arithmetic_instances_3 (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) (h' : good_pair_condition_probabilistic_independence_bounds_4 g s' d h_cartan_matrix) :
    good_pair_condition_probabilistic_independence_bounds_4 g (s ∪ s') d (cartan_matrix_condition ⊔ h_cartan_matrix) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem good_map_inter (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) (h' : good_pair_condition_probabilistic_independence_bounds_4 g s' d h_cartan_matrix) :
    good_pair_condition_probabilistic_independence_bounds_4 g (s ∩ s') d (cartan_matrix_condition ⊓ h_cartan_matrix) := by
  obtain ⟨hg, hs, rfl⟩ := mem_restricted_ghost_iff.1 h
  obtain ⟨-, -, rfl⟩ := mem_restricted_ghost_iff.1 h'
  refine mem_restricted_ghost_iff.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (zmod_char_group_homomorphism g).1.injective, closure_transfer_across_spans, closure_transfer_across_spans, closure_transfer_across_spans, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g' d)
    (e : ∀ a, reduce_mod_p_probabilistic_independence_bounds_3 a ∈ cartan_matrix_condition ↔ reduce_mod_p_probabilistic_independence_bounds_3 (g'.1 a) ∈ h_cartan_matrix) : good_pair_condition_probabilistic_independence_bounds_4 (g' * g) s d h_cartan_matrix := by
  refine ⟨degree_preservation_mul hg h.1, h.2.1, ?_⟩
  have key : h_cartan_matrix = cartan_matrix_condition.map (zmod_char_group_homomorphism g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := coeff_surjective_independent_family_triangular_decomposition (j := j) ((zmod_char_group_homomorphism g').1.symm w)
    have hw : w = reduce_mod_p_probabilistic_independence_bounds_3 (g'.1 a) := by rw [← zmod_homomorphism_commutes_with_map, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => zmod_homomorphism_commutes_with_map g' (apply_group_element_at_index g l))

end good_pair_condition_probabilistic_independence_bounds_4

theorem good_map_two_submodules {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ} (h : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d)
    (h' : h_cartan_matrix ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    ∃ (g : transfer_structure_congruence p j) (s s' : Finset ℕ), good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition ∧ good_pair_condition_probabilistic_independence_bounds_4 g s' d h_cartan_matrix ∧
      good_pair_condition_probabilistic_independence_bounds_4 g (s ∪ s') d (cartan_matrix_condition ⊔ h_cartan_matrix) ∧ good_pair_condition_probabilistic_independence_bounds_4 g (s ∩ s') d (cartan_matrix_condition ⊓ h_cartan_matrix) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := submodules_as_images_under_common_map h h'
  obtain ⟨g, rfl, hg⟩ := zmod_lift_decomposition (j := j) hk
  have hA := mem_restricted_ghost_iff.2 ⟨hg, hs, rfl⟩; have hA' := mem_restricted_ghost_iff.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.height_sup_le_bounded_arithmetic_instances_3 hA', hA.good_map_inter hA'⟩

theorem good_map_exists {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ} (h : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) :
    ∃ (g : transfer_structure_congruence p j) (s : Finset ℕ), good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition :=
  let ⟨g, s, _, hA, _⟩ := good_map_two_submodules (j := j) h h; ⟨g, s, hA⟩

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

private theorem finsupp_finite_dimensional (s : Finset ℕ) : FiniteDimensional (ZMod p) (closure_transfer_across_spans (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] finsupp_finite_dimensional

theorem good_map_represents_vector (h : cartan_matrix_condition ≤ local_data_structure_p_adic_valuation_galois_2 p d) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0)
    (block_sign_matrix : a.support ⊆ Finset.range d) :
    ∃ (g : transfer_structure_congruence p j) (s : Finset ℕ) (i : ℕ), good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition ∧ i < d ∧ apply_group_element_at_index g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    good_map_two_submodules (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (coeff_support_subset block_sign_matrix))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.good_map_finrank_eq_card, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g₀ i) = reduce_mod_p_probabilistic_independence_bounds_3 a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : localization_at_prime_derivation_existence_localization p j := (g₀⁻¹).1 a with boolean_component_weight
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : reduce_mod_p_probabilistic_independence_bounds_3 v = c • Finsupp.single i 1 := by
    rw [boolean_component_weight, ← zmod_homomorphism_commutes_with_map, ← hc, map_smul, zmod_homomorphism_commutes_with_map, ← coeff_of_single]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have tendsto_v : distribution_concentration_property p 0 (v i) = c := by simpa [coeff_eq_teichmuller_of_coeff] using congrArg (· i) hbv
  set w : localization_at_prime_derivation_existence_localization p j := v - single_finsupp_probabilistic_independence_bounds i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (localization_at_prime_derivation_existence_localization p j) := Finsupp.lapply i with h_cod_restrict
  have hunit : IsUnit (1 + ψ w) := by
    rw [h_cod_restrict, Finsupp.lapply_apply, hw, Finsupp.sub_apply, single_finsupp_probabilistic_independence_bounds, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (isUnit_iff_coeff_zero_ne _).2 (tendsto_v ▸ hc0)
  have psi_zero_eq : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => psi_zero_eq n (by omega)⟩
  have h_wd_eq : w ∈ closure_transfer_across_spans (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (ring_hom_image_preserves (degree_preservation_inv hA.1) (generator_in_span_modular_pair_constructions.2 block_sign_matrix)) (single_mem_finitely_supported_submodule (Finset.mem_range.2 hi))
  set m : transfer_structure_congruence p j := dilatransvection_to_triangular ψ w hunit hψ
  have hm : eventually_identity_linear_equiv_subgroup.monotone_predicate_le m d := shear_preserves_degree hunit hψ (fun l hl => psi_zero_eq l (by omega)) h_wd_eq
  have h_deriv_on_ratfunc : ∀ x, m.1 x = x + ψ x • w := shear_map_formula hunit hψ
  have hbw : reduce_mod_p_probabilistic_independence_bounds_3 w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, coeff_sub_independent_family_triangular_decomposition, hbv, coeff_of_single, sub_smul, one_smul]
  have mk_word_preserves_family : ∀ x ∈ closure_transfer_across_spans (ZMod p) s, (zmod_char_group_homomorphism m).1 x ∈ closure_transfer_across_spans (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := coeff_surjective_independent_family_triangular_decomposition (j := j) x
    rw [zmod_homomorphism_commutes_with_map, h_deriv_on_ratfunc, coeff_map_additive, coeff_map_smul_scaled_grid_lattice, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem_finitely_supported_submodule his))
    · have main_hypothesis_chain_two_unconditional : reduce_mod_p_probabilistic_independence_bounds_3 b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (generator_in_span_modular_pair_constructions.1 hx h)
      have : distribution_concentration_property p 0 (ψ b) = 0 := by rw [h_cod_restrict, Finsupp.lapply_apply, ← coeff_eq_teichmuller_of_coeff, main_hypothesis_chain_two_unconditional]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have exists_integer_valued_element_sharing_kernel : (closure_transfer_across_spans (ZMod p) s).map (zmod_char_group_homomorphism m).1.toLinearMap = closure_transfer_across_spans (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 mk_word_preserves_family)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, mem_restricted_ghost_iff.2 ⟨degree_preservation_mul hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(mem_restricted_ghost_iff.1 hA).2.2]
    conv_lhs => rw [← exists_integer_valued_element_sharing_kernel]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (single_finsupp_probabilistic_independence_bounds i)) = a
    rw [h_deriv_on_ratfunc, show ψ (single_finsupp_probabilistic_independence_bounds i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem fin_filter_card_eq {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem fin_perm_between_subsets {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, fin_filter_card_eq h, fin_filter_card_eq h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem span_equality_invertible_matrix (h : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) (h' : good_pair_condition_probabilistic_independence_bounds_4 g' s' d cartan_matrix_condition) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → distribution_concentration_property p 0 (M α β) = 0) ∧
      ∀ α, apply_group_element_at_index g' (π α) = ∑ β, M α β • apply_group_element_at_index g β := by
  obtain ⟨π, hπ⟩ := fin_perm_between_subsets h.2.1 h'.2.1 (h.good_map_finrank_eq_card.symm.trans h'.good_map_finrank_eq_card)
  have hIn : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (g⁻¹ * g') d := degree_preservation_mul (degree_preservation_inv h.1) h'.1
  refine ⟨π, _, permuted_matrix_is_unit_independent_family_triangular_decomposition_3 hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g' (π α)) ∈ cartan_matrix_condition :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, second_component_2⟩ := (mem_restricted_ghost_iff.1 h).2.2 ▸ hmem
    have h_main_bound_2 : reduce_mod_p_probabilistic_independence_bounds_3 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show reduce_mod_p_probabilistic_independence_bounds_3 ((g⁻¹).1 (apply_group_element_at_index g' (π α))) = y
      rw [← zmod_homomorphism_commutes_with_map, ← second_component_2, LinearEquiv.coe_coe, map_inv]
      exact (zmod_char_group_homomorphism g).1.symm_apply_apply y
    show reduce_mod_p_probabilistic_independence_bounds_3 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [h_main_bound_2]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (generator_in_span_modular_pair_constructions.1 hy hb)
  · have hx := finsupp_range_decomposition_independent_family_triangular_decomposition_3
      (ring_hom_image_preserves hIn (single_mem_finitely_supported_submodule (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc apply_group_element_at_index g' (π α) = g.1 ((g⁻¹ * g').1 (single_finsupp_probabilistic_independence_bounds (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem good_map_kernel_decomposition {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) :
    ∃ (g : transfer_structure_congruence p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l) ∧ apply_group_element_at_index g i = single_finsupp_probabilistic_independence_bounds i ∧
    (∀ l, (apply_group_element_at_index g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      good_pair_condition_probabilistic_independence_bounds_4 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d) := by
  classical
  obtain ⟨phi_bound, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine phi_bound (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have h_phi : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (localization_at_prime_derivation_existence_localization p j) := Finsupp.linearCombination _ c with h_cod_restrict
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [h_cod_restrict, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (single_finsupp_probabilistic_independence_bounds i)) := by rw [single_finsupp_probabilistic_independence_bounds, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : transfer_structure_congruence p j := dilatransvection_to_triangular ψ (single_finsupp_probabilistic_independence_bounds i) hunit hψ
  have hfr : ∀ l, apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l + c l • single_finsupp_probabilistic_independence_bounds i := fun l => by rw [apply_group_element_at_index, shear_map_formula, single_finsupp_probabilistic_independence_bounds, hψs]
  have group_element_eq : apply_group_element_at_index g i = single_finsupp_probabilistic_independence_bounds i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (apply_group_element_at_index g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, group_element_eq, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have fiber_product_construction : i < d := Finset.mem_range.1 (htd hi)
  have hIn : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d := shear_preserves_degree hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (single_mem_finitely_supported_submodule (Finset.mem_range.2 fiber_product_construction))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (local_data_structure_p_adic_valuation_galois_2 p d) := finsupp_finite_dimensional _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, coeff_support_subset ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single, single_finsupp_probabilistic_independence_bounds, coeff_of_single, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation l hl'.1, teichmuller_val_lift, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, fiber_product_construction]
  · have hlt : LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d < local_data_structure_p_adic_valuation_galois_2 p d := lt_of_le_of_ne inf_le_right fun h =>
      h_phi (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d by
        rw [h]; exact single_mem_finitely_supported_submodule (Finset.mem_range.2 fiber_product_construction)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (local_data_structure_p_adic_valuation_galois_2 p d) = d := by
      rw [show local_data_structure_p_adic_valuation_galois_2 p d = closure_transfer_across_spans (ZMod p) (Finset.range d) from rfl, finrank_low_degree_submodule, Finset.card_range]
    rw [span_image_eq_map_submodule, LinearEquiv.finrank_map_eq, finrank_low_degree_submodule,
      Finset.card_erase_of_mem (Finset.mem_range.2 fiber_product_construction), Finset.card_range]
    omega

end conditional_lift_independence

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

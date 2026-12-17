module

public import Proofs.selective_lift_construction
public import Proofs.finitely_supported_decomp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {indexing_structure h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)}

namespace conditional_lift_independence
theorem linear_le_two_pow (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def mk_word : transfer_structure_congruence p j →* eventually_stabilizing_equiv (ZMod p) := (surjective_ring_hom_lift (p := p) (n := j)).choose
theorem teichmuller_lift_commutes_with_reduction (g : transfer_structure_congruence p j) (a : localization_at_prime_derivation_existence_localization p j) : (mk_word g).1 (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a) :=
  (surjective_ring_hom_lift (p := p) (n := j)).choose_spec.2.1 g a
theorem gen_sub_iterate {h : eventually_stabilizing_equiv (ZMod p)} (hh : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations h d) : ∃ g : transfer_structure_congruence p j, mk_word g = h ∧ eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d :=
  (surjective_ring_hom_lift (p := p) (n := j)).choose_spec.2.2 h d hh

theorem coe_nat_zmod_lift (n : ℕ) : zmod_digit_extraction p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem coe_zmod_p_lift (x : ZMod p) : zmod_digit_extraction p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [coe_nat_zmod_lift, ZMod.natCast_zmod_val]
theorem eq_coe (a : localization_at_prime_derivation_existence_localization p j) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 a l = zmod_digit_extraction p 0 (a l) := rfl
theorem single_image (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  rw [reduce_mod_p_probabilistic_independence_bounds_2, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), coe_nat_zmod_lift, Nat.cast_one]
theorem coeff_additive_scaled_grid_lattice (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (a + b) = reduce_mod_p_probabilistic_independence_bounds_2 a + reduce_mod_p_probabilistic_independence_bounds_2 b := Finsupp.ext fun _ => digit_zero_additive_probabilistic_independence_bounds_2 _ _
theorem coeff_smul_compat (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (c • a) = zmod_digit_extraction p 0 c • reduce_mod_p_probabilistic_independence_bounds_2 a :=
  Finsupp.ext fun _ => digit_zero_multiplicative_probabilistic_independence_bounds_2 _ _
theorem surjective_independent_family_triangular_decomposition : Function.Surjective (reduce_mod_p_probabilistic_independence_bounds_2 : localization_at_prime_derivation_existence_localization p j → finsupp_zmod_p p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => coe_zmod_p_lift (v l)⟩
theorem support_preservation {a : localization_at_prime_derivation_existence_localization p j} (h : a.support ⊆ s) : reduce_mod_p_probabilistic_independence_bounds_2 a ∈ card_product_bound_T (ZMod p) s :=
  mem_finitely_supported_submodule_iff.2 (Finsupp.support_mapRange.trans h)
theorem teichmuller_lift_single (g : transfer_structure_congruence p j) (l : ℕ) : (mk_word g).1 (Finsupp.single l 1) = reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g l) := by
  rw [← teichmuller_lift_commutes_with_reduction, single_image]
theorem eval_coeff_nonzero (g : transfer_structure_congruence p j) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g l) ≠ 0 := by
  rw [← teichmuller_lift_single]
  simp
theorem teichmuller_lift_preserves_order (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations (mk_word g) d :=
  ⟨fun l hl => by rw [teichmuller_lift_single, adjugate_matrix_from_b, hg.1 l hl, single_image],
    fun l hl => by rw [teichmuller_lift_single]; exact mem_finitely_supported_submodule_iff.1 (support_preservation (hg.2 l hl))⟩
theorem p_adic_ball_monotone {d d' : ℕ} (h : d ≤ d') : adjoint_pair_cyclic_intertwiner_eigenvector p d ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem is_gen_iff_char : sc_good_map_lattice g s d indexing_structure ↔
    eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d ∧ s ⊆ Finset.range d ∧ indexing_structure = (card_product_bound_T (ZMod p) s).map (mk_word g).1.toLinearMap := by
  simp only [sc_good_map_lattice, finitely_supported_submodule_eq_span, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, teichmuller_lift_single]
theorem full_range_generates (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) : sc_good_map_lattice g (Finset.range d) d (adjoint_pair_cyclic_intertwiner_eigenvector p d) :=
  is_gen_iff_char.2 ⟨hg, subset_rfl, (triangular_maps_low_support_to_self (teichmuller_lift_preserves_order hg)).symm⟩
theorem empty_generates_bot (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) : sc_good_map_lattice g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem singleton_generates_span (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {i : ℕ} (hi : i < d) :
    sc_good_map_lattice g {i} d (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g i)}) := ⟨hg, by simpa using hi, by simp⟩
end conditional_lift_independence
open conditional_lift_independence

namespace sc_good_map_lattice
theorem finrank_eq_card_linear_solvability_generating_sets (h : sc_good_map_lattice g s d indexing_structure) : Module.finrank (ZMod p) indexing_structure = s.card := by
  rw [(is_gen_iff_char.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_span_finsupp_eq_card]
theorem mono (h : sc_good_map_lattice g s d indexing_structure) {d' : ℕ} (hd : d ≤ d') : sc_good_map_lattice g s d' indexing_structure :=
  ⟨triangular_degree_monotone h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem sup_2 (h : sc_good_map_lattice g s d indexing_structure) (h' : sc_good_map_lattice g s' d h_cartan_matrix) : sc_good_map_lattice g (s ∪ s') d (indexing_structure ⊔ h_cartan_matrix) := by
  refine is_gen_iff_char.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(is_gen_iff_char.1 h).2.2, (is_gen_iff_char.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem combine_x (h : sc_good_map_lattice g s d indexing_structure) (h' : sc_good_map_lattice g s' d h_cartan_matrix) : sc_good_map_lattice g (s ∩ s') d (indexing_structure ⊓ h_cartan_matrix) := by
  refine is_gen_iff_char.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(is_gen_iff_char.1 h).2.2, (is_gen_iff_char.1 h').2.2, ← Submodule.map_inf _ (mk_word g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : sc_good_map_lattice g s d indexing_structure) (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g' d) (e : ∀ a, reduce_mod_p_probabilistic_independence_bounds_2 a ∈ indexing_structure ↔ reduce_mod_p_probabilistic_independence_bounds_2 (g'.1 a) ∈ h_cartan_matrix) :
    sc_good_map_lattice (g' * g) s d h_cartan_matrix := by
  refine is_gen_iff_char.2 ⟨triangular_mul hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := surjective_independent_family_triangular_decomposition (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (is_gen_iff_char.1 h).2.2, ← teichmuller_lift_commutes_with_reduction, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (mk_word g').1.injective.eq_iff.symm
end sc_good_map_lattice

theorem exists_common_generator {indexing_structure h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ} (h : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) (h' : h_cartan_matrix ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) :
    ∃ (g : transfer_structure_congruence p j) (s s' : Finset ℕ), sc_good_map_lattice g s d indexing_structure ∧ sc_good_map_lattice g s' d h_cartan_matrix ∧ sc_good_map_lattice g (s ∪ s') d (indexing_structure ⊔ h_cartan_matrix) ∧
      sc_good_map_lattice g (s ∩ s') d (indexing_structure ⊓ h_cartan_matrix) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := submodule_pair_isometry_decomposition h h'
  obtain ⟨g, rfl, hg⟩ := gen_sub_iterate (j := j) hk
  have a := is_gen_iff_char.2 ⟨hg, hs, e⟩
  have a' := is_gen_iff_char.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.sup_2 a', a.combine_x a'⟩
theorem exists_generator_2 {indexing_structure : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ} (h : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) :
    ∃ (g : transfer_structure_congruence p j) (s : Finset ℕ), sc_good_map_lattice g s d indexing_structure :=
  let ⟨g, s, _, a, _⟩ := exists_common_generator (j := j) h h
  ⟨g, s, a⟩

namespace conditional_lift_independence
theorem exists_generator_with_vector (h : indexing_structure ≤ adjoint_pair_cyclic_intertwiner_eigenvector p d) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) (matrix_det_norm_lower_bound : a.support ⊆ Finset.range d) :
    ∃ (g : transfer_structure_congruence p j) (s : Finset ℕ) (i : ℕ), sc_good_map_lattice g s d indexing_structure ∧ i < d ∧ adjugate_matrix_from_b g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := exists_common_generator (j := j) (h_cartan_matrix := Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (support_preservation matrix_det_norm_lower_bound)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_eq_card_linear_solvability_generating_sets.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 a} = Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have ratio_le_sum_cross : reduce_mod_p_probabilistic_independence_bounds_2 v = c • Finsupp.single i 1 := (mk_word g).1.injective (by rw [teichmuller_lift_commutes_with_reduction, map_smul, teichmuller_lift_single, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - single_finsupp_probabilistic_independence_bounds i)) := by
    have : zmod_digit_extraction p 0 (v i) = c := by simpa [eq_coe] using congrArg (· i) ratio_le_sum_cross
    rw [is_unit_iff_digit_zero_ne_zero]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := diagonal_exp_weight _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations k d := dual_vanishing_on_span_implies_zero _ _ fin
    (sub_mem (triangular_reflects_low_support hs.1 (mem_finitely_supported_submodule_iff.2 matrix_det_norm_lower_bound)) (single_mem_finitely_supported_submodule (Finset.mem_range.2 hi)))
  have self : adjugate_matrix_from_b (g * k) i = g.1 v := congrArg g.1 (by simp [k, dilatransvection_to_triangular_apply])
  have other : ∀ l ≠ i, adjugate_matrix_from_b (g * k) l = adjugate_matrix_from_b g l := fun l hl => congrArg g.1 (by
    simp [k, dilatransvection_to_triangular_apply, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨triangular_mul hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem exists_int_matrix_lift (h : sc_good_map_lattice g s d indexing_structure) (h' : sc_good_map_lattice g' s' d indexing_structure) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → zmod_digit_extraction p 0 (M α β) = 0) ∧
      ∀ α, adjugate_matrix_from_b g' (π α) = ∑ β, M α β • adjugate_matrix_from_b g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_eq_card_linear_solvability_generating_sets, ← h'.finrank_eq_card_linear_solvability_generating_sets])
  have hk := triangular_mul (triangular_inv h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, permuted_matrix_is_unit_independent_family_triangular_decomposition_2 hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g' (e.extendSubtype α)) ∈ indexing_structure :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (is_gen_iff_char.1 h).2.2.le mem
    rw [adjugate_matrix_from_b, ← back, ← teichmuller_lift_commutes_with_reduction] at ex
    rw [(mk_word g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (mem_finitely_supported_submodule_iff.1 hx hm)
  · rw [adjugate_matrix_from_b, ← back, finsupp_range_decomposition_independent_family_triangular_decomposition_2 (triangular_preserves_low_support hk (single_mem_finitely_supported_submodule (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem kernel_generator_construction {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) : ∃ (g : transfer_structure_congruence p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, adjugate_matrix_from_b g l = single_finsupp_probabilistic_independence_bounds l) ∧ adjugate_matrix_from_b g i = single_finsupp_probabilistic_independence_bounds i ∧
    (∀ l, (adjugate_matrix_from_b g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → sc_good_map_lattice g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ adjoint_pair_cyclic_intertwiner_eigenvector p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (single_finsupp_probabilistic_independence_bounds l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (single_finsupp_probabilistic_independence_bounds l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (single_finsupp_probabilistic_independence_bounds i) = 0 := by simp [hψ, c]
  have tail_span : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (single_finsupp_probabilistic_independence_bounds l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := diagonal_exp_weight ψ (single_finsupp_probabilistic_independence_bounds i) (by simp [self]) (eventually_atTop.2 ⟨_, tail_span _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, adjugate_matrix_from_b g l = single_finsupp_probabilistic_independence_bounds l + ψ (single_finsupp_probabilistic_independence_bounds l) • single_finsupp_probabilistic_independence_bounds i := fun l => dilatransvection_to_triangular_apply _ _ _
  have gi : adjugate_matrix_from_b g i = single_finsupp_probabilistic_independence_bounds i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact mem_finitely_supported_submodule_iff.1 (add_mem (single_mem_finitely_supported_submodule (by simp)) (Submodule.smul_mem _ _ (single_mem_finitely_supported_submodule (by simp))))
  have opaque_X_property_from_group_data : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d := dual_vanishing_on_span_implies_zero _ _ (tail_span d hd) (single_mem_finitely_supported_submodule (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((mk_word g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (mk_word g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((mk_word g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [teichmuller_lift_single, hg, coeff_additive_scaled_grid_lattice, coeff_smul_compat, single_image, single_image, hψ, coe_zmod_p_lift, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine is_gen_iff_char.2 ⟨opaque_X_property_from_group_data, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (mk_word g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, mem_finitely_supported_submodule_iff.2 (Finset.subset_erase.2 ⟨mem_finitely_supported_submodule_iff.1 (triangular_reflects_low_support (teichmuller_lift_preserves_order opaque_X_property_from_group_data) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (mk_word g).1.injective e
    have := Finset.subset_erase.1 (mem_finitely_supported_submodule_iff.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, triangular_preserves_low_support (teichmuller_lift_preserves_order opaque_X_property_from_group_data) (mem_finitely_supported_submodule_iff.2 this.1)⟩
end conditional_lift_independence

end entropy_decomposition_determinant.probabilistic_independence_bounds

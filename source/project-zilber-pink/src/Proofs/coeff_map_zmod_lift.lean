module
public import Proofs.module_element_vanishing_2

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (vanishes_on_low_degree_basis)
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
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
namespace scaled_grid_lattice
theorem two_le_p_pow_succ_scaled_grid_lattice_3 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem teichmuller_nat_cast (n : ℕ) (hn : n < p) : distribution_concentration_property p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [distribution_concentration_property, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem teichmuller_lift_coeq (c : ZMod p) : distribution_concentration_property p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [teichmuller_nat_cast _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem coeff_of_single (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  simpa [reduce_mod_p_probabilistic_independence_bounds_3, single_finsupp_probabilistic_independence_bounds] using
    congrArg (Finsupp.single l) (teichmuller_nat_cast (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem coeff_map_additive (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a + b) = reduce_mod_p_probabilistic_independence_bounds_3 a + reduce_mod_p_probabilistic_independence_bounds_3 b :=
  Finsupp.ext fun l => by simp [reduce_mod_p_probabilistic_independence_bounds_3, digit_zero_additive_probabilistic_independence_bounds_3]
theorem coeff_map_smul_scaled_grid_lattice (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (c • a) = distribution_concentration_property p 0 c • reduce_mod_p_probabilistic_independence_bounds_3 a :=
  Finsupp.ext fun l => by simp [reduce_mod_p_probabilistic_independence_bounds_3, digit_zero_multiplicative_probabilistic_independence_bounds_3]
theorem coeff_map_surjective_scaled_grid_lattice (d : finsupp_zmod_p p) : ∃ a : localization_at_prime_derivation_existence_localization p j, reduce_mod_p_probabilistic_independence_bounds_3 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact teichmuller_lift_coeq _⟩
theorem endo_factors_through_coeff (g : transfer_structure_congruence p j) : ∃ c : eventually_basis_fixing_subgroup p, ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := exists_surjective_renaming_reduction (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem identity_coeff_at_index (l : ℕ) : apply_group_element_at_index (1 : transfer_structure_congruence p j) l = single_finsupp_probabilistic_independence_bounds l := rfl
theorem endo_coeff_nonzero (g : transfer_structure_congruence p j) (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := endo_factors_through_coeff g
  rw [apply_group_element_at_index, ← hc, coeff_of_single]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem single_independent {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : finsupp_zmod_p p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem exists_endo_with_prescribed_coeff_scaled_grid_lattice_3 {i : ℕ} {a : localization_at_prime_derivation_existence_localization p j} (ha : ¬ mem_support_pair p i (reduce_mod_p_probabilistic_independence_bounds_3 a)) :
    ∃ g : transfer_structure_congruence p j, apply_group_element_at_index g i = a ∧ ∀ l < i, apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l := by
  let v : Fin (i + 1) → localization_at_prime_derivation_existence_localization p j := Fin.snoc (fun k : Fin i => single_finsupp_probabilistic_independence_bounds k) a
  have boolean_component_weight : (fun k => reduce_mod_p_probabilistic_independence_bounds_3 (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : finsupp_zmod_p p)) (reduce_mod_p_probabilistic_independence_bounds_3 a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, coeff_of_single]) k
  have indep : LinearIndependent (ZMod p) fun k => reduce_mod_p_probabilistic_independence_bounds_3 (v k) := by
    rw [boolean_component_weight, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem support_zero_iff_eq_zero {d : finsupp_zmod_p p} : mem_support_pair p 0 d ↔ d = 0 := by
  simp [mem_support_pair, Finset.subset_empty]
theorem nonvanishing_implies_nonzero {i : ℕ} {d : finsupp_zmod_p p} (h : ¬ mem_support_pair p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [mem_support_pair])
theorem exists_polynomial_evaluating_to_element {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : ∃ g : transfer_structure_congruence p j, apply_group_element_at_index g 0 = a := by
  obtain ⟨g, hg, -⟩ := exists_endo_with_prescribed_coeff_scaled_grid_lattice_3 (i := 0) (a := a) (by rwa [support_zero_iff_eq_zero])
  exact ⟨g, hg⟩
theorem finsupp_support_eventually_bounded_scaled_grid_lattice_3 {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem span_le_truncation {d : finsupp_zmod_p p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ local_data_structure_p_adic_valuation_galois_2 p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem span_eventually_le_truncation (d : finsupp_zmod_p p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ local_data_structure_p_adic_valuation_galois_2 p n :=
  (finsupp_support_eventually_bounded_scaled_grid_lattice_3 d).mono fun _ h => span_le_truncation h
theorem lapply_is_additive (i : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem nonzero_element_has_nonvanishing_functional {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∃ φ : complex_structure_matrix p, is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, lapply_is_additive l, by simpa using hl⟩
theorem is_nonzero_vanishing_eventually.continuous_functional_vanishes_on_singletons_eventually {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem bounded_support_implies_functional_zero {φ : complex_structure_matrix p} {i : ℕ} (hφ : vanishes_on_low_degree_basis p i φ) {d : finsupp_zmod_p p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem continuous_functional_invariant_under_shift {g : transfer_structure_congruence p j} {i : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g i) {c : eventually_basis_fixing_subgroup p}
    (hc : ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a))
    {φ : complex_structure_matrix p} (hφ : vanishes_on_low_degree_basis p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 (single_finsupp_probabilistic_independence_bounds l)) by rw [← hc, coeff_of_single]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact bounded_support_implies_functional_zero hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (coeff_of_single l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def morphism_phi_j (j : ℕ) : OnePoint (ZMod p) → localization_at_prime_derivation_existence_localization p j
  | OnePoint.infty => single_finsupp_probabilistic_independence_bounds 1
  | (s : ZMod p) => single_finsupp_probabilistic_independence_bounds 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1
def one_point_to_finsupp_alt (j : ℕ) : OnePoint (ZMod p) → localization_at_prime_derivation_existence_localization p j
  | OnePoint.infty => single_finsupp_probabilistic_independence_bounds 0
  | (_ : ZMod p) => single_finsupp_probabilistic_independence_bounds 1
omit [Fact p.Prime] in
theorem evaluation_of_decomposition_scaled_grid_lattice_2 (v : OnePoint (ZMod p)) : lift_to_zmod_p_pow (morphism_phi_j j v) = one_point_linear_combo (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show four_point_cayley_matrix _ even_embedding (single_finsupp_probabilistic_independence_bounds 0 + _ • single_finsupp_probabilistic_independence_bounds 1) = _
    rw [binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
    rfl
omit [Fact p.Prime] in
theorem evaluation_of_decomposition_scaled_grid_lattice_3 (v : OnePoint (ZMod p)) :
    lift_to_zmod_p_pow (one_point_to_finsupp_alt j v) = one_point_swap_combo (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem coefficient_of (v : OnePoint (ZMod p)) :
    reduce_mod_p_probabilistic_independence_bounds_3 (morphism_phi_j j v) = one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact coeff_of_single 1
  | coe s =>
    show reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 + _ • single_finsupp_probabilistic_independence_bounds 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_of_single, coeff_of_single, teichmuller_lift_coeq]
omit [Fact p.Prime] in
theorem support_of_and_bounded (v : OnePoint (ZMod p)) :
    (morphism_phi_j j v).support ⊆ Finset.range 2 ∧ (one_point_to_finsupp_alt j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : localization_at_prime_derivation_existence_localization p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [morphism_phi_j, n0 x hx], h _ fun x hx => by simp [one_point_to_finsupp_alt, n0 x hx]⟩
theorem exists_generating_polynomial_for_projective_pair (v : OnePoint (ZMod p)) :
    ∃ g : transfer_structure_congruence p j, apply_group_element_at_index g 0 = morphism_phi_j j v ∧ apply_group_element_at_index g 1 = one_point_to_finsupp_alt j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index (1 : transfer_structure_congruence p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => reduce_mod_p_probabilistic_independence_bounds_3 (![morphism_phi_j j v, one_point_to_finsupp_alt j v] k) := by
    rw [show (fun k => reduce_mod_p_probabilistic_independence_bounds_3 (![morphism_phi_j j v, one_point_to_finsupp_alt j v] k)) = ![reduce_mod_p_probabilistic_independence_bounds_3 (morphism_phi_j j v), reduce_mod_p_probabilistic_independence_bounds_3 (one_point_to_finsupp_alt j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [morphism_phi_j, one_point_to_finsupp_alt, coeff_of_single] using single_independent (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, coefficient_of (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [one_point_linear_evaluation, one_point_to_finsupp_alt, coeff_of_single] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow _ indep Fin.valEmbedding
  have g_at_base : apply_group_element_at_index g 0 = morphism_phi_j j v := hg 0
  have g1 : apply_group_element_at_index g 1 = one_point_to_finsupp_alt j v := hg 1
  refine ⟨g, g_at_base, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    g_at_base, g1, identity_coeff_at_index]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {single_finsupp_probabilistic_independence_bounds 0 + _ • single_finsupp_probabilistic_independence_bounds 1, single_finsupp_probabilistic_independence_bounds 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end scaled_grid_lattice
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

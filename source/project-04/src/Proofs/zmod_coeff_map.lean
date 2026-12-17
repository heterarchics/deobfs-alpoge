module

public import Proofs.p_adic_series_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace scaled_grid_lattice

theorem prime_pow_ge_two : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem coe_nat_zmod_lift (n : ℕ) (hn : n < p) : zmod_digit_extraction p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [zmod_digit_extraction, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem cast_zmod_val_lift_eq (c : ZMod p) : zmod_digit_extraction p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [coe_nat_zmod_lift _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem single_image (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j) = Finsupp.single l 1 := by
  have one : zmod_digit_extraction p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using coe_nat_zmod_lift (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [reduce_mod_p_probabilistic_independence_bounds_2, Finsupp.mapRange_single, one]

theorem coeff_additive_scaled_grid_lattice (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (a + b) = reduce_mod_p_probabilistic_independence_bounds_2 a + reduce_mod_p_probabilistic_independence_bounds_2 b :=
  Finsupp.ext fun l => digit_zero_additive_probabilistic_independence_bounds_2 (a l) (b l)

theorem coeff_smul_compat (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (c • a) = zmod_digit_extraction p 0 c • reduce_mod_p_probabilistic_independence_bounds_2 a :=
  Finsupp.ext fun l => digit_zero_multiplicative_probabilistic_independence_bounds_2 c (a l)

theorem coeff_surjective_scaled_grid_lattice (d : finsupp_zmod_p p) : ∃ a : localization_at_prime_derivation_existence_localization p j, reduce_mod_p_probabilistic_independence_bounds_2 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => cast_zmod_val_lift_eq (d l)⟩

theorem admissible_sequence_has_limit (g : transfer_structure_congruence p j) : ∃ c : eventually_basis_fixing_subgroup p, ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a) :=
  let ⟨b, _, hb, _⟩ := surjective_ring_hom_lift (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem eval_one_eq_basis (l : ℕ) : derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) l = single_finsupp_probabilistic_independence_bounds l := rfl

theorem eval_coeff_nonzero (g : transfer_structure_congruence p j) (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := admissible_sequence_has_limit g
  rw [← hc, single_image]
  simp

theorem single_linear_independent {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : finsupp_zmod_p p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem exists_endo_with_prescribed_coeff_scaled_grid_lattice_2 {i : ℕ} {a : localization_at_prime_derivation_existence_localization p j} (ha : ¬ mem_support_pair p i (reduce_mod_p_probabilistic_independence_bounds_2 a)) :
    ∃ g : transfer_structure_congruence p j, derivation_wronskian_property_transfer g i = a ∧ ∀ l < i, derivation_wronskian_property_transfer g l = single_finsupp_probabilistic_independence_bounds l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      reduce_mod_p_probabilistic_independence_bounds_2 ((Fin.snoc (fun l : Fin i => single_finsupp_probabilistic_independence_bounds l) a : Fin (i + 1) → localization_at_prime_derivation_existence_localization p j) l) := by
    have e := Fin.comp_snoc (reduce_mod_p_probabilistic_independence_bounds_2 : localization_at_prime_derivation_existence_localization p j → finsupp_zmod_p p) (fun l : Fin i => single_finsupp_probabilistic_independence_bounds l) a
    rw [← Function.comp_def reduce_mod_p_probabilistic_independence_bounds_2, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, single_image]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : finsupp_zmod_p p)) ≤ transitive_property_def p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := chain_factorization _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem divisibility_zero_iff_eq_zero {d : finsupp_zmod_p p} : mem_support_pair p 0 d ↔ d = 0 := by simp [mem_support_pair]

theorem not_divisible_implies_nonzero {i : ℕ} {d : finsupp_zmod_p p} (h : ¬ mem_support_pair p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [mem_support_pair])

theorem exists_endo_eval_zero_eq {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : ∃ g : transfer_structure_congruence p j, derivation_wronskian_property_transfer g 0 = a :=
  (exists_endo_with_prescribed_coeff_scaled_grid_lattice_2 (i := 0) (by rwa [divisibility_zero_iff_eq_zero])).imp fun _ h => h.1

theorem finsupp_support_eventually_bounded_scaled_grid_lattice_2 {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem span_singleton_le_filtration {d : finsupp_zmod_p p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ transitive_property_def p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem span_singleton_eventually_le_filtration (d : finsupp_zmod_p p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ transitive_property_def p n :=
  (finsupp_support_eventually_bounded_scaled_grid_lattice_2 d).mono fun _ => span_singleton_le_filtration

theorem zmodq_module_extension {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∃ φ : witt_vector_height_bounds p, is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem finsupp_lapply_property (i : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem is_nonzero_vanishing_eventually.filtration_functional_vanishes_on_single {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem functional_invariant_under_change_of_basis {g : transfer_structure_congruence p j} {i : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g i) {c : eventually_basis_fixing_subgroup p} (hc : ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a))
    {φ : witt_vector_height_bounds p} (hφ : vanishes_on_basis_below p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have existence_nonzero_denominator : ∀ d : finsupp_zmod_p p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← single_image (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [existence_nonzero_denominator (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), single_image, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def morphism_phi_j (j : ℕ) : OnePoint (ZMod p) → localization_at_prime_derivation_existence_localization p j
  | OnePoint.infty => single_finsupp_probabilistic_independence_bounds 1
  | (s : ZMod p) => single_finsupp_probabilistic_independence_bounds 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 1
def morphism_psi_j (j : ℕ) : OnePoint (ZMod p) → localization_at_prime_derivation_existence_localization p j
  | OnePoint.infty => single_finsupp_probabilistic_independence_bounds 0
  | (_ : ZMod p) => single_finsupp_probabilistic_independence_bounds 1

omit [Fact p.Prime] in
theorem phi_j_compatibility (v : OnePoint (ZMod p)) : lift_to_zmod_p_pow (morphism_phi_j j v) = one_point_linear_combination (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (eval_poly_add_gl2_transform_polynomials even_embedding _ _).trans (by rw [vandermonde_smul_C]; rfl)

omit [Fact p.Prime] in
theorem psi_j_compatibility (v : OnePoint (ZMod p)) : lift_to_zmod_p_pow (morphism_psi_j j v) = one_point_swap_projection (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1)) v := by
  cases v <;> rfl

theorem phi_j_single_formula (v : OnePoint (ZMod p)) :
    reduce_mod_p_probabilistic_independence_bounds_2 (morphism_phi_j j v) = one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact single_image 1
  | coe s => exact (coeff_additive_scaled_grid_lattice _ _).trans (by rw [coeff_smul_compat, cast_zmod_val_lift_eq, single_image, single_image]; rfl)

omit [Fact p.Prime] in
theorem phi_psi_support_bounded (v : OnePoint (ZMod p)) :
    (morphism_phi_j j v).support ⊆ Finset.range 2 ∧ (morphism_psi_j j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem exists_g_spanning_equivalence (v : OnePoint (ZMod p)) : ∃ g : transfer_structure_congruence p j, derivation_wronskian_property_transfer g 0 = morphism_phi_j j v ∧ derivation_wronskian_property_transfer g 1 = morphism_psi_j j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => reduce_mod_p_probabilistic_independence_bounds_2 ((![morphism_phi_j j v, morphism_psi_j j v] : Fin 2 → localization_at_prime_derivation_existence_localization p j) l) := by
    have e : (fun l : Fin 2 => reduce_mod_p_probabilistic_independence_bounds_2 ((![morphism_phi_j j v, morphism_psi_j j v] : Fin 2 → localization_at_prime_derivation_existence_localization p j) l)) =
        ![reduce_mod_p_probabilistic_independence_bounds_2 (morphism_phi_j j v), reduce_mod_p_probabilistic_independence_bounds_2 (morphism_psi_j j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, phi_j_single_formula]
    cases v with
    | infty => simpa [one_point_linear_evaluation, morphism_psi_j, single_image] using single_linear_independent (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [one_point_linear_evaluation, morphism_psi_j, single_image] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := chain_factorization _ ind Fin.valEmbedding
  have h₀ : derivation_wronskian_property_transfer g 0 = morphism_phi_j j v := hg 0
  have h₁ : derivation_wronskian_property_transfer g 1 = morphism_psi_j j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, eval_one_eq_basis]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, morphism_phi_j, morphism_psi_j]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end scaled_grid_lattice

end entropy_decomposition_determinant.probabilistic_independence_bounds

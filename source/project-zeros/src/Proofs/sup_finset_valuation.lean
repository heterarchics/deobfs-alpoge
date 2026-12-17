module

public import Proofs.finsupp_char_coeff
import Proofs.finitely_generated_submodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

section permutation_encoding_structure

private def index_split (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def sup_over_finset (p m : ℕ) (s : Finset ℕ) : cost_structure p m := ⨆ l ∈ s, span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r 1 l) (m + 3 - l)

private def default_sup_element (p m : ℕ) : cost_structure p m := sup_over_finset p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem sup_element_fg (s : Finset ℕ) : (sup_over_finset p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem sup_over_finset_le_supported (s : Finset ℕ) :
    sup_over_finset p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem le_hyp_outside {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : sup_over_finset p m s ≤ hyp 1 a :=
  (sup_over_finset_le_supported s).trans fun _ boolean_component_weight => hyp_one_iff_vanishes.2 ((Finsupp.mem_supported' _ _).1 boolean_component_weight a h)

omit [Fact p.Prime] in
private theorem sup_over_finset_erase_decompose {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    sup_over_finset p m s = span_scaled_element (single_finsupp_probabilistic_independence_bounds a) (m + 3 - a) ⊔ sup_over_finset p m (s.erase a) := by
  unfold sup_over_finset
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem scalar_shift_valuation_identity {i : ℕ} (hi : i ≤ m + 1) (a : finsupp_zmod_p_pow p m) :
    span_scaled_element a (m + 3 - (i + 2)) = q0_pow_2b_minus_1 (p ^ i • a) := by
  rw [span_scaled_element, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem aux_function_bounded_by_supported_finsupp (i a b : ℕ) :
    (build_lattice_element i a b 0 : cost_structure p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [build_lattice_element, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem decompose_module_map_teichmuller {i : ℕ} (hi : i ≤ m) : default_sup_element p m = build_lattice_element i (index_split m i) (index_split m (i + 1)) 0 ⊔
    sup_over_finset p m (((Finset.Ico 2 (m + 3)).erase (index_split m i)).erase (index_split m (i + 1))) := by
  have h0 : index_split m i = i + 2 := by unfold index_split; split <;> omega
  rw [default_sup_element, h0, sup_over_finset_erase_decompose (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    scalar_shift_valuation_identity (i := i) (by omega), build_lattice_element, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : index_split m (i + 1) = i + 3 := by unfold index_split; split <;> omega
    rw [h1,
      sup_over_finset_erase_decompose (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      scalar_shift_valuation_identity (i := i + 1) (by omega)]
  · have h1 : index_split m (i + 1) = 1 := by unfold index_split; split <;> omega
    have e1 : (p ^ (i + 1) • single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show q0_pow_2b_minus_1 (0 : finsupp_zmod_p_pow p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem cross_index_norm_bound {v : finsupp_zmod_p_pow p m} {c : ℕ} (h : v c = 0) : q0_pow_2b_minus_1 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 h)

omit [Fact p.Prime] in
private theorem disjoint_hyp {v : finsupp_zmod_p_pow p m} (boolean_component_weight : v 0 = 1) {N : cost_structure p m} (hN : N ≤ hyp 1 0) :
    Disjoint (q0_pow_2b_minus_1 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [boolean_component_weight] using hyp_one_iff_vanishes.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem sup_join_absorb {v w : finsupp_zmod_p_pow p m} {N : cost_structure p m} (hw : w ∈ N) :
    q0_pow_2b_minus_1 (v + w) ⊔ N = q0_pow_2b_minus_1 v ⊔ N := by
  have key : ∀ {v w : finsupp_zmod_p_pow p m}, w ∈ N → q0_pow_2b_minus_1 (v + w) ⊔ N ≤ q0_pow_2b_minus_1 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end permutation_encoding_structure

namespace equivariant_zeta_structure
def is_fourier_type (N : cost_structure p m) (x : adjoin_degree_subfield p m ι) : Prop :=
  approx_convergence p (fun D i => X.one_point_to_k x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ N
variable {X} {N : cost_structure p m} {x y : adjoin_degree_subfield p m ι}
theorem is_fourier_type.zero_2 : X.is_fourier_type N (0 : adjoin_degree_subfield p m ι) :=
  approx_convergence.of_equality fun D i => by rw [X.coeff_map_zero]

private theorem is_fourier_type.shift (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.is_fourier_type N x) (y : adjoin_degree_subfield p m ι) :
    approx_convergence p (fun D i => X.one_point_to_k (y + x) D i ⊞₂ X.ζ N) fun D i => X.one_point_to_k y D i ⊞₂ X.ζ N := by
  have L : ∀ z, approx_convergence p (fun D i => X.nested_aeval_evaluation_map y D i • (X.one_point_to_k z D i ⊞₂ X.ζ N))
      fun D i => X.one_point_to_k (y + z) D i ⊞₂ X.ζ N := fun z =>
    (approx_convergence.of_equality fun D i => by rw [val_preserving_equiv_subgroup.smul_dist_add, X.smul_zeta_identity y D i h hN]).trans
      ((X.add_coefficient_product y z).box (approx_convergence.norm_self_le fun _ _ => X.ζ N))
  unfold is_fourier_type at hx
  refine (L x).symm.trans ((hx.smul (X.nested_aeval_evaluation_map y)).trans ?_)
  simpa only [add_zero, X.coeff_map_zero] using L 0

theorem is_fourier_type.add (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.is_fourier_type N x) (hy : X.is_fourier_type N y) :
    X.is_fourier_type N (x + y) :=
  (is_fourier_type.shift h hN hy x).trans hx

theorem is_fourier_type.tag_negate (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.is_fourier_type N x) : X.is_fourier_type N (-x) := by
  have S := is_fourier_type.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (approx_convergence.of_equality fun D i => by rw [X.coeff_map_zero])

variable (X)

private theorem specific_element : X.is_fourier_type (default_sup_element p m) (char_coeff_map_range (1 : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (single_finsupp_probabilistic_independence_bounds (index_split m 0))) := by
  have h0 : index_split m 0 = 2 := by unfold index_split; split <;> omega
  have e : char_coeff_map_range (1 : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (single_finsupp_probabilistic_independence_bounds (index_split m 0) : finsupp_zmod_p_pow p m) = Finsupp.single 1 (single_finsupp_probabilistic_independence_bounds 2) := by
    simpa [h0, teichmuller_map_one] using eval_smul_single_module_map_teichmuller_3 (p := p) (m := m) (1 : ℤ) (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (single_finsupp_probabilistic_independence_bounds 2)
  have mem : (single_finsupp_probabilistic_independence_bounds 2 : finsupp_zmod_p_pow p m) ∈ default_sup_element p m := by
    rw [default_sup_element, sup_over_finset_erase_decompose (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), scalar_shift_valuation_identity (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : finsupp_zmod_p_pow p m) (boolean_component_weight : v 0 = 1) : X.ζ (q0_pow_2b_minus_1 v ⊔ default_sup_element p m) = X.ζ (q0_pow_2b_minus_1 v) ⊞₂ X.ζ (default_sup_element p m) :=
    X.zeta_join_disjoint (.inl (Submodule.fg_span_singleton _)) (.inl (sup_element_fg _))
      (disjoint_hyp boolean_component_weight (le_hyp_outside (by simp)))
  unfold is_fourier_type
  rw [e]
  refine ((X.finsupp_single_x (single_finsupp_probabilistic_independence_bounds 2)).box (approx_convergence.norm_self_le fun _ _ => X.ζ (default_sup_element p m))).trans (approx_convergence.of_equality fun D i => ?_)
  show X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds 2 : finsupp_zmod_p_pow p m).erase 0)) ⊞₂ X.ζ (default_sup_element p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), sup_join_absorb mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)

variable (a b) in
private def conjugation_element_witt_ring_over_predicate_3 (D : ℕ) (x : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x) * (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹

private theorem zeta_scalar_action_trivial (D : ℕ) (x : ι) (h : fg_or_eventually N) (hN : N ≤ hyp 1 a) :
    X.conjugation_element_witt_ring_over_predicate_3 a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.wedge_smul_zeta_fix a (single_finsupp_probabilistic_independence_bounds b) D r h hN
  rw [conjugation_element_witt_ring_over_predicate_3, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem differential_operator_congruence (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    approx_convergence p (fun D x => X.conjugation_element_witt_ring_over_predicate_3 a b s t D x • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D x)
      (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + -char_coeff_map_range (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b))) := by
  have h0 : ∀ u, (0 : adjoin_degree_subfield p m ι) u a = 0 := fun _ => rfl
  have h1 := eval_vanishes_at_distinct_index hab (-(single_element s * χ)) h0
  have h2 := eval_vanishes_at_distinct_index hab (single_element (s + t) * χ) h1
  refine (approx_convergence.of_equality fun D x => ?_).trans
    ((((X.inverse_scaling_witt_ring_over_predicate ha χ h0 hb hab s).smul fun D x => X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x)).smul
      fun D x => (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹).trans
    (((X.scaling_witt_ring_over_predicate ha χ h1 hb hab (s + t)).smul fun D x => (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹).trans
      ((X.inverse_scaling_witt_ring_over_predicate ha χ h2 hb hab t).trans (approx_convergence.of_equality fun D x => congrArg (X.one_point_to_k · D x)
        (by rw [add_zero, ← eval_additive_module_map_teichmuller, ← eval_additive_module_map_teichmuller, ← eval_negation, additivity_defect]; congr 2; ring)))))
  rw [conjugation_element_witt_ring_over_predicate_3, mul_smul, mul_smul, add_zero]

private theorem vanishing_transfer_between_roots (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : fg_or_eventually N)
    (hN : N ≤ hyp 1 0)
    (rel : approx_convergence p (fun D x => X.conjugation_element_witt_ring_over_predicate_3 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}
    (hχ : X.is_fourier_type N (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a))) : X.is_fourier_type N (char_coeff_map_range (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b)) := by
  have H : X.is_fourier_type N (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + -char_coeff_map_range (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b)) := by
    have hz : (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0) : cost_structure p m) ≤ hyp 1 a :=
      cross_index_norm_bound (Finsupp.single_eq_of_ne ha)
    unfold is_fourier_type at hχ ⊢
    refine ((X.differential_operator_congruence s t ha hb hab χ).box rel).symm.trans ?_
    refine (approx_convergence.of_equality fun D x => (val_preserving_equiv_subgroup.smul_dist_add _ _ _).symm).trans
      ((hχ.smul (X.conjugation_element_witt_ring_over_predicate_3 a b s t)).trans ?_)
    refine (approx_convergence.of_equality fun D x => ?_).trans ((approx_convergence.norm_self_le fun _ _ => X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))).box rel)
    rw [val_preserving_equiv_subgroup.smul_dist_add, X.zeta_scalar_action_trivial s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (is_fourier_type.tag_negate h hN H).add h hN hχ

private theorem operator_congruence_for_consecutive_roots {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    approx_convergence p (fun D x => X.conjugation_element_witt_ring_over_predicate_3 (index_split m i) (index_split m (i + 1)) s t D x • X.ζ (default_sup_element p m))
      fun _ _ => X.ζ (default_sup_element p m) := by
  have hab : index_split m i ≠ index_split m (i + 1) := by unfold index_split; split <;> split <;> omega
  have preliminaries_imply_period_matrix_exists : fg_or_eventually (build_lattice_element i (index_split m i) (index_split m (i + 1)) 0 : cost_structure p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [decompose_module_map_teichmuller hi, X.zeta_join_disjoint preliminaries_imply_period_matrix_exists (.inl (sup_element_fg _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (aux_function_bounded_by_supported_finsupp _ _ _)
      (sup_over_finset_le_supported _))]
  exact (approx_convergence.of_equality fun D x => val_preserving_equiv_subgroup.smul_dist_add _ _ _).trans ((X.cocycle_identity_nonvanishing hi hab s t hst).box
    (approx_convergence.of_equality fun D x => X.zeta_scalar_action_trivial s t D x (.inl (sup_element_fg _)) (le_hyp_outside (by simp))))

end Step

private theorem product_vanishing_at_roots (s t : ℕ → ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.is_fourier_type (default_sup_element p m) (char_coeff_map_range (∏ j ∈ Finset.range i, additivity_defect (s j) (t j)) (single_finsupp_probabilistic_independence_bounds (index_split m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.specific_element
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.vanishing_transfer_between_roots (s i) (t i) (by unfold index_split; split <;> omega) (by unfold index_split; split <;> omega)
      (by unfold index_split; split <;> split <;> omega) (.inl (sup_element_fg _)) (le_hyp_outside (by simp))
      (X.operator_congruence_for_consecutive_roots (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem vanishing_implies_trivial_order {χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : X.is_fourier_type (default_sup_element p m) (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1))) :
    X.is_fourier_type ⊥ (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1)) := by
  obtain ⟨c, hc⟩ := h
  refine approx_convergence.box ⟨c, hc.mono fun D hD i => X.cancel_shifted_coincidence 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (approx_convergence.norm_self_le _)
  all_goals
    have linear_le_tower : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have h_last_bound_3 : l ≠ 0 := by omega
  · refine X.X_Over_membership (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      cross_index_norm_bound ?_⟩)
      (.inr ⟨hyp_satisfies_property 1 0, hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne h_last_bound_3.symm)⟩)
      (fun t => by
        rw [eval_coeff_smul]
        exact zsmul_mem (hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne h_last_bound_3, Finsupp.single_eq_of_ne h_last_bound_3] using hyp_one_iff_vanishes.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      cross_index_norm_bound (Finsupp.single_eq_of_ne h_last_bound_3)⟩)

theorem product_vanishes_trivially (s t : Fin (m + 1) → ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.is_fourier_type ⊥ (char_coeff_map_range (∏ j, additivity_defect (s j) (t j)) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have e :=
    X.product_vanishing_at_roots (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show index_split m (m + 1) = 1 by unfold index_split; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.vanishing_implies_trivial_order e

theorem congruence_from_power_membership {χ χ' : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : χ - χ' ∈ witt_ideal (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1))) (X.one_point_to_k (char_coeff_map_range χ' (single_finsupp_probabilistic_independence_bounds 1))) := by
  have A : fg_or_eventually (⊥ : cost_structure p m) := .inl Submodule.fg_bot
  have B : (⊥ : cost_structure p m) ≤ hyp 1 0 := bot_le
  have F : X.is_fourier_type ⊥ (char_coeff_map_range (χ - χ') (single_finsupp_probabilistic_independence_bounds 1)) := by
    have hc := mem_power_n_in_add_subgroup_closure m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.product_vanishes_trivially s t hst
    | zero => rw [eval_zero_module_map_teichmuller]; exact is_fourier_type.zero_2
    | add x y _ _ hx hy => rw [eval_additive_module_map_teichmuller]; exact hx.add A B hy
    | neg x _ hx => rw [eval_negation]; exact hx.tag_negate A B
  have S := is_fourier_type.shift A B F (char_coeff_map_range χ' (single_finsupp_probabilistic_independence_bounds 1))
  rw [← eval_additive_module_map_teichmuller, add_sub_cancel] at S
  simpa only [X.f_prime_additive.bot, op_zero_right] using S
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

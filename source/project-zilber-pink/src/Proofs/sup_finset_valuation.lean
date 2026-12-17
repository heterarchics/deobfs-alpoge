module

public import Proofs.finsupp_char_coeff
import Proofs.finitely_generated_submodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

section permutation_encoding_structure

private def trace_JAJA (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def sup_over_finset (p m : ℕ) (s : Finset ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := ⨆ l ∈ s, height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index 1 l) (m + 3 - l)

private def default_sup_element (p m : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := sup_over_finset p m (Finset.Ico 2 (m + 3))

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
    sup_over_finset p m s = height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds a) (m + 3 - a) ⊔ sup_over_finset p m (s.erase a) := by
  unfold sup_over_finset
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem eq_sum_eval {i : ℕ} (hi : i ≤ m + 1) (a : localization_at_prime_derivation_existence_localization p m) :
    height_inv_real_le_two a (m + 3 - (i + 2)) = closure_transfer_across_spans (p ^ i • a) := by
  rw [height_inv_real_le_two, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem aux_function_bounded_by_supported_finsupp (i a b : ℕ) :
    (real_to_complex i a b 0 : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [real_to_complex, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem decompose_module_map_teichmuller {i : ℕ} (hi : i ≤ m) : default_sup_element p m = real_to_complex i (trace_JAJA m i) (trace_JAJA m (i + 1)) 0 ⊔
    sup_over_finset p m (((Finset.Ico 2 (m + 3)).erase (trace_JAJA m i)).erase (trace_JAJA m (i + 1))) := by
  have h0 : trace_JAJA m i = i + 2 := by unfold trace_JAJA; split <;> omega
  rw [default_sup_element, h0, sup_over_finset_erase_decompose (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    eq_sum_eval (i := i) (by omega), real_to_complex, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : trace_JAJA m (i + 1) = i + 3 := by unfold trace_JAJA; split <;> omega
    rw [h1,
      sup_over_finset_erase_decompose (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      eq_sum_eval (i := i + 1) (by omega)]
  · have h1 : trace_JAJA m (i + 1) = 1 := by unfold trace_JAJA; split <;> omega
    have e1 : (p ^ (i + 1) • single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show closure_transfer_across_spans (0 : localization_at_prime_derivation_existence_localization p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem cross_index_norm_bound {v : localization_at_prime_derivation_existence_localization p m} {c : ℕ} (h : v c = 0) : closure_transfer_across_spans v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (hyp_one_iff_vanishes.2 h)

omit [Fact p.Prime] in
private theorem disjoint_hyp {v : localization_at_prime_derivation_existence_localization p m} (boolean_component_weight : v 0 = 1) {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (hN : N ≤ hyp 1 0) :
    Disjoint (closure_transfer_across_spans v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [boolean_component_weight] using hyp_one_iff_vanishes.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem sup_join_absorb {v w : localization_at_prime_derivation_existence_localization p m} {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (hw : w ∈ N) :
    closure_transfer_across_spans (v + w) ⊔ N = closure_transfer_across_spans v ⊔ N := by
  have key : ∀ {v w : localization_at_prime_derivation_existence_localization p m}, w ∈ N → closure_transfer_across_spans (v + w) ⊔ N ≤ closure_transfer_across_spans v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end permutation_encoding_structure

namespace equivariant_zeta_structure
def symplectic_structure (N : theta_function_properties_trace_identities_and_valuation_bounds p m) (x : modular_form_submodule p m ι) : Prop :=
  same_charpoly_under_rep p (fun D i => X.one_point_to_k x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ N
variable {X} {N : theta_function_properties_trace_identities_and_valuation_bounds p m} {x y : modular_form_submodule p m ι}
theorem symplectic_structure.integrable_zero_2 : X.symplectic_structure N (0 : modular_form_submodule p m ι) :=
  same_charpoly_under_rep.of_equality fun D i => by rw [X.coeff_map_zero]

private theorem symplectic_structure.shift (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.symplectic_structure N x) (y : modular_form_submodule p m ι) :
    same_charpoly_under_rep p (fun D i => X.one_point_to_k (y + x) D i ⊞₂ X.ζ N) fun D i => X.one_point_to_k y D i ⊞₂ X.ζ N := by
  have L : ∀ z, same_charpoly_under_rep p (fun D i => X.H_satisfies_conditions y D i • (X.one_point_to_k z D i ⊞₂ X.ζ N))
      fun D i => X.one_point_to_k (y + z) D i ⊞₂ X.ζ N := fun z =>
    (same_charpoly_under_rep.of_equality fun D i => by rw [val_preserving_equiv_subgroup.box_equivariant, X.smul_zeta_identity y D i h hN]).trans
      ((X.add_coefficient_product y z).box (same_charpoly_under_rep.identity_2 fun _ _ => X.ζ N))
  unfold symplectic_structure at hx
  refine (L x).symm.trans ((hx.smul (X.H_satisfies_conditions y)).trans ?_)
  simpa only [add_zero, X.coeff_map_zero] using L 0

theorem symplectic_structure.add (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.symplectic_structure N x) (hy : X.symplectic_structure N y) :
    X.symplectic_structure N (x + y) :=
  (symplectic_structure.shift h hN hy x).trans hx

theorem symplectic_structure.neg_2 (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.symplectic_structure N x) : X.symplectic_structure N (-x) := by
  have S := symplectic_structure.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (same_charpoly_under_rep.of_equality fun D i => by rw [X.coeff_map_zero])

variable (X)

private theorem specific_element : X.symplectic_structure (default_sup_element p m) (submatrix_2 (1 : integer_monoid_algebra (ι → positive_valuation_set p)) (single_finsupp_probabilistic_independence_bounds (trace_JAJA m 0))) := by
  have h0 : trace_JAJA m 0 = 2 := by unfold trace_JAJA; split <;> omega
  have e : submatrix_2 (1 : integer_monoid_algebra (ι → positive_valuation_set p)) (single_finsupp_probabilistic_independence_bounds (trace_JAJA m 0) : localization_at_prime_derivation_existence_localization p m) = Finsupp.single 1 (single_finsupp_probabilistic_independence_bounds 2) := by
    simpa [h0, teichmuller_map_one] using eval_smul_single_module_map_teichmuller_3 (p := p) (m := m) (1 : ℤ) (1 : ι → positive_valuation_set p) (single_finsupp_probabilistic_independence_bounds 2)
  have mem : (single_finsupp_probabilistic_independence_bounds 2 : localization_at_prime_derivation_existence_localization p m) ∈ default_sup_element p m := by
    rw [default_sup_element, sup_over_finset_erase_decompose (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), eq_sum_eval (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : localization_at_prime_derivation_existence_localization p m) (boolean_component_weight : v 0 = 1) : X.ζ (closure_transfer_across_spans v ⊔ default_sup_element p m) = X.ζ (closure_transfer_across_spans v) ⊞₂ X.ζ (default_sup_element p m) :=
    X.zeta_join_disjoint (.inl (Submodule.fg_span_singleton _)) (.inl (sup_element_fg _))
      (disjoint_hyp boolean_component_weight (le_hyp_outside (by simp)))
  unfold symplectic_structure
  rw [e]
  refine ((X.finsupp_single_x (single_finsupp_probabilistic_independence_bounds 2)).box (same_charpoly_under_rep.identity_2 fun _ _ => X.ζ (default_sup_element p m))).trans (same_charpoly_under_rep.of_equality fun D i => ?_)
  show X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds 2 : localization_at_prime_derivation_existence_localization p m).erase 0)) ⊞₂ X.ζ (default_sup_element p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), sup_join_absorb mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → positive_valuation_set p)

variable (a b) in
private def cocycle_property (D : ℕ) (x : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x) * (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹

private theorem zeta_scalar_action_trivial (D : ℕ) (x : ι) (h : fg_or_eventually N) (hN : N ≤ hyp 1 a) :
    X.cocycle_property a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.wedge_smul_zeta_fix a (single_finsupp_probabilistic_independence_bounds b) D r h hN
  rw [cocycle_property, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem differential_operator_congruence (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : integer_monoid_algebra (ι → positive_valuation_set p)) :
    same_charpoly_under_rep p (fun D x => X.cocycle_property a b s t D x • X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a)) D x)
      (X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + -submatrix_2 (χ * matrix_update_algebra_hom s t) (single_finsupp_probabilistic_independence_bounds b))) := by
  have h0 : ∀ u, (0 : modular_form_submodule p m ι) u a = 0 := fun _ => rfl
  have h1 := eval_vanishes_at_distinct_index hab (-(commutator_x s * χ)) h0
  have h2 := eval_vanishes_at_distinct_index hab (commutator_x (s + t) * χ) h1
  refine (same_charpoly_under_rep.of_equality fun D x => ?_).trans
    ((((X.inverse_scaling_witt_ring_over_predicate ha χ h0 hb hab s).smul fun D x => X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x)).smul
      fun D x => (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹).trans
    (((X.scaling_witt_ring_over_predicate ha χ h1 hb hab (s + t)).smul fun D x => (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹).trans
      ((X.inverse_scaling_witt_ring_over_predicate ha χ h2 hb hab t).trans (same_charpoly_under_rep.of_equality fun D x => congrArg (X.one_point_to_k · D x)
        (by rw [add_zero, ← strong_pred_add, ← strong_pred_add, ← eval_negation, matrix_update_algebra_hom]; congr 2; ring)))))
  rw [cocycle_property, mul_smul, mul_smul, add_zero]

private theorem vanishing_transfer_between_roots (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : fg_or_eventually N)
    (hN : N ≤ hyp 1 0)
    (rel : same_charpoly_under_rep p (fun D x => X.cocycle_property a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : integer_monoid_algebra (ι → positive_valuation_set p)}
    (hχ : X.symplectic_structure N (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a))) : X.symplectic_structure N (submatrix_2 (χ * matrix_update_algebra_hom s t) (single_finsupp_probabilistic_independence_bounds b)) := by
  have H : X.symplectic_structure N (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + -submatrix_2 (χ * matrix_update_algebra_hom s t) (single_finsupp_probabilistic_independence_bounds b)) := by
    have hz : (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ hyp 1 a :=
      cross_index_norm_bound (Finsupp.single_eq_of_ne ha)
    unfold symplectic_structure at hχ ⊢
    refine ((X.differential_operator_congruence s t ha hb hab χ).box rel).symm.trans ?_
    refine (same_charpoly_under_rep.of_equality fun D x => (val_preserving_equiv_subgroup.box_equivariant _ _ _).symm).trans
      ((hχ.smul (X.cocycle_property a b s t)).trans ?_)
    refine (same_charpoly_under_rep.of_equality fun D x => ?_).trans ((same_charpoly_under_rep.identity_2 fun _ _ => X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))).box rel)
    rw [val_preserving_equiv_subgroup.box_equivariant, X.zeta_scalar_action_trivial s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (symplectic_structure.neg_2 h hN H).add h hN hχ

private theorem operator_congruence_for_consecutive_roots {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    same_charpoly_under_rep p (fun D x => X.cocycle_property (trace_JAJA m i) (trace_JAJA m (i + 1)) s t D x • X.ζ (default_sup_element p m))
      fun _ _ => X.ζ (default_sup_element p m) := by
  have hab : trace_JAJA m i ≠ trace_JAJA m (i + 1) := by unfold trace_JAJA; split <;> split <;> omega
  have preliminaries_imply_period_matrix_exists : fg_or_eventually (real_to_complex i (trace_JAJA m i) (trace_JAJA m (i + 1)) 0 : theta_function_properties_trace_identities_and_valuation_bounds p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [decompose_module_map_teichmuller hi, X.zeta_join_disjoint preliminaries_imply_period_matrix_exists (.inl (sup_element_fg _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (aux_function_bounded_by_supported_finsupp _ _ _)
      (sup_over_finset_le_supported _))]
  exact (same_charpoly_under_rep.of_equality fun D x => val_preserving_equiv_subgroup.box_equivariant _ _ _).trans ((X.cocycle_identity_nonvanishing hi hab s t hst).box
    (same_charpoly_under_rep.of_equality fun D x => X.zeta_scalar_action_trivial s t D x (.inl (sup_element_fg _)) (le_hyp_outside (by simp))))

end Step

private theorem product_vanishing_at_roots (s t : ℕ → ι → positive_valuation_set p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.symplectic_structure (default_sup_element p m) (submatrix_2 (∏ j ∈ Finset.range i, matrix_update_algebra_hom (s j) (t j)) (single_finsupp_probabilistic_independence_bounds (trace_JAJA m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.specific_element
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.vanishing_transfer_between_roots (s i) (t i) (by unfold trace_JAJA; split <;> omega) (by unfold trace_JAJA; split <;> omega)
      (by unfold trace_JAJA; split <;> split <;> omega) (.inl (sup_element_fg _)) (le_hyp_outside (by simp))
      (X.operator_congruence_for_consecutive_roots (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem vanishing_implies_trivial_order {χ : integer_monoid_algebra (ι → positive_valuation_set p)} (h : X.symplectic_structure (default_sup_element p m) (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds 1))) :
    X.symplectic_structure ⊥ (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds 1)) := by
  obtain ⟨c, hc⟩ := h
  refine same_charpoly_under_rep.box ⟨c, hc.mono fun D hD i => X.cancel_shifted_coincidence 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (same_charpoly_under_rep.identity_2 _)
  all_goals
    have linear_le_tower : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have h_last_bound_4 : l ≠ 0 := by omega
  · refine X.X_Over_membership (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      cross_index_norm_bound ?_⟩)
      (.inr ⟨hyp_satisfies_property 1 0, hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne h_last_bound_4.symm)⟩)
      (fun t => by
        rw [eval_coeff_smul]
        exact zsmul_mem (hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne h_last_bound_4, Finsupp.single_eq_of_ne h_last_bound_4] using hyp_one_iff_vanishes.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      cross_index_norm_bound (Finsupp.single_eq_of_ne h_last_bound_4)⟩)

theorem product_vanishes_trivially (s t : Fin (m + 1) → ι → positive_valuation_set p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.symplectic_structure ⊥ (submatrix_2 (∏ j, matrix_update_algebra_hom (s j) (t j)) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have e :=
    X.product_vanishing_at_roots (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show trace_JAJA m (m + 1) = 1 by unfold trace_JAJA; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.vanishing_implies_trivial_order e

theorem congruence_from_power_membership {χ χ' : integer_monoid_algebra (ι → positive_valuation_set p)} (h : χ - χ' ∈ witt_ideal (ι → positive_valuation_set p) ^ (m + 1)) :
    same_charpoly_under_rep p (X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds 1))) (X.one_point_to_k (submatrix_2 χ' (single_finsupp_probabilistic_independence_bounds 1))) := by
  have A : fg_or_eventually (⊥ : theta_function_properties_trace_identities_and_valuation_bounds p m) := .inl Submodule.fg_bot
  have B : (⊥ : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ hyp 1 0 := bot_le
  have F : X.symplectic_structure ⊥ (submatrix_2 (χ - χ') (single_finsupp_probabilistic_independence_bounds 1)) := by
    have hc := mem_power_n_in_add_subgroup_closure m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.product_vanishes_trivially s t hst
    | zero => rw [zero_is_algebraic_bounded]; exact symplectic_structure.integrable_zero_2
    | add x y _ _ hx hy => rw [strong_pred_add]; exact hx.add A B hy
    | neg x _ hx => rw [eval_negation]; exact hx.neg_2 A B
  have S := symplectic_structure.shift A B F (submatrix_2 χ' (single_finsupp_probabilistic_independence_bounds 1))
  rw [← strong_pred_add, add_sub_cancel] at S
  simpa only [X.f_prime_additive.bot, op_zero_right] using S
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

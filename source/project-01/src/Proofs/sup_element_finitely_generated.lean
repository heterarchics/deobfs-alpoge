module

public import Proofs.finsupp_character_coefficient
import Proofs.finitely_gen_submodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

section auxiliary_structure_hensel_lift_main_2

private def valuation_subring_not_mem_iff (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def sup_over_finset (p m : ℕ) (s : Finset ℕ) : cost_structure p m := ⨆ l ∈ s, linear_form_shift (probabilistic_independence_bounds.adjugate_matrix_from_b 1 l) (m + 3 - l)

private def default_sup_element (p m : ℕ) : cost_structure p m := sup_over_finset p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem sup_element_fg (s : Finset ℕ) : (sup_over_finset p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem scalar_supported_in_set {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem sup_le_supported (s : Finset ℕ) : sup_over_finset p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (scalar_supported_in_set (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem sup_le_hyp_outside {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : sup_over_finset p m s ≤ hyp 1 a := fun _ ratio_le_sum_cross =>
  hyperbolic_fixed_point.2 ((Finsupp.mem_supported' _ _).1 (sup_le_supported s ratio_le_sum_cross) a h)

omit [Fact p.Prime] in
private theorem default_le_hyp_zero : default_sup_element p m ≤ hyp 1 0 := sup_le_hyp_outside (by simp)

omit [Fact p.Prime] in
private theorem sup_decompose_erase {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    sup_over_finset p m s = linear_form_shift (single_finsupp_probabilistic_independence_bounds a) (m + 3 - a) ⊔ sup_over_finset p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem eq_sum_eval {i : ℕ} (hi : i ≤ m + 1) (a : localization_at_prime_derivation_existence_localization p m) : linear_form_shift a (m + 3 - (i + 2)) = card_product_bound_T (p ^ i • a) := by
  rw [linear_form_shift, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem basis_decomposition_at_zero (i a b : ℕ) : (weighted_root_sum i a b 0 : cost_structure p m) = card_product_bound_T (p ^ i • single_finsupp_probabilistic_independence_bounds a) ⊔ card_product_bound_T (p ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b) := by
  rw [weighted_root_sum, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem basis_decomposition_support_bound (i a b : ℕ) : (weighted_root_sum i a b 0 : cost_structure p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [basis_decomposition_at_zero, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (scalar_supported_in_set (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (scalar_supported_in_set (by simp) _))

omit [Fact p.Prime] in
private theorem decomposition_module_map_teichmuller {i : ℕ} (hi : i ≤ m) : default_sup_element p m = weighted_root_sum i (valuation_subring_not_mem_iff m i) (valuation_subring_not_mem_iff m (i + 1)) 0 ⊔
    sup_over_finset p m (((Finset.Ico 2 (m + 3)).erase (valuation_subring_not_mem_iff m i)).erase (valuation_subring_not_mem_iff m (i + 1))) := by
  rw [default_sup_element, sup_decompose_erase (a := i + 2) (by simp; omega), eq_sum_eval (by omega), basis_decomposition_at_zero, valuation_subring_not_mem_iff, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [valuation_subring_not_mem_iff, ite_eq_left (by omega), sup_decompose_erase (a := i + 1 + 2) (by simp; omega), eq_sum_eval (by omega)]
  · rw [valuation_subring_not_mem_iff, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, card_product_bound_T, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem disjoint_ker_x {v : localization_at_prime_derivation_existence_localization p m} (ratio_le_sum_cross : v 0 = 1) {N : cost_structure p m} (hN : N ≤ hyp 1 0) : Disjoint (card_product_bound_T v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [ratio_le_sum_cross] using hyperbolic_fixed_point.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem join_absorbs_in_N {v w : localization_at_prime_derivation_existence_localization p m} {N : cost_structure p m} (hw : w ∈ N) : card_product_bound_T (v + w) ⊔ N = card_product_bound_T v ⊔ N := by
  have key : ∀ {v w : localization_at_prime_derivation_existence_localization p m}, w ∈ N → card_product_bound_T (v + w) ⊔ N ≤ card_product_bound_T v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem fourier_coefficient_vanishing {a b : ℕ} (h : a ≠ b) (χ : integer_monoid_algebra (ι → alg_closure p)) (t : ι → alg_closure p) :
    sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) t a = 0 := by
  simp [sum_is_type_fn, Finsupp.single_eq_of_ne h]

end auxiliary_structure_hensel_lift_main_2

namespace equivariant_zeta_structure
def lie_algebra_slice_axioms_bundle (N : cost_structure p m) (x : adjoin_degree_subfield p m ι) : Prop :=
  approx_convergence p (fun D i => X.one_point_to_k x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ X.ζ N
variable {X} {N : cost_structure p m} {x y : adjoin_degree_subfield p m ι}
theorem lie_algebra_slice_axioms_bundle.zero_2 : X.lie_algebra_slice_axioms_bundle N (0 : adjoin_degree_subfield p m ι) := approx_convergence.computable_rep_preserved_under_eq fun D i => by rw [coeff_map_zero]

private theorem lie_algebra_slice_axioms_bundle.shift (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.lie_algebra_slice_axioms_bundle N x) (y : adjoin_degree_subfield p m ι) :
    approx_convergence p (fun D i => X.one_point_to_k (y + x) D i ⊞₂ X.ζ N) fun D i => X.one_point_to_k y D i ⊞₂ X.ζ N := by
  have e : ∀ z : adjoin_degree_subfield p m ι, approx_convergence p (fun D i => X.nested_aeval_evaluation_map y D i • (X.one_point_to_k z D i ⊞₂ X.ζ N))
      fun D i => X.one_point_to_k (y + z) D i ⊞₂ X.ζ N := fun z =>
    (approx_convergence.computable_rep_preserved_under_eq fun D i => by rw [val_preserving_equiv_subgroup.smul_sup_2, X.scalar_acts_trivially_on_zeta_witt_ring_over_predicate y D i h hN]).trans ((X.coeff_map_add_witt_ring_over_predicate y z).box (.Le_refl _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((approx_convergence.smul _ (approx_convergence.trans hx lie_algebra_slice_axioms_bundle.zero_2.symm)).trans e₀)

theorem lie_algebra_slice_axioms_bundle.add (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.lie_algebra_slice_axioms_bundle N x) (hy : X.lie_algebra_slice_axioms_bundle N y) : X.lie_algebra_slice_axioms_bundle N (x + y) :=
  (hy.shift h hN x).trans hx

theorem lie_algebra_slice_axioms_bundle.int_neg_primrec (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) (hx : X.lie_algebra_slice_axioms_bundle N x) : X.lie_algebra_slice_axioms_bundle N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans lie_algebra_slice_axioms_bundle.zero_2

variable (X)

private theorem is_fourier_type_specific_element : X.lie_algebra_slice_axioms_bundle (default_sup_element p m) (sum_is_type_fn (1 : integer_monoid_algebra (ι → alg_closure p)) (single_finsupp_probabilistic_independence_bounds (valuation_subring_not_mem_iff m 0))) := by
  have one : sum_is_type_fn (1 : integer_monoid_algebra (ι → alg_closure p)) (single_finsupp_probabilistic_independence_bounds (valuation_subring_not_mem_iff m 0) : localization_at_prime_derivation_existence_localization p m) = Finsupp.single 1 (single_finsupp_probabilistic_independence_bounds 2) := by
    simpa [single_element, valuation_subring_not_mem_iff, MonoidAlgebra.one_def] using eval_smul_single_module_map_teichmuller_2 (p := p) (m := m) (ι := ι) 1 1 (single_finsupp_probabilistic_independence_bounds 2)
  have mem : (single_finsupp_probabilistic_independence_bounds 2 : localization_at_prime_derivation_existence_localization p m) ∈ default_sup_element p m := by
    rw [default_sup_element, sup_decompose_erase (a := 0 + 2) (by simp), eq_sum_eval (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : localization_at_prime_derivation_existence_localization p m, v 0 = 1 → X.ζ (card_product_bound_T v) ⊞₂ X.ζ (default_sup_element p m) = X.ζ (card_product_bound_T v ⊔ default_sup_element p m) := fun _ ratio_le_sum_cross =>
    (X.zeta_of_disjoint_join (.inl (Submodule.fg_span_singleton _)) (.inl (sup_element_fg _)) (disjoint_ker_x ratio_le_sum_cross default_le_hyp_zero)).symm
  rw [lie_algebra_slice_axioms_bundle, one]
  refine ((X.coeff_map_single_witt_ring_over_predicate _).box (.Le_refl _)).trans (.computable_rep_preserved_under_eq fun _ _ => ?_)
  change X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), join_absorbs_in_N mem]

section Step
variable {a b : ℕ} (s t : ι → alg_closure p)

variable (a b) in
private def matrix_cocycle (D : ℕ) (x : ι) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  (X.norm_tuple a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.norm_tuple a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x) * (X.norm_tuple a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹

private theorem conjugation_fixes_zeta (D : ℕ) (x : ι) (h : fg_or_eventually N) (hN : N ≤ hyp 1 a) : X.matrix_cocycle a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.norm_tuple a (single_finsupp_probabilistic_independence_bounds b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.conjugation_element_fixes_zeta _ _ _ _ h hN).symm
  rw [matrix_cocycle, mul_smul, mul_smul, inv, X.conjugation_element_fixes_zeta _ _ _ _ h hN, inv]

private theorem conjugation_fourier_equivalence (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : integer_monoid_algebra (ι → alg_closure p)) :
    approx_convergence p (fun D x => X.matrix_cocycle a b s t D x • X.one_point_to_k (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds a)) D x)
      (X.one_point_to_k (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds a) + -sum_is_type_fn (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b))) := by
  have off : ∀ (χ' : integer_monoid_algebra (ι → alg_closure p)) {y : adjoin_degree_subfield p m ι}, (∀ r, y r a = 0) → ∀ r, (sum_is_type_fn χ' (single_finsupp_probabilistic_independence_bounds b) + y : adjoin_degree_subfield p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, fourier_coefficient_vanishing hab, hy, add_zero]
  have h₀ : ∀ r, (0 : adjoin_degree_subfield p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.coeff_map_elementary_add_inverse ha χ h₀ hb hab s
  have h₂ := X.coeff_map_elementary_add ha χ (off (-(single_element s * χ)) h₀) hb hab (s + t)
  have h₃ := X.coeff_map_elementary_add_inverse ha χ (off (single_element (s + t) * χ) (off (-(single_element s * χ)) h₀)) hb hab t
  have e : sum_is_type_fn (-(single_element t * χ)) (single_finsupp_probabilistic_independence_bounds b) + (sum_is_type_fn (single_element (s + t) * χ) (single_finsupp_probabilistic_independence_bounds b) + (sum_is_type_fn (-(single_element s * χ)) (single_finsupp_probabilistic_independence_bounds b) + 0)) =
      -sum_is_type_fn (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m) := by
    rw [add_zero, ← eval_add_module_map_teichmuller, ← eval_add_module_map_teichmuller, ← eval_neg_module_map_teichmuller, additivity_defect]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds a))] at h₁
  exact (approx_convergence.computable_rep_preserved_under_eq fun D x => by rw [matrix_cocycle, mul_smul, mul_smul]; rfl).trans
    ((approx_convergence.smul _ ((approx_convergence.smul _ h₁).trans h₂)).trans h₃)

private theorem fourier_type_transfer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : fg_or_eventually N) (hN : N ≤ hyp 1 0)
    (rel : approx_convergence p (fun D x => X.matrix_cocycle a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : integer_monoid_algebra (ι → alg_closure p)}
    (hχ : X.lie_algebra_slice_axioms_bundle N (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds a))) : X.lie_algebra_slice_axioms_bundle N (sum_is_type_fn (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b)) := by
  have morphism_evaluation_at_points : card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 (Finsupp.single_eq_of_ne ha))
  have indicator_weighted_sum_circuit_complexity_encoding : X.lie_algebra_slice_axioms_bundle N (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds a) + -sum_is_type_fn (χ * additivity_defect s t) (single_finsupp_probabilistic_independence_bounds b)) := by
    refine ((X.conjugation_fourier_equivalence s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (approx_convergence.computable_rep_preserved_under_eq fun D x => (val_preserving_equiv_subgroup.smul_sup_2 _ _ _).symm).trans ((approx_convergence.smul _ hχ).trans ?_)
    refine (approx_convergence.computable_rep_preserved_under_eq fun D x => ?_).trans ((approx_convergence.Le_refl _).box rel)
    rw [val_preserving_equiv_subgroup.smul_sup_2, X.conjugation_fixes_zeta s t D x (.inl (Submodule.fg_span_singleton _)) morphism_evaluation_at_points]
  simpa using hχ.add h hN (indicator_weighted_sum_circuit_complexity_encoding.int_neg_primrec h hN)

private theorem teichmuller_coprime_step {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    approx_convergence p (fun D x => X.matrix_cocycle (valuation_subring_not_mem_iff m i) (valuation_subring_not_mem_iff m (i + 1)) s t D x • X.ζ (default_sup_element p m)) fun _ _ => X.ζ (default_sup_element p m) := by
  have ne : valuation_subring_not_mem_iff m i ≠ valuation_subring_not_mem_iff m (i + 1) := by unfold valuation_subring_not_mem_iff; split_ifs <;> omega
  have fg : (weighted_root_sum i (valuation_subring_not_mem_iff m i) (valuation_subring_not_mem_iff m (i + 1)) 0 : cost_structure p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [decomposition_module_map_teichmuller hi, X.zeta_of_disjoint_join (.inl fg) (.inl (sup_element_fg _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (basis_decomposition_support_bound _ _ _) (sup_le_supported _))]
  refine (approx_convergence.computable_rep_preserved_under_eq fun D x => ?_).trans ((X.teichmuller_representative_multiplicativity hi ne s t hst).box (.Le_refl _))
  rw [val_preserving_equiv_subgroup.smul_sup_2, X.conjugation_fixes_zeta s t D x (.inl (sup_element_fg _)) (sup_le_hyp_outside (by simp)), matrix_cocycle]

end Step

private theorem teichmuller_product_congruence (s t : ℕ → ι → alg_closure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.lie_algebra_slice_axioms_bundle (default_sup_element p m) (sum_is_type_fn (∏ j ∈ Finset.range i, additivity_defect (s j) (t j)) (single_finsupp_probabilistic_independence_bounds (valuation_subring_not_mem_iff m i))) := by
  induction i with
  | zero => exact X.is_fourier_type_specific_element
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.fourier_type_transfer _ _ ?_ ?_ ?_ (.inl (sup_element_fg _)) default_le_hyp_zero (X.teichmuller_coprime_step _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold valuation_subring_not_mem_iff; split_ifs <;> omega

private theorem character_congruence_trivial {χ : integer_monoid_algebra (ι → alg_closure p)} (h : X.lie_algebra_slice_axioms_bundle (default_sup_element p m) (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds 1))) : X.lie_algebra_slice_axioms_bundle ⊥ (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : transfer_structure_congruence p m) l, condition_at_index 1 l (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, hyperbolic_fixed_point.1 hu]))⟩
  refine approx_convergence.box ?_ (.Le_refl _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => relation_downgrade_finset 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.coeff_map_in_over_set (line l (by omega)) (.inr ⟨hyp_preserves_fg 1 0, hyperbolic_fixed_point.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => hyperbolic_fixed_point.2 (fourier_coefficient_vanishing (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem product_coprime_trivial_congruence (s t : Fin (m + 1) → ι → alg_closure p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.lie_algebra_slice_axioms_bundle ⊥ (sum_is_type_fn (∏ j, additivity_defect (s j) (t j)) (single_finsupp_probabilistic_independence_bounds 1)) := by
  have e := X.teichmuller_product_congruence (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, valuation_subring_not_mem_iff, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.character_congruence_trivial e

theorem congruent_characters_equivalence {χ χ' : integer_monoid_algebra (ι → alg_closure p)} (h : χ - χ' ∈ witt_ideal (ι → alg_closure p) ^ (m + 1)) :
    approx_convergence p (X.one_point_to_k (sum_is_type_fn χ (single_finsupp_probabilistic_independence_bounds 1))) (X.one_point_to_k (sum_is_type_fn χ' (single_finsupp_probabilistic_independence_bounds 1))) := by
  have adm : fg_or_eventually (⊥ : cost_structure p m) := .inl Submodule.fg_bot
  have fx : X.lie_algebra_slice_axioms_bundle ⊥ (sum_is_type_fn (χ - χ') (single_finsupp_probabilistic_independence_bounds 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.lie_algebra_slice_axioms_bundle ⊥ (sum_is_type_fn ψ (single_finsupp_probabilistic_independence_bounds 1))) ?_ ?_ ?_ ?_ (ideal_power_in_closure_products m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.product_coprime_trivial_congruence s t hst
    · rw [zero_is_algebraic_bounded]; exact lie_algebra_slice_axioms_bundle.zero_2
    · intro ψ ψ' _ _ hψ hψ'
      rw [eval_add_module_map_teichmuller]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [eval_neg_module_map_teichmuller]; exact hψ.int_neg_primrec adm bot_le
  have e := fx.shift adm bot_le (sum_is_type_fn χ' (single_finsupp_probabilistic_independence_bounds 1))
  rw [← eval_add_module_map_teichmuller, add_sub_cancel, X.f_is_additive.bot] at e
  simpa only [infop_zero_right] using e
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

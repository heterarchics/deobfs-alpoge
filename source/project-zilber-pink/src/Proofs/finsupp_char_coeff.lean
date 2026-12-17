module

public import Proofs.telescoped_product_tor_units
public import Proofs.witt_teichmuller_lift
import Proofs.integral_tor_communication
import Proofs.teichmuller_projection_ker

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

abbrev modular_form_submodule (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → positive_valuation_set p) →₀ localization_at_prime_derivation_existence_localization p m
def F_S_inverse (𝔴 : indexed_list_type p m ι) : modular_form_submodule p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def log_ratio_expr (x : modular_form_submodule p m ι) : indexed_list_type p m ι := x.support.toList.map fun t => (x t, t)
def submatrix_2 (χ : integer_monoid_algebra (ι → positive_valuation_set p)) (w : localization_at_prime_derivation_existence_localization p m) : modular_form_submodule p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem inverse_of_embedding_module_map_teichmuller (x : modular_form_submodule p m ι) : F_S_inverse (log_ratio_expr x) = x := by
  simp only [F_S_inverse, log_ratio_expr, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem to_finsupp_add (𝔴 w_perm : indexed_list_type p m ι) : F_S_inverse (𝔴 ++ w_perm) = F_S_inverse 𝔴 + F_S_inverse w_perm := by simp [F_S_inverse]
theorem strong_pred_add (χ χ' : integer_monoid_algebra (ι → positive_valuation_set p)) (w : localization_at_prime_derivation_existence_localization p m) : submatrix_2 (χ + χ') w = submatrix_2 χ w + submatrix_2 χ' w := by
  ext; simp [submatrix_2, add_smul]
theorem eval_negation (χ : integer_monoid_algebra (ι → positive_valuation_set p)) (w : localization_at_prime_derivation_existence_localization p m) : submatrix_2 (-χ) w = -submatrix_2 χ w := by
  ext; simp [submatrix_2, neg_smul]
theorem zero_is_algebraic_bounded (w : localization_at_prime_derivation_existence_localization p m) : submatrix_2 (0 : integer_monoid_algebra (ι → positive_valuation_set p)) w = 0 := by simp [submatrix_2]
theorem eval_smul_single_module_map_teichmuller_3 (z : ℤ) (t : ι → positive_valuation_set p) (w : localization_at_prime_derivation_existence_localization p m) :
    submatrix_2 (z • commutator_x t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [submatrix_2, commutator_x, Finsupp.single_apply, h]
theorem eval_cons_decomposition_module_map_teichmuller (l : localization_at_prime_derivation_existence_localization p m × (ι → positive_valuation_set p)) (𝔴 : indexed_list_type p m ι) :
    F_S_inverse (l :: 𝔴) = Finsupp.single l.2 l.1 + F_S_inverse 𝔴 := by simp [F_S_inverse]
theorem eval_coeff_smul (χ : integer_monoid_algebra (ι → positive_valuation_set p)) (w : localization_at_prime_derivation_existence_localization p m) (t : ι → positive_valuation_set p) :
    submatrix_2 χ w t = χ.coeff t • w := rfl
theorem eval_mul_map_domain_module_map_teichmuller_3 (s : ι → positive_valuation_set p) (χ : integer_monoid_algebra (ι → positive_valuation_set p)) (w : localization_at_prime_derivation_existence_localization p m) :
    submatrix_2 (commutator_x s * χ) w = (submatrix_2 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [submatrix_2]
  | add f g hf hg => rw [mul_add, strong_pred_add, strong_pred_add, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [submatrix_2, commutator_x, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem mem_embedding_coeff_eq {x : modular_form_submodule p m ι} {l : localization_at_prime_derivation_existence_localization p m × (ι → positive_valuation_set p)} (h : l ∈ log_ratio_expr x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem eval_vanishes_at_distinct_index {a b : ℕ} (hab : a ≠ b) (χ : integer_monoid_algebra (ι → positive_valuation_set p)) {y : modular_form_submodule p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → positive_valuation_set p) : (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds b) + y : modular_form_submodule p m ι) t a = 0 := by
  simp [eval_coeff_smul, hy, Finsupp.single_eq_of_ne hab]
private theorem map_commutes_with_eval_module_map_teichmuller (s : ι → positive_valuation_set p) (𝔴 : indexed_list_type p m ι) :
    F_S_inverse (𝔴.map fun l => (l.1, s * l.2)) = (F_S_inverse 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [F_S_inverse]
  | cons l 𝔴 ih =>
    rw [List.map_cons, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def eval_shift_hom (a b : ℕ) : modular_form_submodule p m ι →+ modular_form_submodule p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (single_finsupp_probabilistic_independence_bounds b : localization_at_prime_derivation_existence_localization p m)).toAddMonoidHom
private theorem eq_smul_single (a b : ℕ) (x : modular_form_submodule p m ι) (t : ι → positive_valuation_set p) :
    eval_shift_hom a b x t = x t a • single_finsupp_probabilistic_independence_bounds b := rfl
private theorem flatMap_decomposition (a b : ℕ) (s : ι → positive_valuation_set p) (𝔴 : indexed_list_type p m ι) :
    F_S_inverse (𝔴.flatMap fun l => [l, (l.1 a • single_finsupp_probabilistic_independence_bounds b, s * l.2)]) =
      F_S_inverse 𝔴 + (eval_shift_hom a b (F_S_inverse 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [F_S_inverse]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, to_finsupp_add, ih, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, map_add, Finsupp.mapDomain_add]
    simp [F_S_inverse, eval_shift_hom, Finsupp.mapDomain_single]
    abel

namespace equivariant_zeta_structure
private theorem erase_cons_x (x : modular_form_submodule p m ι) (t : ι → positive_valuation_set p) :
    same_charpoly_under_rep p (X.lie_ideal_is_full (log_ratio_expr x)) (X.lie_ideal_is_full ((x t, t) :: log_ratio_expr (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact same_charpoly_under_rep.of_equality fun D i => by
      rw [cons_decomposition_witt_ring_over_predicate, ht, zero_element_witt_ring_over_predicate, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : log_ratio_expr (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [log_ratio_expr, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.perm_implies ?_
  rw [e, log_ratio_expr]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def H_satisfies_conditions (x : modular_form_submodule p m ι) : ℕ → ι → val_preserving_equiv_subgroup (Ω.Sub Unit) := X.product_at_index_definition (log_ratio_expr x)
def one_point_to_k (x : modular_form_submodule p m ι) : ℕ → ι → Ω.F := X.lie_ideal_is_full (log_ratio_expr x)
theorem to_witt_ring_over_predicate (𝔴 : indexed_list_type p m ι) : same_charpoly_under_rep p (X.lie_ideal_is_full 𝔴) (X.one_point_to_k (F_S_inverse 𝔴)) := by
  induction 𝔴 with
  | nil => exact same_charpoly_under_rep.of_equality fun D i => by simp [one_point_to_k, F_S_inverse, log_ratio_expr]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [eval_cons_decomposition_module_map_teichmuller]
    refine (same_charpoly_under_rep.of_equality fun D i => X.cons_decomposition_witt_ring_over_predicate _ _ D i).trans <|
      (ih.smul fun D i => X.indicator_nnreal_module_map_teichmuller 0 w D (t i)).trans <|
      ((X.erase_cons_x _ t).smul fun D i => X.indicator_nnreal_module_map_teichmuller 0 w D (t i)).trans <|
      (same_charpoly_under_rep.of_equality fun D i => ?_).trans (X.erase_cons_x _ t).symm
    simp [cons_decomposition_witt_ring_over_predicate, ← mul_smul, ← additive_exponent, Finsupp.erase_add]
theorem coeff_map_zero (D : ℕ) (i : ι) : X.one_point_to_k (0 : modular_form_submodule p m ι) D i = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) := by
  simp [one_point_to_k, log_ratio_expr, additive_char_empty_list_eval]
theorem sum_coefficient_product (𝔴 : indexed_list_type p m ι) (x : modular_form_submodule p m ι) :
    same_charpoly_under_rep p (fun D i => X.product_at_index_definition 𝔴 D i • X.one_point_to_k x D i) (X.one_point_to_k (F_S_inverse 𝔴 + x)) := by
  have h := X.to_witt_ring_over_predicate (𝔴 ++ log_ratio_expr x)
  rw [to_finsupp_add, inverse_of_embedding_module_map_teichmuller] at h
  exact (same_charpoly_under_rep.of_equality fun D i => (X.smul_concat 𝔴 (log_ratio_expr x) D i).symm).trans h
theorem add_coefficient_product (x y : modular_form_submodule p m ι) : same_charpoly_under_rep p (fun D i => X.H_satisfies_conditions x D i • X.one_point_to_k y D i) (X.one_point_to_k (x + y)) := by
  have h := X.sum_coefficient_product (log_ratio_expr x) y
  rw [inverse_of_embedding_module_map_teichmuller] at h
  exact h
theorem smul_zeta_identity (x : modular_form_submodule p m ι) (D : ℕ) (i : ι) {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) :
    X.H_satisfies_conditions x D i • X.ζ N = X.ζ N := by
  simp only [H_satisfies_conditions, product_at_index_definition, eqv_scaling]
  generalize (log_ratio_expr x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.wedge_smul_zeta_fix 0 _ D _ h hN]
theorem finsupp_single_x (w : localization_at_prime_derivation_existence_localization p m) :
    same_charpoly_under_rep p (X.one_point_to_k (Finsupp.single (1 : ι → positive_valuation_set p) w)) fun _ _ => (X.tower_10_pow_100 w).up := by
  have h := (X.to_witt_ring_over_predicate [(w, (1 : ι → positive_valuation_set p))]).symm
  rw [show F_S_inverse [(w, (1 : ι → positive_valuation_set p))] = Finsupp.single 1 w by simp [F_S_inverse]] at h
  refine h.trans (same_charpoly_under_rep.of_equality fun D i => ?_)
  simp [cons_decomposition_witt_ring_over_predicate, additive_char_empty_list_eval, indicator_nnreal_module_map_teichmuller, scalar_mul_zeta_eq_up]
theorem X_Over_membership {𝒩 : Set (theta_function_properties_trace_identities_and_valuation_bounds p m)} {W : theta_function_properties_trace_identities_and_valuation_bounds p m} (hW : ∀ u ∈ W, closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : modular_form_submodule p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.one_point_to_k x D i) := by
  show X.Over 𝒩 (X.nat_poly_bound_growth_bound_predicates D ((log_ratio_expr x).at i))
  refine X.over_of hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [mem_embedding_coeff_eq hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : integer_monoid_algebra (ι → positive_valuation_set p)) {y : modular_form_submodule p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem unit_scaling_sum (r : ι → (positive_valuation_set p)ˣ) :
    same_charpoly_under_rep p (fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i)) • X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
    (X.one_point_to_k (submatrix_2 (commutator_x (fun i => (r i : positive_valuation_set p)) * χ) (single_finsupp_probabilistic_independence_bounds a) + y)) := by
  have c₁ : ∀ D i, commutation_integrality_torus (X.linear_map_from_multiset (Finsupp.single 0 1 + Finsupp.single a 1)) (X.H_satisfies_conditions (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a)) D i) :=
    X.is_integral_witt_ring_over_predicate_3 fun z hz l hl h => by
      rw [mem_embedding_coeff_eq hz, eval_coeff_smul] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, commutation_integrality_torus (X.linear_map_from_multiset (Finsupp.single a 1)) (X.H_satisfies_conditions y D i) :=
    X.is_integral_witt_ring_over_predicate_3 fun z hz l hl h => by
      rw [mem_embedding_coeff_eq hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have pderiv_ne_zero : eventually_bounded_family (X.coordinate_cell 0) p (X.one_point_to_k y) := X.of_witt_ring_over_predicate _
  have hay : eventually_bounded_family (X.linear_map_from_multiset (Finsupp.single a 1)) p (X.one_point_to_k y) :=
    (eventually_bounded_family.zero_base_norm_bound_properties (y := fun _ _ => X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) fun _ _ =>
      X.unnamed_witt_ring_over_predicate (satisfies_torus_zeta_congruence _) (has_property_module_map_teichmuller_3 _ 0)).integral_smul_preserves c₂
  have h0q : eventually_bounded_family (X.coordinate_cell 0) p fun D i => X.H_satisfies_conditions (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a)) D i • X.one_point_to_k y D i :=
    funext₂ (X.smul_concat (log_ratio_expr (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a))) (log_ratio_expr y)) ▸ X.of_witt_ring_over_predicate _
  have haq : eventually_bounded_family (X.linear_map_from_multiset (Finsupp.single a 1)) p fun D i => X.H_satisfies_conditions (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a)) D i • X.one_point_to_k y D i := by
    have := X.additive_closure ((X.additive_closure pderiv_ne_zero hay).integral_smul_preserves c₁) (X.neg_index_preserves_relation h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, units_to_order_iso_sub ((X.linear_map_from_multiset (Finsupp.single a 1)).tor p D (r i)) • X.one_point_to_k y D i = X.one_point_to_k y D i :=
    fun D i => by
      show _ • (X.H_satisfies_conditions y D i • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) = X.H_satisfies_conditions y D i • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))
      rw [← mul_smul, ← (c₂ D i).integral_commutes_with_tor, mul_smul]
      exact congrArg (X.H_satisfies_conditions y D i • ·) (X.torus_action_fixes_zeta_generator _ 0 D _)
  refine ((X.add_coefficient_product _ y).symm.smul fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i))).trans ?_
  refine (same_charpoly_under_rep.of_equality fun D i => ?_).trans
    (((X.tor_multiplicative_bound h0q haq r).smul fun D i =>
      (units_to_order_iso_sub ((X.linear_map_from_multiset (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, coordinate_cell]
  refine (same_charpoly_under_rep.of_equality fun D i => ?_).trans
    (((X.tor_multiplicative_bound pderiv_ne_zero hay r).smul fun D i =>
      (units_to_order_iso_sub ((X.linear_map_from_multiset (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.H_satisfies_conditions (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a)) D i).trans ?_)
  · rw [← mul_smul (units_to_order_iso_sub _) (X.H_satisfies_conditions _ D i), ← (c₁ D i).integral_commutes_with_tor]
    simp only [mul_smul]
  refine (same_charpoly_under_rep.of_equality fun D i => ?_).trans ((X.sum_coefficient_product ((log_ratio_expr (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a))).map fun l =>
    (l.1, (fun i => (r i : positive_valuation_set p)) * l.2)) y).trans (same_charpoly_under_rep.of_equality fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.conjugation_identity_witt_ring_over_predicate, map_inv, mul_smul, mul_smul]
    rfl
  · rw [map_commutes_with_eval_module_map_teichmuller, inverse_of_embedding_module_map_teichmuller, eval_mul_map_domain_module_map_teichmuller_3]
theorem scaling_witt_ring_over_predicate (hb : b ≠ 0) (hab : a ≠ b) (s : ι → positive_valuation_set p) :
    same_charpoly_under_rep p (fun D i => X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s i) • X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + (submatrix_2 (commutator_x s * χ) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (positive_valuation_set p)ˣ, ∀ i, s i ≠ 0 → (r i : positive_valuation_set p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : positive_valuation_set p) else 1) * (fun i => (r i : positive_valuation_set p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have h_apply : eval_shift_hom a b (submatrix_2 (commutator_x (fun i => (r i : positive_valuation_set p)) * χ) (single_finsupp_probabilistic_independence_bounds a) + y) =
      submatrix_2 (commutator_x (fun i => (r i : positive_valuation_set p)) * χ) (single_finsupp_probabilistic_independence_bounds b) := by
    ext t : 1
    simp [eq_smul_single, eval_coeff_smul, hy]
  let S := fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i))
  refine (same_charpoly_under_rep.of_equality fun D i => ?_).trans <|
    ((X.unit_scaling_sum ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b))).trans <|
    (same_charpoly_under_rep.of_equality fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.flatMap_expansion_of_X ha hb hab s _ D i))).trans <|
    ((X.to_witt_ring_over_predicate _).smul fun D i => (S D i)⁻¹).trans <|
    (same_charpoly_under_rep.of_equality fun D i => ?_).trans <|
    ((X.unit_scaling_sum ha χ (eval_vanishes_at_distinct_index hab (commutator_x s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    same_charpoly_under_rep.of_equality fun D i => inv_smul_smul _ _
  · unfold indicator_nnreal_module_map_teichmuller
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [flatMap_decomposition, inverse_of_embedding_module_map_teichmuller, h_apply, ← eval_mul_map_domain_module_map_teichmuller_3, ← mul_assoc, ← teichmuller_map_mul, hs, add_comm (submatrix_2 _ (single_finsupp_probabilistic_independence_bounds b)),
      add_assoc]
theorem inverse_scaling_witt_ring_over_predicate (hb : b ≠ 0) (hab : a ≠ b) (s : ι → positive_valuation_set p) :
    same_charpoly_under_rep p (fun D i => (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹ • X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds a) + (submatrix_2 (-(commutator_x s * χ)) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  have h := X.scaling_witt_ring_over_predicate ha χ (eval_vanishes_at_distinct_index hab (-(commutator_x s * χ)) hy) hb hab s
  refine ((h.trans (same_charpoly_under_rep.of_equality fun D i => by rw [eval_negation, add_neg_cancel_left])).smul fun D i =>
    (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹).symm.trans (same_charpoly_under_rep.of_equality fun D i => inv_smul_smul _ _)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

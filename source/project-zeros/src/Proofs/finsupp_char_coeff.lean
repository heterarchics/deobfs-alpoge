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
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

abbrev adjoin_degree_subfield (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →₀ finsupp_zmod_p_pow p m
def finsupp_char_to_coeff (𝔴 : indexed_list_type p m ι) : adjoin_degree_subfield p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def log_ratio_expr (x : adjoin_degree_subfield p m ι) : indexed_list_type p m ι := x.support.toList.map fun t => (x t, t)
def char_coeff_map_range (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : finsupp_zmod_p_pow p m) : adjoin_degree_subfield p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem inverse_of_embedding_module_map_teichmuller (x : adjoin_degree_subfield p m ι) : finsupp_char_to_coeff (log_ratio_expr x) = x := by
  simp only [finsupp_char_to_coeff, log_ratio_expr, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem to_finsupp_add (𝔴 w_perm : indexed_list_type p m ι) : finsupp_char_to_coeff (𝔴 ++ w_perm) = finsupp_char_to_coeff 𝔴 + finsupp_char_to_coeff w_perm := by simp [finsupp_char_to_coeff]
theorem eval_additive_module_map_teichmuller (χ χ' : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (χ + χ') w = char_coeff_map_range χ w + char_coeff_map_range χ' w := by
  ext; simp [char_coeff_map_range, add_smul]
theorem eval_negation (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (-χ) w = -char_coeff_map_range χ w := by
  ext; simp [char_coeff_map_range, neg_smul]
theorem eval_zero_module_map_teichmuller (w : finsupp_zmod_p_pow p m) : char_coeff_map_range (0 : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) w = 0 := by simp [char_coeff_map_range]
theorem eval_smul_single_module_map_teichmuller_3 (z : ℤ) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (w : finsupp_zmod_p_pow p m) :
    char_coeff_map_range (z • single_element t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [char_coeff_map_range, single_element, Finsupp.single_apply, h]
theorem eval_cons_decomposition_module_map_teichmuller (l : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (𝔴 : indexed_list_type p m ι) :
    finsupp_char_to_coeff (l :: 𝔴) = Finsupp.single l.2 l.1 + finsupp_char_to_coeff 𝔴 := by simp [finsupp_char_to_coeff]
theorem eval_coeff_smul (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : finsupp_zmod_p_pow p m) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    char_coeff_map_range χ w t = χ.coeff t • w := rfl
theorem eval_mul_map_domain_module_map_teichmuller_3 (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : finsupp_zmod_p_pow p m) :
    char_coeff_map_range (single_element s * χ) w = (char_coeff_map_range χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [char_coeff_map_range]
  | add f g hf hg => rw [mul_add, eval_additive_module_map_teichmuller, eval_additive_module_map_teichmuller, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [char_coeff_map_range, single_element, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem mem_embedding_coeff_eq {x : adjoin_degree_subfield p m ι} {l : finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : l ∈ log_ratio_expr x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem eval_vanishes_at_distinct_index {a b : ℕ} (hab : a ≠ b) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) {y : adjoin_degree_subfield p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds b) + y : adjoin_degree_subfield p m ι) t a = 0 := by
  simp [eval_coeff_smul, hy, Finsupp.single_eq_of_ne hab]
private theorem map_commutes_with_eval_module_map_teichmuller (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (𝔴 : indexed_list_type p m ι) :
    finsupp_char_to_coeff (𝔴.map fun l => (l.1, s * l.2)) = (finsupp_char_to_coeff 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finsupp_char_to_coeff]
  | cons l 𝔴 ih =>
    rw [List.map_cons, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def eval_shift_hom (a b : ℕ) : adjoin_degree_subfield p m ι →+ adjoin_degree_subfield p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (single_finsupp_probabilistic_independence_bounds b : finsupp_zmod_p_pow p m)).toAddMonoidHom
private theorem eq_smul_single (a b : ℕ) (x : adjoin_degree_subfield p m ι) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    eval_shift_hom a b x t = x t a • single_finsupp_probabilistic_independence_bounds b := rfl
private theorem flatMap_decomposition (a b : ℕ) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (𝔴 : indexed_list_type p m ι) :
    finsupp_char_to_coeff (𝔴.flatMap fun l => [l, (l.1 a • single_finsupp_probabilistic_independence_bounds b, s * l.2)]) =
      finsupp_char_to_coeff 𝔴 + (eval_shift_hom a b (finsupp_char_to_coeff 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finsupp_char_to_coeff]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, to_finsupp_add, ih, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, eval_cons_decomposition_module_map_teichmuller, map_add, Finsupp.mapDomain_add]
    simp [finsupp_char_to_coeff, eval_shift_hom, Finsupp.mapDomain_single]
    abel

namespace equivariant_zeta_structure
private theorem erase_cons_x (x : adjoin_degree_subfield p m ι) (t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    approx_convergence p (X.field_element_at_index_definition (log_ratio_expr x)) (X.field_element_at_index_definition ((x t, t) :: log_ratio_expr (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact approx_convergence.of_equality fun D i => by
      rw [cons_decomposition_witt_ring_over_predicate, ht, zero_element_witt_ring_over_predicate, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : log_ratio_expr (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [log_ratio_expr, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.perm_implies ?_
  rw [e, log_ratio_expr]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def nested_aeval_evaluation_map (x : adjoin_degree_subfield p m ι) : ℕ → ι → val_preserving_equiv_subgroup (Ω.Sub Unit) := X.product_at_index_definition (log_ratio_expr x)
def one_point_to_k (x : adjoin_degree_subfield p m ι) : ℕ → ι → Ω.F := X.field_element_at_index_definition (log_ratio_expr x)
theorem to_witt_ring_over_predicate (𝔴 : indexed_list_type p m ι) : approx_convergence p (X.field_element_at_index_definition 𝔴) (X.one_point_to_k (finsupp_char_to_coeff 𝔴)) := by
  induction 𝔴 with
  | nil => exact approx_convergence.of_equality fun D i => by simp [one_point_to_k, finsupp_char_to_coeff, log_ratio_expr]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [eval_cons_decomposition_module_map_teichmuller]
    refine (approx_convergence.of_equality fun D i => X.cons_decomposition_witt_ring_over_predicate _ _ D i).trans <|
      (ih.smul fun D i => X.combined_subspace 0 w D (t i)).trans <|
      ((X.erase_cons_x _ t).smul fun D i => X.combined_subspace 0 w D (t i)).trans <|
      (approx_convergence.of_equality fun D i => ?_).trans (X.erase_cons_x _ t).symm
    simp [cons_decomposition_witt_ring_over_predicate, ← mul_smul, ← additive_exponent, Finsupp.erase_add]
theorem coeff_map_zero (D : ℕ) (i : ι) : X.one_point_to_k (0 : adjoin_degree_subfield p m ι) D i = X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) := by
  simp [one_point_to_k, log_ratio_expr, additive_char_empty_list_eval]
theorem sum_coefficient_product (𝔴 : indexed_list_type p m ι) (x : adjoin_degree_subfield p m ι) :
    approx_convergence p (fun D i => X.product_at_index_definition 𝔴 D i • X.one_point_to_k x D i) (X.one_point_to_k (finsupp_char_to_coeff 𝔴 + x)) := by
  have h := X.to_witt_ring_over_predicate (𝔴 ++ log_ratio_expr x)
  rw [to_finsupp_add, inverse_of_embedding_module_map_teichmuller] at h
  exact (approx_convergence.of_equality fun D i => (X.smul_concat 𝔴 (log_ratio_expr x) D i).symm).trans h
theorem add_coefficient_product (x y : adjoin_degree_subfield p m ι) : approx_convergence p (fun D i => X.nested_aeval_evaluation_map x D i • X.one_point_to_k y D i) (X.one_point_to_k (x + y)) := by
  have h := X.sum_coefficient_product (log_ratio_expr x) y
  rw [inverse_of_embedding_module_map_teichmuller] at h
  exact h
theorem smul_zeta_identity (x : adjoin_degree_subfield p m ι) (D : ℕ) (i : ι) {N : cost_structure p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) :
    X.nested_aeval_evaluation_map x D i • X.ζ N = X.ζ N := by
  simp only [nested_aeval_evaluation_map, product_at_index_definition, gaussian_weight]
  generalize (log_ratio_expr x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.wedge_smul_zeta_fix 0 _ D _ h hN]
theorem finsupp_single_x (w : finsupp_zmod_p_pow p m) :
    approx_convergence p (X.one_point_to_k (Finsupp.single (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) w)) fun _ _ => (X.step_function_neg_half w).up := by
  have h := (X.to_witt_ring_over_predicate [(w, (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))]).symm
  rw [show finsupp_char_to_coeff [(w, (1 : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))] = Finsupp.single 1 w by simp [finsupp_char_to_coeff]] at h
  refine h.trans (approx_convergence.of_equality fun D i => ?_)
  simp [cons_decomposition_witt_ring_over_predicate, additive_char_empty_list_eval, combined_subspace, scalar_mul_zeta_eq_up]
theorem X_Over_membership {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : adjoin_degree_subfield p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.one_point_to_k x D i) := by
  show X.Over 𝒩 (X.power_2 D ((log_ratio_expr x).at i))
  refine X.over_of hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [mem_embedding_coeff_eq hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) {y : adjoin_degree_subfield p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem unit_scaling_sum (r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i)) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
    (X.one_point_to_k (char_coeff_map_range (single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * χ) (single_finsupp_probabilistic_independence_bounds a) + y)) := by
  have c₁ : ∀ D i, commutation_integrality_torus (X.sum_inr_zero_extension (Finsupp.single 0 1 + Finsupp.single a 1)) (X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i) :=
    X.is_integral_witt_ring_over_predicate_3 fun z hz l hl h => by
      rw [mem_embedding_coeff_eq hz, eval_coeff_smul] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, commutation_integrality_torus (X.sum_inr_zero_extension (Finsupp.single a 1)) (X.nested_aeval_evaluation_map y D i) :=
    X.is_integral_witt_ring_over_predicate_3 fun z hz l hl h => by
      rw [mem_embedding_coeff_eq hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have pderiv_ne_zero : eventually_bounded_family (X.coordinate_cell 0) p (X.one_point_to_k y) := X.of_witt_ring_over_predicate _
  have hay : eventually_bounded_family (X.sum_inr_zero_extension (Finsupp.single a 1)) p (X.one_point_to_k y) :=
    (eventually_bounded_family.zero_base_norm_bound_properties (y := fun _ _ => X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))) fun _ _ =>
      X.unnamed_witt_ring_over_predicate (satisfies_torus_zeta_congruence _) (has_property_module_map_teichmuller_3 _ 0)).integral_smul_preserves c₂
  have h0q : eventually_bounded_family (X.coordinate_cell 0) p fun D i => X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i • X.one_point_to_k y D i :=
    funext₂ (X.smul_concat (log_ratio_expr (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a))) (log_ratio_expr y)) ▸ X.of_witt_ring_over_predicate _
  have haq : eventually_bounded_family (X.sum_inr_zero_extension (Finsupp.single a 1)) p fun D i => X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i • X.one_point_to_k y D i := by
    have := X.additive_closure ((X.additive_closure pderiv_ne_zero hay).integral_smul_preserves c₁) (X.neg_index_preserves_relation h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single a 1)).tor p D (r i)) • X.one_point_to_k y D i = X.one_point_to_k y D i :=
    fun D i => by
      show _ • (X.nested_aeval_evaluation_map y D i • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))) = X.nested_aeval_evaluation_map y D i • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))
      rw [← mul_smul, ← (c₂ D i).integral_commutes_with_tor, mul_smul]
      exact congrArg (X.nested_aeval_evaluation_map y D i • ·) (X.torus_action_fixes_zeta_generator _ 0 D _)
  refine ((X.add_coefficient_product _ y).symm.smul fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i))).trans ?_
  refine (approx_convergence.of_equality fun D i => ?_).trans
    (((X.tor_multiplicative_bound h0q haq r).smul fun D i =>
      (units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, coordinate_cell]
  refine (approx_convergence.of_equality fun D i => ?_).trans
    (((X.tor_multiplicative_bound pderiv_ne_zero hay r).smul fun D i =>
      (units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.nested_aeval_evaluation_map (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a)) D i).trans ?_)
  · rw [← mul_smul (units_to_order_iso_sub _) (X.nested_aeval_evaluation_map _ D i), ← (c₁ D i).integral_commutes_with_tor]
    simp only [mul_smul]
  refine (approx_convergence.of_equality fun D i => ?_).trans ((X.sum_coefficient_product ((log_ratio_expr (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a))).map fun l =>
    (l.1, (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * l.2)) y).trans (approx_convergence.of_equality fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.conjugation_identity_witt_ring_over_predicate, map_inv, mul_smul, mul_smul]
    rfl
  · rw [map_commutes_with_eval_module_map_teichmuller, inverse_of_embedding_module_map_teichmuller, eval_mul_map_domain_module_map_teichmuller_3]
theorem scaling_witt_ring_over_predicate (hb : b ≠ 0) (hab : a ≠ b) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    approx_convergence p (fun D i => X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s i) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + (char_coeff_map_range (single_element s * χ) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, ∀ i, s i ≠ 0 → (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) else 1) * (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have h_apply : eval_shift_hom a b (char_coeff_map_range (single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * χ) (single_finsupp_probabilistic_independence_bounds a) + y) =
      char_coeff_map_range (single_element (fun i => (r i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * χ) (single_finsupp_probabilistic_independence_bounds b) := by
    ext t : 1
    simp [eq_smul_single, eval_coeff_smul, hy]
  let S := fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r i))
  refine (approx_convergence.of_equality fun D i => ?_).trans <|
    ((X.unit_scaling_sum ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b))).trans <|
    (approx_convergence.of_equality fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.flatMap_expansion_of_X ha hb hab s _ D i))).trans <|
    ((X.to_witt_ring_over_predicate _).smul fun D i => (S D i)⁻¹).trans <|
    (approx_convergence.of_equality fun D i => ?_).trans <|
    ((X.unit_scaling_sum ha χ (eval_vanishes_at_distinct_index hab (single_element s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    approx_convergence.of_equality fun D i => inv_smul_smul _ _
  · unfold combined_subspace
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [flatMap_decomposition, inverse_of_embedding_module_map_teichmuller, h_apply, ← eval_mul_map_domain_module_map_teichmuller_3, ← mul_assoc, ← teichmuller_map_mul, hs, add_comm (char_coeff_map_range _ (single_finsupp_probabilistic_independence_bounds b)),
      add_assoc]
theorem inverse_scaling_witt_ring_over_predicate (hb : b ≠ 0) (hab : a ≠ b) (s : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    approx_convergence p (fun D i => (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹ • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + y) D i)
      (X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds a) + (char_coeff_map_range (-(single_element s * χ)) (single_finsupp_probabilistic_independence_bounds b) + y))) := by
  have h := X.scaling_witt_ring_over_predicate ha χ (eval_vanishes_at_distinct_index hab (-(single_element s * χ)) hy) hb hab s
  refine ((h.trans (approx_convergence.of_equality fun D i => by rw [eval_negation, add_neg_cancel_left])).smul fun D i =>
    (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s i))⁻¹).symm.trans (approx_convergence.of_equality fun D i => inv_smul_smul _ _)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

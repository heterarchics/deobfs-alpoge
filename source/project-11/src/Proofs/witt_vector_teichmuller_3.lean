module

public import Proofs.sup_element_finitely_generated
public import Proofs.witt_vector_toral_units

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

private theorem exists_modular_inverse_of_two (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem modular_inverse_representation {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfect_ring_for_function_type (ι : Type) : PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (p := p)).comp_left⟩

private theorem zmod_eq_implies_witt_coeff_eq {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff j = (r : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) - r = (k : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (p : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem fixes_hyp (a : ℕ) (u : finsupp_zmod_p_pow p m) : map_scalar_mult (elementary_row_equiv a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : transfer_structure_congruence p m) a, (elementary_row_equiv a u).1 v = v := fun v boolean_component_weight => by
    rw [elementary_row_equiv_apply, hyperbolic_fixed_point.1 boolean_component_weight, zero_smul, add_zero]
  refine le_antisymm ?_ fun v boolean_component_weight => ⟨v, boolean_component_weight, fix v boolean_component_weight⟩
  rintro _ ⟨v, boolean_component_weight, rfl⟩
  exact (fix v boolean_component_weight).symm ▸ boolean_component_weight

private abbrev eval_witt_vector_module_map_teichmuller (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (i : ι) : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i) ξ

private def pair_from_scalar (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : indexed_weighted_list_type p m ι := [(c • single_finsupp_probabilistic_independence_bounds 1, τ), (-(c • single_finsupp_probabilistic_independence_bounds 1), -τ)]

private def flatten_witt_list (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : indexed_weighted_list_type p m ι :=
  (List.ofFn fun j : Fin (m + 1) => pair_from_scalar p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem sum_of_pair_eq_difference (c : ℤ) (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : state_predicate (pair_from_scalar p m c τ) = char_coeff_map_range (c • (single_element τ - single_element (-τ))) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, eval_add_module_map_teichmuller, eval_smul_single_module_map_teichmuller_2, eval_smul_single_module_map_teichmuller_2, neg_smul]
  simp [state_predicate, pair_from_scalar]

private theorem flatten_sum_additivity (l : List (indexed_weighted_list_type p m ι)) : state_predicate l.flatten = (l.map state_predicate).sum := by
  induction l with
  | nil => simp [state_predicate]
  | cons 𝔴 l ih => rw [List.flatten_cons, to_finsupp_add, ih, List.map_cons, List.sum_cons]

private theorem teichmuller_sum_distributes {J : Type} (s : Finset J) (χ : J → integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (w : finsupp_zmod_p_pow p m) :
    char_coeff_map_range (∑ j ∈ s, χ j) w = ∑ j ∈ s, char_coeff_map_range (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eval_zero_module_map_teichmuller w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, eval_add_module_map_teichmuller, ih]

private theorem flatten_eq_teichmuller_of_frobenius [CharP (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] [PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] (h : ℤ) (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    state_predicate (flatten_witt_list m h ξ) = char_coeff_map_range (ghost_component_correction_def (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [flatten_witt_list, flatten_sum_additivity, List.map_ofFn, List.sum_ofFn, ghost_component_correction_def, teichmuller_sum_distributes]
  exact Finset.sum_congr rfl fun j _ => sum_of_pair_eq_difference _ _

namespace equivariant_zeta_structure
private theorem zeroth_coeff_zero_eq : X.half_module 0 = X.coordinate_cell 0 := by rw [half_module, zero_smul, zero_eq_single_index_zero]

private theorem torus_identity (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.a (elementary_row_equiv 0 u) * units_to_order_iso ((X.coordinate_cell 0).tor p D t) * X.a (elementary_row_equiv 0 (-u)) = units_to_order_iso ((X.pair_lift_map u).tor p D t) := by
  have lv : X.busemann_linf_action (elementary_row_equiv 0 u) (X.pair_lift_map 0) = X.pair_lift_map u := by
    rw [X.action_on_shift (fixes_hyp 0 u) (u := u) (by rw [elementary_row_equiv_apply]; simp)]
    simp
  rw [tor_action_commute, ← zero_eq_single_index_zero, lv, mul_assoc, ← map_mul, ← elementary_row_additive, add_neg_cancel, elementary_row_zero_trivial, map_one, mul_one]

theorem torus_decomposition (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : units_to_order_iso (conjugated_toral_element X.half_module D w τ) =
    X.indicator_nnreal_module_map_teichmuller 0 ((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1) D τ * X.indicator_nnreal_module_map_teichmuller 0 (-((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [conjugated_toral_element, h, conjugation_element_zero_t]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 τ h)) * units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      units_to_order_iso ((X.coordinate_cell 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 (-τ) h')) =
      units_to_order_iso ((X.coordinate_cell 0).tor p D (-1)) * units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [conjugated_toral_element, dite_eq_right h, adjusted_weight, zeroth_coeff_zero_eq, half_module, indicator_nnreal_module_map_teichmuller, indicator_nnreal_module_map_teichmuller, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← torus_identity]
  simp only [mul_assoc]
  rw [← mul_assoc (units_to_order_iso ((X.coordinate_cell 0).tor p D (Units.mk0 τ h))), quot]

private theorem torus_of_pair {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D : ℕ) (i : ι) :
    X.product_at_index_definition (pair_from_scalar p m c τ) D i = units_to_order_iso (conjugated_toral_element X.half_module D w (τ i)) := by
  rw [torus_decomposition, hc, Int.cast_smul_eq_zsmul]
  simp [product_at_index_definition, prod_X_over_list, indexed_weighted_list_type.at, pair_from_scalar]

private theorem torus_flatten_product (l : List (indexed_weighted_list_type p m ι)) (D : ℕ) (i : ι) :
    X.product_at_index_definition l.flatten D i = (l.map fun 𝔴 => X.product_at_index_definition 𝔴 D i).prod := by
  induction l with
  | nil => simp [product_at_index_definition, prod_X_over_list, indexed_weighted_list_type.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, product_append_multiplicative, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem torus_of_witt_vector (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (D : ℕ) (i : ι) :
    X.product_at_index_definition (flatten_witt_list m h ξ) D i = units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller ξ i)) := by
  rw [flatten_witt_list, torus_flatten_product, witt_vector_unit, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.torus_of_pair (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [modular_inverse_representation hh]; push_cast; rfl) _ D i

section cone_approximation_exists
variable [CharP (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] [PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
include hh

private theorem teichmuller_congruence_mod_p (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    approx_convergence p (fun D i => units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller ξ i)) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1)) D i)
      (X.one_point_to_k (char_coeff_map_range (ghost_component_correction_def (m + 1) h ξ + χ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa only [X.torus_of_witt_vector hh, flatten_eq_teichmuller_of_frobenius, eval_add_module_map_teichmuller] using X.coeff_map_add_scalar_mul (flatten_witt_list m h ξ) (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1))

private theorem witt_vector_frobenius_expansion (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    approx_convergence p (fun D i => units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller ξ i)) • (X.half_module 0).up) (X.one_point_to_k (char_coeff_map_range (ghost_component_correction_def (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa only [eval_zero_module_map_teichmuller, coeff_map_zero, add_zero, zeroth_coeff_zero_eq, coordinate_cell_up_is_zeta] using X.teichmuller_congruence_mod_p hh ξ 0

private theorem witt_vector_frobenius_additive_mod_p (hp : p ≠ 2) (ξ ε : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    approx_convergence p (fun D i => units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller (ξ + ε) i)) • (X.half_module 0).up)
      fun D i => units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller ξ i)) • units_to_order_iso (witt_vector_unit X.half_module D (eval_witt_vector_module_map_teichmuller ε i)) • (X.half_module 0).up :=
  ((X.witt_vector_frobenius_expansion hh (ξ + ε)).trans (X.congruent_characters_equivalence (correction_additive_mod_ideal_pow hp hh ξ ε))).trans
    ((((X.witt_vector_frobenius_expansion hh ε).smul _).trans (X.teichmuller_congruence_mod_p hh ξ _)).symm)
end cone_approximation_exists

variable (hp : p ≠ 2)
include hp
theorem witt_vector_addition_formula : approx_convergence p (ι := WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (fun D q => units_to_order_iso ((witt_vector_unit X.half_module D q.2)⁻¹ * (witt_vector_unit X.half_module D q.1)⁻¹ * witt_vector_unit X.half_module D (q.1 + q.2)) • (X.half_module 0).up)
    fun _ _ => (X.half_module 0).up := by
  obtain ⟨h, hh⟩ := exists_modular_inverse_of_two hp (m + 1)
  have := perfect_ring_for_function_type (p := p) (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  let ξ : WittVector p (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, eval_witt_vector_module_map_teichmuller ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, eval_witt_vector_module_map_teichmuller ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have bound_add_diophantine_approximation_bounds_7 : ∀ q, eval_witt_vector_module_map_teichmuller (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.witt_vector_frobenius_additive_mod_p hh hp ξ ε).smul fun D q => units_to_order_iso ((witt_vector_unit X.half_module D q.2)⁻¹ * (witt_vector_unit X.half_module D q.1)⁻¹)
  simp only [hξ, hε, bound_add_diophantine_approximation_bounds_7, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem witt_vector_teichmuller_integer (r : ℤ) :
    approx_convergence p (ι := Unit) (fun D _ => units_to_order_iso (witt_vector_unit X.half_module D r) • (X.half_module 0).up) fun _ _ => (X.half_module r).up := by
  obtain ⟨h, hh⟩ := exists_modular_inverse_of_two hp (m + 1)
  have := perfect_ring_for_function_type (p := p) Unit
  have key := (X.witt_vector_frobenius_expansion hh (r : WittVector p (Unit → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).trans (X.congruent_characters_equivalence (correction_on_integers_mod_ideal_pow hp hh r))
  rw [eval_smul_single_module_map_teichmuller_2] at key
  simpa only [map_intCast, half_module, Int.cast_smul_eq_zsmul] using key.trans (X.coeff_map_single_witt_ring_over_predicate _)

theorem witt_vector_teichmuller_map : approx_convergence p (ι := ℤ) (fun D z => units_to_order_iso (witt_vector_unit X.half_module D z) • (X.half_module 0).up) fun _ z => (X.half_module z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine approx_convergence.via_predicate_support (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (approx_convergence.approx_eq_gamma fun D z => ?_).trans (((X.witt_vector_teichmuller_integer hp j.val).comp fun _ _ => ()).trans (approx_convergence.approx_eq_gamma fun D z => ?_))
  · rw [witt_poly_truncation_invariance X.half_module D (zmod_eq_implies_witt_coeff_eq (res z))]
  · rw [res z]
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

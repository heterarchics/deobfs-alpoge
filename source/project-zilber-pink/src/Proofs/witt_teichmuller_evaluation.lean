module

public import Proofs.sup_finset_valuation
public import Proofs.witt_unitary_construction
import Proofs.teichmuller_projection_ker

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

private theorem exists_inverse_of_two_mod_p_pow (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem two_inverse_eq_h_in_zmod {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem function_type_is_perfect_ring (ι : Type) : PerfectRing (ι → positive_valuation_set p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := positive_valuation_set p) (p := p)).comp_left⟩

private theorem coeff_determined_by_zmod_reduction {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (positive_valuation_set p)).coeff j = (r : WittVector p (positive_valuation_set p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev eval_witt_poly (ξ : WittVector p (ι → positive_valuation_set p)) (i : ι) : WittVector p (positive_valuation_set p) :=
  WittVector.map (Pi.evalRingHom (fun _ => positive_valuation_set p) i) ξ

private def pair_from_scalar_and_tau (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → positive_valuation_set p)  : indexed_list_type p m ι :=
  [(c • single_finsupp_probabilistic_independence_bounds 1, τ), (-(c • single_finsupp_probabilistic_independence_bounds 1), -τ)]

private def flatten_list_from_witt_coefficients (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → positive_valuation_set p)) : indexed_list_type p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    pair_from_scalar_and_tau p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem eval_pair_equals_scaled_difference (c : ℤ) (τ : ι → positive_valuation_set p) :
    F_S_inverse (pair_from_scalar_and_tau p m c τ) = submatrix_2 (c • (commutator_x τ - commutator_x (-τ))) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [smul_sub, sub_eq_add_neg, strong_pred_add, eval_negation, eval_smul_single_module_map_teichmuller_3, eval_smul_single_module_map_teichmuller_3]
  simp [F_S_inverse, pair_from_scalar_and_tau]

private theorem eval_flatten_equals_sum_of_evals (l : List (indexed_list_type p m ι)) : F_S_inverse l.flatten = (l.map F_S_inverse).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [to_finsupp_add, ih]

private theorem eval_flatten_list_equals_teichmuller_sum [CharP (ι → positive_valuation_set p) p] [PerfectRing (ι → positive_valuation_set p) p] (h : ℤ)
    (ξ : WittVector p (ι → positive_valuation_set p)) :
    F_S_inverse (flatten_list_from_witt_coefficients m h ξ) = submatrix_2 (def_witt_frobenius_approx (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [flatten_list_from_witt_coefficients, eval_flatten_equals_sum_of_evals, List.map_ofFn, List.sum_ofFn, def_witt_frobenius_approx]
  refine (Finset.sum_congr rfl fun j _ => eval_pair_equals_scaled_difference _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (submatrix_2 · (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)) (strong_pred_add · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (commutator_x (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - commutator_x (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace equivariant_zeta_structure
private theorem two_constructions_agree_at_zero : X.lift_additivity_formula 0 = X.coordinate_cell 0 := by
  rw [equivariant_zeta_structure.lift_additivity_formula, zero_smul, X.element_from_vector_zero_eq_coordinate_cell_zero]

private theorem product_identity_for_torsion (u : localization_at_prime_derivation_existence_localization p m) (D : ℕ) (t : (positive_valuation_set p)ˣ) :
    X.a (unit_from_truncation 0 u) * units_to_order_iso_sub ((X.coordinate_cell 0).tor p D t) * X.a (unit_from_truncation 0 (-u)) =
      units_to_order_iso_sub ((X.tower_10_pow_100 u).tor p D t) := by
  rw [X.tor_commute_a, X.eval_zero_of_truncation_equals_zeta_map, mul_assoc, ← map_mul, ← unit_from_truncation_additive, add_neg_cancel, Z_update_trivial, map_one,
    mul_one]

theorem tor_factorization_identity (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : positive_valuation_set p) : units_to_order_iso_sub (witt_unitary_conjugation X.lift_additivity_formula D w τ) =
    X.indicator_nnreal_module_map_teichmuller 0 ((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1) D τ * X.indicator_nnreal_module_map_teichmuller 0 (-((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [witt_unitary_at_zero_is_one, zero_exponent]
  have hn : -(t : positive_valuation_set p) = ((-1 * t : (positive_valuation_set p)ˣ) : positive_valuation_set p) := by simp
  have key : X.a (unit_from_truncation 0 ((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1)) * (units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (-1)))⁻¹ *
      X.a (unit_from_truncation 0 (-((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1))) = units_to_order_iso_sub ((X.lift_additivity_formula (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.product_identity_for_torsion _ D (-1)
  rw [hn, indicator_nnreal_module_map_teichmuller, indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    witt_unitary_conjugation, dite_eq_right t.ne_zero, Units.mk0_val, adjusted_weight, X.two_constructions_agree_at_zero]
  simp only [map_mul, map_inv, ← key]
  group

private theorem component_evaluation_via_pair {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → positive_valuation_set p) (D : ℕ) (i : ι) :
    X.product_at_index_definition (pair_from_scalar_and_tau p m c τ) D i = units_to_order_iso_sub (witt_unitary_conjugation X.lift_additivity_formula D w (τ i)) := by
  rw [tor_factorization_identity, hc, Int.cast_smul_eq_zsmul]
  simp [product_at_index_definition, eqv_scaling, indexed_list_type.at, pair_from_scalar_and_tau]

private theorem flatten_ghost_component_prod (l : List (indexed_list_type p m ι)) (D : ℕ) (i : ι) :
    X.product_at_index_definition l.flatten D i = (l.map fun 𝔴 => X.product_at_index_definition 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [eval_mul_concat, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem ghost_component_of_teichmuller_lift_witt_ring_over_predicate (ξ : WittVector p (ι → positive_valuation_set p)) (D : ℕ) (i : ι) :
    X.product_at_index_definition (flatten_list_from_witt_coefficients m h ξ) D i = units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ξ i)) := by
  rw [flatten_list_from_witt_coefficients, flatten_ghost_component_prod, witt_unitary_product, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.component_evaluation_via_pair (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [two_inverse_eq_h_in_zmod hh]; push_cast; rfl)]
  simp [eval_witt_poly]

section cone_approximation_exists
variable [CharP (ι → positive_valuation_set p) p] [PerfectRing (ι → positive_valuation_set p) p]
include hh

private theorem teichmuller_congruence_mod_p (ξ : WittVector p (ι → positive_valuation_set p)) (χ : integer_monoid_algebra (ι → positive_valuation_set p)) :
    same_charpoly_under_rep p (fun D i => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ξ i)) • X.one_point_to_k (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds 1)) D i)
      (X.one_point_to_k (submatrix_2 (def_witt_frobenius_approx (m + 1) h ξ + χ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa only [X.ghost_component_of_teichmuller_lift_witt_ring_over_predicate hh, eval_flatten_list_equals_teichmuller_sum, strong_pred_add] using X.sum_coefficient_product (flatten_list_from_witt_coefficients m h ξ) (submatrix_2 χ (single_finsupp_probabilistic_independence_bounds 1))

private theorem ghost_map_witt_vector_cocycle (ξ : WittVector p (ι → positive_valuation_set p)) :
    same_charpoly_under_rep p (fun D i => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ξ i)) • (X.lift_additivity_formula 0).up)
      (X.one_point_to_k (submatrix_2 (def_witt_frobenius_approx (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa [zero_is_algebraic_bounded, coeff_map_zero, X.two_constructions_agree_at_zero, coordinate_cell_up_is_zeta] using X.teichmuller_congruence_mod_p hh ξ 0

private theorem ghost_map_additive_cocycle (hp : p ≠ 2) (ξ ε : WittVector p (ι → positive_valuation_set p)) :
    same_charpoly_under_rep p (fun D i => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly (ξ + ε) i)) • (X.lift_additivity_formula 0).up)
      fun D i => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ξ i)) • units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ε i)) •
        (X.lift_additivity_formula 0).up := by
  exact (X.ghost_map_witt_vector_cocycle hh (ξ + ε)).trans <| (X.congruence_from_power_membership (frobenius_approx_additive_mod_p_pow hp hh ξ ε)).trans <|
    (X.teichmuller_congruence_mod_p hh ξ _).symm.trans
      ((X.ghost_map_witt_vector_cocycle hh ε).smul fun D i => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D (eval_witt_poly ξ i))).symm
end cone_approximation_exists

variable (hp : p ≠ 2)
include hp
theorem ghost_map_witt_addition_cocycle : same_charpoly_under_rep p (ι := WittVector p (positive_valuation_set p) × WittVector p (positive_valuation_set p))
    (fun D q => units_to_order_iso_sub ((witt_unitary_product X.lift_additivity_formula D q.2)⁻¹ * (witt_unitary_product X.lift_additivity_formula D q.1)⁻¹ * witt_unitary_product X.lift_additivity_formula D (q.1 + q.2)) •
      (X.lift_additivity_formula 0).up)
    fun _ _ => (X.lift_additivity_formula 0).up := by
  obtain ⟨h, hh⟩ := exists_inverse_of_two_mod_p_pow hp (m + 1)
  haveI := function_type_is_perfect_ring (p := p) (WittVector p (positive_valuation_set p) × WittVector p (positive_valuation_set p))
  let ξ : WittVector p (WittVector p (positive_valuation_set p) × WittVector p (positive_valuation_set p) → positive_valuation_set p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (positive_valuation_set p) × WittVector p (positive_valuation_set p) → positive_valuation_set p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, eval_witt_poly ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, eval_witt_poly ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have g_inverse_lipschitz : ∀ q, eval_witt_poly (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← eval_witt_poly, ← eval_witt_poly, e1, e2])
  refine (same_charpoly_under_rep.of_equality fun D q => ?_).trans ((((X.ghost_map_additive_cocycle hh hp ξ ε).smul fun D q =>
    units_to_order_iso_sub ((witt_unitary_product X.lift_additivity_formula D q.2)⁻¹ * (witt_unitary_product X.lift_additivity_formula D q.1)⁻¹))).trans (same_charpoly_under_rep.of_equality fun D q => ?_))
  · simp only [g_inverse_lipschitz, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem normalize_unit_evaluation (r : ℤ) :
    same_charpoly_under_rep p (ι := Unit) (fun D _ => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D r) • (X.lift_additivity_formula 0).up)
      fun _ _ => (X.lift_additivity_formula r).up := by
  obtain ⟨h, hh⟩ := exists_inverse_of_two_mod_p_pow hp (m + 1)
  haveI := function_type_is_perfect_ring (p := p) Unit
  have e : ∀ i : Unit, eval_witt_poly (r : WittVector p (Unit → positive_valuation_set p)) i = r := fun _ => map_intCast _ _
  have g_inverse_lipschitz : same_charpoly_under_rep p (X.one_point_to_k (submatrix_2 (r • commutator_x 1) (single_finsupp_probabilistic_independence_bounds 1))) fun _ (_ : Unit) => (X.lift_additivity_formula r).up := by
    rw [eval_smul_single_module_map_teichmuller_3]
    exact (X.finsupp_single_x _).trans (same_charpoly_under_rep.of_equality fun _ _ => by rw [equivariant_zeta_structure.lift_additivity_formula, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.ghost_map_witt_vector_cocycle hh _).trans ((X.congruence_from_power_membership (frobenius_approx_on_integers_mod_p_pow hp hh r)).trans g_inverse_lipschitz)

theorem ghost_map_integer_cocycle_indexed : same_charpoly_under_rep p (ι := ℤ) (fun D z => units_to_order_iso_sub (witt_unitary_product X.lift_additivity_formula D z) • (X.lift_additivity_formula 0).up)
    fun _ z => (X.lift_additivity_formula z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine same_charpoly_under_rep.of_finite_fibers_x (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (same_charpoly_under_rep.of_equality fun D z => ?_).trans (((X.normalize_unit_evaluation hp j.val).comp fun _ _ => ()).trans
    (same_charpoly_under_rep.of_equality fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [witt_unitary_product_respects_truncation _ _ (coeff_determined_by_zmod_reduction (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.lift_additivity_formula w).up) (hj.trans hz.symm)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

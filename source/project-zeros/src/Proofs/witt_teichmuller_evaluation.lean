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
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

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

private theorem function_type_is_perfect_ring (ι : Type) : PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (p := p)).comp_left⟩

private theorem coeff_determined_by_zmod_reduction {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).coeff j = (r : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev eval_witt_vector_module_map_teichmuller (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (i : ι) : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) i) ξ

private def pair_from_scalar_and_tau (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)  : indexed_list_type p m ι :=
  [(c • single_finsupp_probabilistic_independence_bounds 1, τ), (-(c • single_finsupp_probabilistic_independence_bounds 1), -τ)]

private def flatten_list_from_witt_coefficients (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : indexed_list_type p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    pair_from_scalar_and_tau p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem eval_pair_equals_scaled_difference (c : ℤ) (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    finsupp_char_to_coeff (pair_from_scalar_and_tau p m c τ) = char_coeff_map_range (c • (single_element τ - single_element (-τ))) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [smul_sub, sub_eq_add_neg, eval_additive_module_map_teichmuller, eval_negation, eval_smul_single_module_map_teichmuller_3, eval_smul_single_module_map_teichmuller_3]
  simp [finsupp_char_to_coeff, pair_from_scalar_and_tau]

private theorem eval_flatten_equals_sum_of_evals (l : List (indexed_list_type p m ι)) : finsupp_char_to_coeff l.flatten = (l.map finsupp_char_to_coeff).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [to_finsupp_add, ih]

private theorem eval_flatten_list_equals_teichmuller_sum [CharP (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p] [PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p] (h : ℤ)
    (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    finsupp_char_to_coeff (flatten_list_from_witt_coefficients m h ξ) = char_coeff_map_range (def_witt_frobenius_approx (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1) := by
  rw [flatten_list_from_witt_coefficients, eval_flatten_equals_sum_of_evals, List.map_ofFn, List.sum_ofFn, def_witt_frobenius_approx]
  refine (Finset.sum_congr rfl fun j _ => eval_pair_equals_scaled_difference _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (char_coeff_map_range · (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) (eval_additive_module_map_teichmuller · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (single_element (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - single_element (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace equivariant_zeta_structure
private theorem two_constructions_agree_at_zero : X.span_abbrev 0 = X.coordinate_cell 0 := by
  rw [equivariant_zeta_structure.span_abbrev, zero_smul, X.element_from_vector_zero_eq_coordinate_cell_zero]

private theorem product_identity_for_torsion (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.a (unit_from_truncation 0 u) * units_to_order_iso_sub ((X.coordinate_cell 0).tor p D t) * X.a (unit_from_truncation 0 (-u)) =
      units_to_order_iso_sub ((X.step_function_neg_half u).tor p D t) := by
  rw [X.tor_commute_a, X.eval_zero_of_truncation_equals_zeta_map, mul_assoc, ← map_mul, ← unit_from_truncation_additive, add_neg_cancel, unit_from_truncation_zero, map_one,
    mul_one]

theorem evaluation_factors_as_product (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : units_to_order_iso_sub (witt_unitary_conjugation X.span_abbrev D w τ) =
    X.combined_subspace 0 ((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1) D τ * X.combined_subspace 0 (-((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [witt_unitary_at_zero_is_one, zero_exponent]
  have hn : -(t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = ((-1 * t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by simp
  have key : X.a (unit_from_truncation 0 ((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1)) * (units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (-1)))⁻¹ *
      X.a (unit_from_truncation 0 (-((w * 2⁻¹) • single_finsupp_probabilistic_independence_bounds 1))) = units_to_order_iso_sub ((X.span_abbrev (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.product_identity_for_torsion _ D (-1)
  rw [hn, combined_subspace, combined_subspace, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    witt_unitary_conjugation, dite_eq_right t.ne_zero, Units.mk0_val, toral_base_element, X.two_constructions_agree_at_zero]
  simp only [map_mul, map_inv, ← key]
  group

private theorem component_evaluation_via_pair {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (D : ℕ) (i : ι) :
    X.product_at_index_definition (pair_from_scalar_and_tau p m c τ) D i = units_to_order_iso_sub (witt_unitary_conjugation X.span_abbrev D w (τ i)) := by
  rw [evaluation_factors_as_product, hc, Int.cast_smul_eq_zsmul]
  simp [product_at_index_definition, gaussian_weight, indexed_list_type.at, pair_from_scalar_and_tau]

private theorem flatten_ghost_component_prod (l : List (indexed_list_type p m ι)) (D : ℕ) (i : ι) :
    X.product_at_index_definition l.flatten D i = (l.map fun 𝔴 => X.product_at_index_definition 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [eval_mul_concat, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem ghost_component_of_teichmuller_lift_witt_ring_over_predicate (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (D : ℕ) (i : ι) :
    X.product_at_index_definition (flatten_list_from_witt_coefficients m h ξ) D i = units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ξ i)) := by
  rw [flatten_list_from_witt_coefficients, flatten_ghost_component_prod, witt_unitary_product, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.component_evaluation_via_pair (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [two_inverse_eq_h_in_zmod hh]; push_cast; rfl)]
  simp [eval_witt_vector_module_map_teichmuller]

section cone_approximation_exists
variable [CharP (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p] [PerfectRing (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p]
include hh

private theorem teichmuller_congruence_mod_p (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (χ : integer_monoid_algebra (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    approx_convergence p (fun D i => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ξ i)) • X.one_point_to_k (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1)) D i)
      (X.one_point_to_k (char_coeff_map_range (def_witt_frobenius_approx (m + 1) h ξ + χ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa only [X.ghost_component_of_teichmuller_lift_witt_ring_over_predicate hh, eval_flatten_list_equals_teichmuller_sum, eval_additive_module_map_teichmuller] using X.sum_coefficient_product (flatten_list_from_witt_coefficients m h ξ) (char_coeff_map_range χ (single_finsupp_probabilistic_independence_bounds 1))

private theorem ghost_map_witt_vector_cocycle (ξ : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    approx_convergence p (fun D i => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ξ i)) • (X.span_abbrev 0).up)
      (X.one_point_to_k (char_coeff_map_range (def_witt_frobenius_approx (m + 1) h ξ) (single_finsupp_probabilistic_independence_bounds 1))) := by
  simpa [eval_zero_module_map_teichmuller, coeff_map_zero, X.two_constructions_agree_at_zero, coordinate_cell_up_is_zeta] using X.teichmuller_congruence_mod_p hh ξ 0

private theorem ghost_map_additive_cocycle (hp : p ≠ 2) (ξ ε : WittVector p (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    approx_convergence p (fun D i => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller (ξ + ε) i)) • (X.span_abbrev 0).up)
      fun D i => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ξ i)) • units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ε i)) •
        (X.span_abbrev 0).up := by
  exact (X.ghost_map_witt_vector_cocycle hh (ξ + ε)).trans <| (X.congruence_from_power_membership (frobenius_approx_additive_mod_p_pow hp hh ξ ε)).trans <|
    (X.teichmuller_congruence_mod_p hh ξ _).symm.trans
      ((X.ghost_map_witt_vector_cocycle hh ε).smul fun D i => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D (eval_witt_vector_module_map_teichmuller ξ i))).symm
end cone_approximation_exists

variable (hp : p ≠ 2)
include hp
theorem ghost_map_witt_addition_cocycle : approx_convergence p (ι := WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    (fun D q => units_to_order_iso_sub ((witt_unitary_product X.span_abbrev D q.2)⁻¹ * (witt_unitary_product X.span_abbrev D q.1)⁻¹ * witt_unitary_product X.span_abbrev D (q.1 + q.2)) •
      (X.span_abbrev 0).up)
    fun _ _ => (X.span_abbrev 0).up := by
  obtain ⟨h, hh⟩ := exists_inverse_of_two_mod_p_pow hp (m + 1)
  haveI := function_type_is_perfect_ring (p := p) (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
  let ξ : WittVector p (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) × WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, eval_witt_vector_module_map_teichmuller ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, eval_witt_vector_module_map_teichmuller ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have eval_rename_sum_inr_eq_aeval_map : ∀ q, eval_witt_vector_module_map_teichmuller (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← eval_witt_vector_module_map_teichmuller, ← eval_witt_vector_module_map_teichmuller, e1, e2])
  refine (approx_convergence.of_equality fun D q => ?_).trans ((((X.ghost_map_additive_cocycle hh hp ξ ε).smul fun D q =>
    units_to_order_iso_sub ((witt_unitary_product X.span_abbrev D q.2)⁻¹ * (witt_unitary_product X.span_abbrev D q.1)⁻¹))).trans (approx_convergence.of_equality fun D q => ?_))
  · simp only [eval_rename_sum_inr_eq_aeval_map, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem ghost_map_integer_scalar_cocycle (r : ℤ) :
    approx_convergence p (ι := Unit) (fun D _ => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D r) • (X.span_abbrev 0).up)
      fun _ _ => (X.span_abbrev r).up := by
  obtain ⟨h, hh⟩ := exists_inverse_of_two_mod_p_pow hp (m + 1)
  haveI := function_type_is_perfect_ring (p := p) Unit
  have e : ∀ i : Unit, eval_witt_vector_module_map_teichmuller (r : WittVector p (Unit → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) i = r := fun _ => map_intCast _ _
  have eval_rename_sum_inr_eq_aeval_map : approx_convergence p (X.one_point_to_k (char_coeff_map_range (r • single_element 1) (single_finsupp_probabilistic_independence_bounds 1))) fun _ (_ : Unit) => (X.span_abbrev r).up := by
    rw [eval_smul_single_module_map_teichmuller_3]
    exact (X.finsupp_single_x _).trans (approx_convergence.of_equality fun _ _ => by rw [equivariant_zeta_structure.span_abbrev, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.ghost_map_witt_vector_cocycle hh _).trans ((X.congruence_from_power_membership (frobenius_approx_on_integers_mod_p_pow hp hh r)).trans eval_rename_sum_inr_eq_aeval_map)

theorem ghost_map_integer_cocycle_indexed : approx_convergence p (ι := ℤ) (fun D z => units_to_order_iso_sub (witt_unitary_product X.span_abbrev D z) • (X.span_abbrev 0).up)
    fun _ z => (X.span_abbrev z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine approx_convergence.of_finite_fibers_x (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (approx_convergence.of_equality fun D z => ?_).trans (((X.ghost_map_integer_scalar_cocycle hp j.val).comp fun _ _ => ()).trans
    (approx_convergence.of_equality fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [witt_unitary_product_respects_truncation _ _ (coeff_determined_by_zmod_reduction (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.span_abbrev w).up) (hj.trans hz.symm)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller

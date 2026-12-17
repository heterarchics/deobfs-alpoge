import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.derivation_extension_norms
import Proofs.elliptic_curve_frame
import Proofs.log_height_invariance
import Proofs.elliptic_curve_torsion_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.torsion_bound_main_results

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F elliptic_torsion_conjecture.G Polynomial WeierstrassCurve.Affine

theorem ring_hom_preserves_extended_point_invariants_torsion_bound_main_results : ring_hom_preserves_extended_point_invariants_elliptic_curve_torsion_height_bounds := by
  intro product_finite_type h_product_finite _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, X_sub_C_ne_zero_2 (m P) = φ (X_sub_C_ne_zero_2 P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have h_set_eq_singleton : nonzero_points_set (φ l) (C.map m) = m '' nonzero_points_set l C := by
    have h0 : nonzero_points_set (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (nonzero_points_set l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : product_finite_type → product_finite_type) (g' : h_product_finite → h_product_finite), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ nonzero_points_set (φ l) (C.map m), g' (X_sub_C_ne_zero_2 T) = φ (∑ᶠ T ∈ nonzero_points_set l C, g (X_sub_C_ne_zero_2 T)) := by
    intro g g' hg
    rw [h_set_eq_singleton, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (X_sub_C_ne_zero_2 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have add_order_eq_n : to_fin_conversion (φ l) (C.map m) = to_fin_conversion l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have h_map_nat_cast : ((to_fin_conversion (φ l) (C.map m) : ℕ) : h_product_finite) = φ (to_fin_conversion l C : product_finite_type) := by rw [add_order_eq_n, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one (φ l) = φ (a_le_t_minus_invR_times_J_t_eq_one l) := by simp [a_le_t_minus_invR_times_J_t_eq_one]
  have hsx : sum_x_coords (φ l) (C.map m) = φ (sum_x_coords l C) := by
    unfold sum_x_coords; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have height_eq_one_when_in_ring : sum_deriv_f_eval (φ l) (C.map m) = φ (sum_deriv_f_eval l C) := by
    unfold sum_deriv_f_eval
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv (φ l) (C.map m) = φ (sum_2f_plus_x_deriv l C) := by
    unfold sum_2f_plus_x_deriv
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨add_order_eq_n, ?_, ?_, ?_⟩, hsx, height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization, by simp [g, height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization, main_implication_one_holds_number_theoretic_transfer, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [tuple_l_a_P_Q_R]
    · simp [tuple_l_a_P_Q_R, a, map_ofNat]
    · simp [tuple_l_a_P_Q_R, P, p, hsx, h_map_nat_cast, main_implication_one_holds_number_theoretic_transfer, map_ofNat]
    · simp [tuple_l_a_P_Q_R, Q, height_eq_one_when_in_ring, h_map_nat_cast, main_implication_one_holds_number_theoretic_transfer, map_ofNat]
    · simp [tuple_l_a_P_Q_R, R, height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization, h_map_nat_cast, main_implication_one_holds_number_theoretic_transfer, map_ofNat]
  · unfold product_linear_factors_elliptic_torsion_conjecture
    rw [h_set_eq_singleton, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (X_sub_C_ne_zero_2 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.norm_tuple
    rw [h_set_eq_singleton, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / X_sub_C_ne_zero_2 T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem weierstrass_torsion_bound_conjecture_torsion_bound_main_results : weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (two_torsion_field W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (two_torsion_field W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (two_torsion_field W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have reduction_coordinate_height_dichotomy : Module.finrank K (two_torsion_field W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (two_torsion_field W) = Module.finrank ℚ (two_torsion_field W) :=
    Module.finrank_mul_finrank ℚ K (two_torsion_field W)
  rw [← h7]
  nlinarith



end elliptic_torsion_conjecture.F.torsion_bound_main_results

namespace elliptic_torsion_conjecture.F

theorem ring_hom_preserves_extended_invariants_restated : ring_hom_preserves_extended_point_invariants_elliptic_curve_torsion_height_bounds := torsion_bound_main_results.ring_hom_preserves_extended_point_invariants_torsion_bound_main_results

theorem ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_2 : ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3 := fun product_finite_type h_product_finite _ _ _ _ _ _ φ l m hm C _ =>
  (ring_hom_preserves_extended_invariants_restated product_finite_type h_product_finite φ l m hm C).1

theorem weierstrass_torsion_bound_restated : weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds := torsion_bound_main_results.weierstrass_torsion_bound_conjecture_torsion_bound_main_results

end elliptic_torsion_conjecture.F

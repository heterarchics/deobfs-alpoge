import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.valuation_transcendence_bounds

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {product_finite_type h_product_finite : Type} [Field product_finite_type] [Field h_product_finite] [DecidableEq product_finite_type] [DecidableEq h_product_finite]
  (φ : product_finite_type →+* h_product_finite) (l : product_finite_type)
  (m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point)

def affine_map_compat : Prop :=
  ∀ (x y : product_finite_type) (h : (augmented_label l).toAffine.Nonsingular x y),
    ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem point_map_commutes_with_phi (hm : affine_map_compat φ l m) (P : (augmented_label l).toAffine.Point) : X_sub_C_ne_zero_2 (m P) = φ (X_sub_C_ne_zero_2 P) := by
  cases P with
  | zero =>
    show X_sub_C_ne_zero_2 (m 0) = φ (X_sub_C_ne_zero_2 (0 : (augmented_label l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem span_map_image_eq (hinj : Function.Injective m) (C : AddSubgroup (augmented_label l).toAffine.Point) :
    nonzero_points_set (φ l) (C.map m) = m '' nonzero_points_set l C := by
  simp only [nonzero_points_set, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem span_finite (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] : (nonzero_points_set l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (augmented_label l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem poly_eval_commutes_phi (x : product_finite_type) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem poly_derivative_eval_commutes_phi (x : product_finite_type) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem finsum_commutes_phi (hm : affine_map_compat φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (g : product_finite_type → product_finite_type) (g' : h_product_finite → h_product_finite)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ nonzero_points_set (φ l) (C.map m), g' (X_sub_C_ne_zero_2 T) = φ (∑ᶠ T ∈ nonzero_points_set l C, g (X_sub_C_ne_zero_2 T)) := by
  rw [span_map_image_eq φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ nonzero_points_set l C, g (X_sub_C_ne_zero_2 T)) = (φ : product_finite_type →+ h_product_finite) (∑ᶠ T ∈ nonzero_points_set l C, g (X_sub_C_ne_zero_2 T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (span_finite l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [point_map_commutes_with_phi φ l m hm, hg]
  rfl

theorem valuation_pullback_formula (hinj : Function.Injective m) (C : AddSubgroup (augmented_label l).toAffine.Point) :
    to_fin_conversion (φ l) (C.map m) = to_fin_conversion l C :=
  AddSubgroup.card_map_of_injective hinj

theorem indexed_family_commutes_phi (hm : affine_map_compat φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (i : Fin 5) :
    tuple_l_a_P_Q_R (φ l) (C.map m) i = φ (tuple_l_a_P_Q_R l C i) := by
  have hsx : sum_x_coords (φ l) (C.map m) = φ (sum_x_coords l C) :=
    finsum_commutes_phi φ l m hm hinj C id id (fun _ => rfl)
  have height_eq_one_when_in_ring : sum_deriv_f_eval (φ l) (C.map m) = φ (sum_deriv_f_eval l C) := by
    unfold sum_deriv_f_eval
    exact finsum_commutes_phi φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (poly_derivative_eval_commutes_phi φ l)
  have algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv (φ l) (C.map m) = φ (sum_2f_plus_x_deriv l C) := by
    unfold sum_2f_plus_x_deriv
    exact finsum_commutes_phi φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, poly_eval_commutes_phi φ l, poly_derivative_eval_commutes_phi φ l])
  have ho : ((to_fin_conversion (φ l) (C.map m) : ℕ) : h_product_finite) = φ (to_fin_conversion l C : product_finite_type) := by
    rw [valuation_pullback_formula φ l m hinj C, map_natCast]
  have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one (φ l) = φ (a_le_t_minus_invR_times_J_t_eq_one l) := by simp [a_le_t_minus_invR_times_J_t_eq_one]
  fin_cases i
  · rfl
  · simp [tuple_l_a_P_Q_R, a, map_div₀, map_ofNat]
  · simp only [tuple_l_a_P_Q_R, P, p]
    rw [hsx, ho, main_implication_one_holds_number_theoretic_transfer]; simp [map_div₀, map_ofNat]
  · simp only [tuple_l_a_P_Q_R, Q]
    rw [height_eq_one_when_in_ring, ho, main_implication_one_holds_number_theoretic_transfer]; simp [map_div₀, map_ofNat]
  · simp only [tuple_l_a_P_Q_R, R]
    rw [height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization, ho, main_implication_one_holds_number_theoretic_transfer]; simp [map_div₀, map_ofNat]

theorem subgroup_map_commutes_phi (hm : affine_map_compat φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    product_linear_factors_elliptic_torsion_conjecture (φ l) (C.map m) = (product_linear_factors_elliptic_torsion_conjecture l C).map φ := by
  unfold product_linear_factors_elliptic_torsion_conjecture
  rw [span_map_image_eq φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (X_sub_C_ne_zero_2 T)))
    (Polynomial.mapRingHom φ).toMonoidHom (span_finite l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [point_map_commutes_with_phi φ l m hm]
  simp

end Nat

theorem subgroup_eq_of_same_card_zmultiples {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end elliptic_torsion_conjecture.L.valuation_transcendence_bounds

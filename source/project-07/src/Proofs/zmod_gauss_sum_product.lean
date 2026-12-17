module
public import Proofs.minimal_weierstrass_equation
public import Proofs.canonical_subgroup_torsion

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem unit_smul_nonzero (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • zmod_pair_selector p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [zmod_pair_selector] using congrFun h 1
  | some t => simpa [zmod_pair_selector] using congrFun h 0

private theorem bijection_on_nonzero_vectors (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun pair_eliminate : Option (ZMod p) × (ZMod p)ˣ => (pair_eliminate.2 : ZMod p) • zmod_pair_selector p pair_eliminate.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun pair_eliminate _ => ?_, fun pair_eliminate _ h_computable_k _ h => ?_, fun v boolean_component_weight => ?_⟩
  · simpa using unit_smul_nonzero p pair_eliminate.1 pair_eliminate.2
  · obtain ⟨c, k⟩ := pair_eliminate
    obtain ⟨c', k'⟩ := h_computable_k
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [zmod_pair_selector, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have cons_le_sum_pairs : v ≠ 0 := by simpa using boolean_component_weight
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact cons_le_sum_pairs (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zmod_pair_selector, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zmod_pair_selector, mul_div_cancel₀ _ h0]

open Classical in
private theorem torsion_points_in_image_iff {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he : full_p_torsion_embedding W p e) (T : weierstrass_points_algebraic_closure W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase boolean_component_weight (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem product_independent_of_embedding {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he : full_p_torsion_embedding W p e) (coroot_commutes_with_other_e : full_p_torsion_embedding W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), division_polynomial_product _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), division_polynomial_product _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image coroot_commutes_with_other_e.1.injOn]
  congr 1
  ext T
  rw [torsion_points_in_image_iff he, torsion_points_in_image_iff coroot_commutes_with_other_e]

open Classical in
private theorem product_rewrite_over_option {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he : full_p_torsion_embedding W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), division_polynomial_product _ p (e v) =
      ∏ c : Option (ZMod p), division_polynomial_product (W.baseChange (AlgebraicClosure F)) p
        (e (zmod_pair_selector p c)) ^ (p - 1) := by
  have add_order_eq_n (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      division_polynomial_product _ p (e ((k : ZMod p) • zmod_pair_selector p c)) = division_polynomial_product _ p (e (zmod_pair_selector p c)) := by
    have hc : zmod_pair_selector p c ≠ 0 := by simpa using unit_smul_nonzero p c 1
    refine canonical_subgroup_independent_of_generator_valuation_height_bounds_5_2 _ _ p _ _ Fact.out (add_order_eq_n _ hc)
      (add_order_eq_n _ (unit_smul_nonzero p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := bijection_on_nonzero_vectors p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun pair_eliminate => (pair_eliminate.2 : ZMod p) • zmod_pair_selector p pair_eliminate.1)
    (fun pair_eliminate _ => hb.mapsTo (Set.mem_univ pair_eliminate)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem product_equals_one (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e (zmod_pair_selector p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', coroot_commutes_with_other_e, H_product_rule⟩ := h_equivariant_perm F W p hΔ hp
  rw [← product_rewrite_over_option he, product_independent_of_embedding he coroot_commutes_with_other_e]
  exact H_product_rule

end valuation_height_bounds_4

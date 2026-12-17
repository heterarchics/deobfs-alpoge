module
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma prime_order_elements_generate_same_subgroup {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have h_map_algebra : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, h_map_algebra, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma zmultiples_of_prime_order_characterization {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have infimum_related_value : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, infimum_related_value⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at infimum_related_value
    exact h0 infimum_related_value.symm

open Classical in
private lemma zmultiples_equal_invariant {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : division_polynomial_product W p Q = division_polynomial_product W p P := by
  classical
  have obtain_decomp : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (prime_order_elements_generate_same_subgroup hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [zmultiples_of_prime_order_characterization hp hQ, zmultiples_of_prime_order_characterization hp hP, obtain_decomp]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl exists_compatible_beta
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) exists_compatible_beta
  unfold division_polynomial_product
  congr 2
  rw [← Finset.prod_image (f := fun R => weierstrass_cubic_polynomial W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => weierstrass_cubic_polynomial W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma galois_action_preserves_x_coordinate (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    (galois_action_on_weierstrass_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [galois_action_on_weierstrass_points, Affine.Point.map_some]

private lemma galois_commutes_with_weierstrass_cubic_polynomial (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (weierstrass_cubic_polynomial (W.baseChange (AlgebraicClosure F)) x) =
      weierstrass_cubic_polynomial (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [weierstrass_cubic_polynomial, WeierstrassCurve.baseChange, map_ofNat]

private lemma galois_fixes_discriminant (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma galois_commutes_with_valuation_height_bounds_5 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : weierstrass_points_algebraic_closure W) :
    σ (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p P) =
      division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (galois_action_on_weierstrass_points W σ P) := by
  unfold division_polynomial_product
  rw [map_div₀, map_pow, map_pow, map_prod, galois_fixes_discriminant]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [galois_commutes_with_weierstrass_cubic_polynomial, ← galois_action_preserves_x_coordinate, map_nsmul]

open Classical in
private lemma tate_torsion_injective (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (galois_action_on_weierstrass_points W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem torsion_x_coords_rational_holds : torsion_x_coords_rational := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨add_order_eq_n, analytic_approx, dg_deg_bot_eq⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (division_polynomial_product _ p (T 0) + division_polynomial_product _ p (T 1)) =
          division_polynomial_product _ p (T 0) + division_polynomial_product _ p (T 1) ∧
        σ (division_polynomial_product _ p (T 0) * division_polynomial_product _ p (T 1)) =
          division_polynomial_product _ p (T 0) * division_polynomial_product _ p (T 1) := by
    intro σ
    obtain ⟨ring_int_embedding, hj0⟩ := dg_deg_bot_eq σ 0
    obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ := dg_deg_bot_eq σ 1
    have h_base_change_2 : ∀ i, addOrderOf (galois_action_on_weierstrass_points W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (galois_action_on_weierstrass_points W σ) (tate_torsion_injective W σ), add_order_eq_n]
    have h0 : σ (division_polynomial_product _ p (T 0)) = division_polynomial_product _ p (T ring_int_embedding) := by
      rw [galois_commutes_with_valuation_height_bounds_5]
      exact zmultiples_equal_invariant _ hp (add_order_eq_n ring_int_embedding) (h_base_change_2 0) hj0
    have h1 : σ (division_polynomial_product _ p (T 1)) = division_polynomial_product _ p (T aeval_ring_hom_transcendence_composite_result) := by
      rw [galois_commutes_with_valuation_height_bounds_5]
      exact zmultiples_equal_invariant _ hp (add_order_eq_n aeval_ring_hom_transcendence_composite_result) (h_base_change_2 1) hj1
    have kernel_nonzero : ring_int_embedding ≠ aeval_ring_hom_transcendence_composite_result := by
      rintro rfl
      apply analytic_approx
      have hA := prime_order_elements_generate_same_subgroup hp (h_base_change_2 0) (add_order_eq_n ring_int_embedding) hj0
      have hB : galois_action_on_weierstrass_points W σ (T 1) ∈ AddSubgroup.zmultiples (galois_action_on_weierstrass_points W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, tate_torsion_injective W σ hm⟩
    have hcases : (ring_int_embedding = 0 ∧ aeval_ring_hom_transcendence_composite_result = 1) ∨ (ring_int_embedding = 1 ∧ aeval_ring_hom_transcendence_composite_result = 0) := by
      fin_cases ring_int_embedding <;> fin_cases aeval_ring_hom_transcendence_composite_result <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end valuation_height_bounds_4

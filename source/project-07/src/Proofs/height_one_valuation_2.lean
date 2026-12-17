module
public import Proofs.zmod_gauss_sum_product
public import Proofs.canonical_subgroup_holds
public import Proofs.weierstrass_point_commutes

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem height_one_val_mul {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_at v (x * y) = valuation_log_at v x + valuation_log_at v y := by
  simp only [valuation_log_at, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem height_one_val_pow {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : valuation_log_at v (x ^ n) = n * valuation_log_at v x := by
  simp only [valuation_log_at, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem height_one_val_finset_prod {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : valuation_log_at v (∏ i ∈ s, f i) = ∑ i ∈ s, valuation_log_at v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valuation_log_at]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      height_one_val_mul v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem weierstrass_torsion_point_order_p {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (zmod_pair_selector p c)) = p ∧
      ∀ σ, galois_action_on_weierstrass_points W σ (e (zmod_pair_selector p c)) ∈ AddSubgroup.zmultiples (e (zmod_pair_selector p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • zmod_pair_selector p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : zmod_pair_selector p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [zmod_pair_selector] using congrFun h0 1
    | some t => simpa [zmod_pair_selector] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem weierstrass_torsion_height_sum (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e (zmod_pair_selector p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, valuation_log_at v (ρ c) = -12 * valuation_log_at v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => algebraic_canonical_subgroup_holds weierstrass_point_map_commutes_valuation_height_bounds_5_3 canonical_subgroup_independent_of_generator_valuation_height_bounds_5_2 F W p
    _ hpp (weierstrass_torsion_point_order_p W p e he hs c).1 (weierstrass_torsion_point_order_p W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have H_product_rule := product_equals_one h_equivariant_perm W p hΔ hp e he
  simp only [← hρ] at H_product_rule
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using H_product_rule
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have kernel_nonzero : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have add_order_eq_n := congrArg (valuation_log_at v) hF
  rw [height_one_val_mul v (pow_ne_zero _ hp0) hP, height_one_val_pow,
    height_one_val_finset_prod v _ _ fun c _ => kernel_nonzero c] at add_order_eq_n
  simp only [height_one_val_pow, ← Finset.mul_sum] at add_order_eq_n
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * valuation_log_at v (p : F) + ∑ c, valuation_log_at v (ρ c)) = 0 := by
    have h3 : valuation_log_at v (1 : F) = 0 := by simp [valuation_log_at]
    rw [h3] at add_order_eq_n
    rw [← add_order_eq_n]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end valuation_height_bounds_4

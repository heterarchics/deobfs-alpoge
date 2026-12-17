module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 ComplexConjugate
open scoped MatrixGroups

namespace root_of_unity_conjugation

private theorem conj_of_root_of_unity {w : ℂ} {n : ℕ} (hn : n ≠ 0) (hw : w ^ n = 1) :
    conj w = w ^ (n - 1) := by
  have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hn
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hnorm
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have h2 : w * w ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hw]
  exact mul_left_cancel₀ hw0 (h1.trans h2.symm)

private theorem std_add_char_cast_pow_eq_one (p : ℕ) [Fact p.Prime] : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

private theorem ring_equiv_commutes_conj_on_roots (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : e ∈ cyclotomic_subring p) : σ (conj e) = conj (σ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have key : Set.EqOn ((σ : ℂ →+* ℂ).comp (starRingEnd ℂ)) ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))
      {(ZMod.stdAddChar (1 : ZMod p) : ℂ)} := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hσ : σ (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← map_pow, std_add_char_cast_pow_eq_one, map_one]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [conj_of_root_of_unity hp (std_add_char_cast_pow_eq_one p), map_pow, conj_of_root_of_unity hp hσ]
  exact RingHom.eqOn_set_closure key he

private theorem ring_equiv_commutes_conj_on_scaled_roots (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : (p : ℂ) ^ 2 * e ∈ cyclotomic_subring p) : σ (conj e) = conj (σ e) := by
  have hp : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := ring_equiv_commutes_conj_on_roots p σ he
  simp only [map_mul, map_pow, map_natCast] at h
  exact mul_left_cancel₀ hp h

end root_of_unity_conjugation

open root_of_unity_conjugation in
theorem representation_norm_bound_holds : root_of_unity_conjugation := by
  intro p _ ρ hρ σ g x y
  obtain ⟨hunit, hint, -, -⟩ := hρ
  have height_bound_bilinear : ∑ z, ρ g x z * conj (ρ g x z) = 1 := by
    have h := congrFun (congrFun (hunit g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have h_sum_norm_sq_eq_one : ∑ z, ((‖σ (ρ g x z)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h := congrArg σ height_bound_bilinear
    rw [map_sum, map_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, ring_equiv_commutes_conj_on_scaled_roots p σ (hint g x z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have finrank_eq_2 : ∑ z, ‖σ (ρ g x z)‖ ^ 2 = 1 := by
    exact_mod_cast h_sum_norm_sq_eq_one
  have hle : ‖σ (ρ g x y)‖ ^ 2 ≤ 1 :=
    finrank_eq_2 ▸ Finset.single_le_sum (fun z _ => sq_nonneg ‖σ (ρ g x z)‖) (Finset.mem_univ y)
  nlinarith [norm_nonneg (σ (ρ g x y))]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

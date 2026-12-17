module
public import Proofs.sl2z_modular_forms_2
public import Proofs.mv_power_series_eval

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private lemma nonzero_mod_p_implies_coprime {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    IsCoprime x p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact ((hp.irreducible.coprime_iff_not_dvd).mpr hx).symm

private lemma lift_to_coprime_representative {x : ℤ} (hx : IsCoprime x p) (y : ℤ) :
    ∃ y' : ℤ, (y' : ZMod p) = y ∧ IsCoprime x y' := by
  obtain ⟨u, v, h⟩ := hx
  refine ⟨y + (1 - y) * v * p, by simp, (1 - y) * u, 1, ?_⟩
  linear_combination (1 - y) * h

private lemma lift_pair_to_coprime_integers {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ZMod p) = x ∧ (y₀ : ZMod p) = y ∧ IsCoprime x₀ y₀ := by
  rcases h with hx | hy
  · obtain ⟨y₀, hy₀, co_intertwining⟩ := lift_to_coprime_representative
      (nonzero_mod_p_implies_coprime (p := p) (x := (x.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (y.val : ℤ)
    refine ⟨x.val, y₀, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, co_intertwining⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hy₀
  · obtain ⟨x₀, hx₀, co_intertwining⟩ := lift_to_coprime_representative
      (nonzero_mod_p_implies_coprime (p := p) (x := (y.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (x.val : ℤ)
    refine ⟨x₀, y.val, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], co_intertwining.symm⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hx₀

private lemma surject_sl2Z_to_sl2ZMod {M : mat2_zmod_p p} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  have height_bound_bilinear : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [det_fin_two, h.1, h.2] at hM
    simp at hM
  obtain ⟨c₀, d₀, hc, hd, co_intertwining⟩ := lift_pair_to_coprime_integers height_bound_bilinear
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show ![c₀, d₀] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from co_intertwining)
  have eval_sum_result : g₀.1 1 0 = c₀ := congrFun hg₀ 0
  have hd_one_one : g₀.1 1 1 = d₀ := congrFun hg₀ 1
  have hN : g₀.1 0 0 * g₀.1 1 1 - g₀.1 0 1 * g₀.1 1 0 = 1 := by
    have := g₀.2
    rwa [det_fin_two] at this
  rw [eval_sum_result, hd_one_one] at hN
  have hN' : ((g₀.1 0 0 : ℤ) : ZMod p) * M 1 1 - ((g₀.1 0 1 : ℤ) : ZMod p) * M 1 0 = 1 := by
    rw [← hc, ← hd]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hN
  rw [det_fin_two] at hM
  set x : ZMod p := M 0 1 * ((g₀.1 0 0 : ℤ) : ZMod p) - M 0 0 * ((g₀.1 0 1 : ℤ) : ZMod p) with hx
  let T : SL(2, ℤ) := ⟨!![1, (x.val : ℤ); 0, 1], by simp [det_fin_two]⟩
  refine ⟨T * g₀, ?_⟩
  rw [show (T * g₀).1 = T.1 * g₀.1 from rfl]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [T, eval_sum_result, hd_one_one, hc, hd, ZMod.intCast_cast, ZMod.cast_id']
  · linear_combination (-((g₀.1 0 0 : ℤ) : ZMod p)) * hM + M 0 0 * hN'
  · linear_combination (-((g₀.1 0 1 : ℤ) : ZMod p)) * hM + M 0 1 * hN'

private lemma adjugate_of_construction (a : ℤ) (b : ZMod p) (d : ℤ) :
    (matrix_entry_valuation_height_bounds_5 a b d : mat2_zmod_p p).adjugate = matrix_entry_valuation_height_bounds_5 d (-b) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5, adjugate_fin_two]

private lemma count_zero_identity (ψ : mat2_zmod_p p) :
    exponent_b 0 c ψ m₀ N₀ = 2 * p * N₀ - exponent_a c ψ m₀ N₀ - p * correction_exponent_valuation_height_bounds_5 c ψ m₀ := by
  simp only [exponent_b, exponent_a]
  ring

private lemma count_invariant_under_sl2_action
    (hL : ∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X)
    {M : mat2_zmod_p p} (hM : M.det = 1) : correction_exponent_valuation_height_bounds_5 c (M * ψ) m₀ = correction_exponent_valuation_height_bounds_5 c ψ m₀ := by
  simp only [correction_exponent_valuation_height_bounds_5]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hL ⟨M, hM⟩ 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using this

private lemma adjugate_eq_original (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    correction_exponent_valuation_height_bounds_5 c ψ.adjugate m₀ = correction_exponent_valuation_height_bounds_5 c ψ m₀ := by
  simp only [correction_exponent_valuation_height_bounds_5]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hA (-((p * k : ℕ) : ℤ) ^ 2) 0
  rwa [adjugate_zero] at this

private lemma invariant_under_adjugate_valuation_height_bounds_5_4 (ψ : mat2_zmod_p p) : level_factor ψ.adjugate = level_factor ψ := by
  simp [level_factor, adjugate_fin_two]

private lemma adjugate_relation (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    weighted_cocycle_sum 1 c ψ m₀ = weighted_cocycle_sum 0 c ψ.adjugate m₀ := by
  simp only [weighted_cocycle_sum, cocycle_eval, ite_true, ite_false,
    one_ne_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc ∑ b : ZMod p, (x : ℤ) * c ψ (-((y : ℤ) * x)) (matrix_entry_valuation_height_bounds_5 (y : ℤ) b (x : ℤ))
      = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (matrix_entry_valuation_height_bounds_5 (x : ℤ) (-b) (y : ℤ)) :=
        Finset.sum_congr rfl fun b _ => by rw [← adjugate_of_construction, hA, mul_comm (y : ℤ)]
    _ = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (matrix_entry_valuation_height_bounds_5 (x : ℤ) b (y : ℤ)) :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun b => rfl

private lemma adjugate_invariance_of_count (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    exponent_b 1 c ψ m₀ N₀ = exponent_b 0 c ψ.adjugate m₀ N₀ := by
  simp only [exponent_b]
  rw [adjugate_relation hA, invariant_under_adjugate_valuation_height_bounds_5_4, adjugate_eq_original hA]

theorem poincare_series_coefficient_conditions.count_independent_of_det_choice (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {ψ ψ' : mat2_zmod_p p} (hψ : ψ.det = t) (hψ' : ψ'.det = t) (k k' : Fin 2) :
    exponent_b k c ψ m₀ N₀ = exponent_b k' c ψ' m₀ N₀ := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, -⟩ := H.2.2 ψ hψ
  have hunit : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  have P0 : ∀ φ : mat2_zmod_p p, φ.det = t → exponent_b 0 c φ m₀ N₀ = exponent_b 0 c ψ m₀ N₀ := by
    intro φ hφ
    have hM : (φ * ψ⁻¹).det = 1 := by
      have h1 : (φ * ψ⁻¹).det * ψ.det = 1 * ψ.det := by
        rw [← det_mul, nonsing_inv_mul_cancel_right ψ φ hunit, hφ, hψ, one_mul]
      exact mul_right_cancel₀ (hψ ▸ ht) h1
    obtain ⟨g, hg⟩ := surject_sl2Z_to_sl2ZMod hM
    have hφ' : φ = g.1.map ((↑) : ℤ → ZMod p) * ψ := by
      rw [hg]
      exact (nonsing_inv_mul_cancel_right ψ φ hunit).symm
    rw [count_zero_identity, count_zero_identity, hφ', H.coefficient_invariance_main hF hp ht hψ g, hg,
      count_invariant_under_sl2_action hL hM]
  have P : ∀ (j : Fin 2) (φ : mat2_zmod_p p), φ.det = t →
      exponent_b j c φ m₀ N₀ = exponent_b 0 c ψ m₀ N₀ := by
    intro j φ hφ
    fin_cases j
    · exact P0 φ hφ
    · obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := H.2.2 φ hφ
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, adjugate_invariance_of_count hA]
      exact P0 _ (by simp [det_adjugate, hφ])
  rw [P k ψ hψ, P k' ψ' hψ']

end valuation_height_bounds_4

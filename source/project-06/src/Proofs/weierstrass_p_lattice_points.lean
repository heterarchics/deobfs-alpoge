module
public import Proofs.teichmuller_matrix_separation
public import Proofs.eisenstein_power_series_2
public import Proofs.modular_forms_sl2z
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem weierstrass_p_injective_mod_lattice_valuation_height_bounds_5_2 (L : PeriodPair) (z₁ z₂ : ℂ) (h₁ : z₁ ∉ L.lattice)
    (h₂ : z₂ ∉ L.lattice) (h : L.weierstrassP z₁ = L.weierstrassP z₂) :
    z₁ - z₂ ∈ L.lattice ∨ z₁ + z₂ ∈ L.lattice :=
  (weierstrass_p_main_result L).2 z₁ h₁ z₂ h₂ h

private lemma lattice_div_by_p (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma division_value_formula (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    lattice_point_from_zmod_pair p v τ = ((((v 0).val : ℤ) : ℂ) * (period_pair_from_tau τ).ω₁ +
      ((-((v 1).val : ℤ) : ℤ) : ℂ) * (period_pair_from_tau τ).ω₂) / p := by
  simp only [lattice_point_from_zmod_pair, period_pair_from_tau]
  push_cast
  ring

private lemma zmod_val_cast_id {p : ℕ} [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_pair_zero {p : ℕ} {v : Fin 2 → ZMod p} (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h₀, h₁]

theorem invariant_separates_vectors (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hab' : a ≠ -b) (τ : ℍ) : weierstrass_p_at_lattice_point p a τ ≠ weierstrass_p_at_lattice_point p b τ := by
  have : NeZero p := ⟨(prime_gt_one_props_instance p).ne_zero⟩
  set L := period_pair_from_tau τ
  have hnot : ∀ v : Fin 2 → ZMod p, v ≠ 0 → lattice_point_from_zmod_pair p v τ ∉ L.lattice := by
    intro v boolean_component_weight hmem
    rw [division_value_formula, lattice_div_by_p] at hmem
    simp only [Int.cast_neg, zmod_val_cast_id, neg_eq_zero] at hmem
    exact boolean_component_weight (zmod_pair_zero hmem.1 hmem.2)
  intro h
  rcases weierstrass_p_injective_mod_lattice_valuation_height_bounds_5_2 L _ _ (hnot a ha) (hnot b hb) h with hm | hm
  · have e : lattice_point_from_zmod_pair p a τ - lattice_point_from_zmod_pair p b τ =
        (((((a 0).val : ℤ) - (b 0).val : ℤ) : ℂ) * L.ω₁ +
          (((b 1).val - ((a 1).val : ℤ) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [division_value_formula, division_value_formula]; push_cast; ring
    rw [e, lattice_div_by_p] at hm
    simp only [Int.cast_sub, zmod_val_cast_id, sub_eq_zero] at hm
    exact hab (funext fun i ↦ by fin_cases i; exacts [hm.1, hm.2.symm])
  · have e : lattice_point_from_zmod_pair p a τ + lattice_point_from_zmod_pair p b τ =
        (((((a 0).val : ℤ) + (b 0).val : ℤ) : ℂ) * L.ω₁ +
          ((-(((a 1).val : ℤ) + (b 1).val) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [division_value_formula, division_value_formula]; push_cast; ring
    rw [e, lattice_div_by_p] at hm
    simp only [Int.cast_add, Int.cast_neg, zmod_val_cast_id, neg_eq_zero] at hm
    exact hab' (funext fun i ↦ by
      fin_cases i
      exacts [eq_neg_of_add_eq_zero_left hm.1, eq_neg_of_add_eq_zero_left hm.2])

end valuation_height_bounds_3.iterate_bound_arithmetic

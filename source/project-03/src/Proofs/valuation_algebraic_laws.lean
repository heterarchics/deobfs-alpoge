module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_algebraic_properties_2
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem valuation_zero_valuation_algebraic_properties_2 : valuation_log_val q (0 : K) = 0 := by
  simp [valuation_log_val]

theorem valuation_neg_brunn_minkowski_lattice (x : K) : valuation_log_val q (-x) = valuation_log_val q x := by
  simp [valuation_log_val, Valuation.map_neg]

theorem valuation_sub_symm (x y : K) : valuation_log_val q (x - y) = valuation_log_val q (y - x) := by
  rw [← neg_sub, valuation_neg_brunn_minkowski_lattice]

theorem valuation_mul_brunn_minkowski_lattice {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_val q (x * y) = valuation_log_val q x + valuation_log_val q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [valuation_log_val, map_mul, WithZero.log_mul hx' hy']
  ring

theorem valuation_inv_brunn_minkowski_lattice (x : K) : valuation_log_val q x⁻¹ = -valuation_log_val q x := by
  simp [valuation_log_val, map_inv₀, WithZero.log_inv]

theorem valuation_div_brunn_minkowski_lattice {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_val q (x / y) = valuation_log_val q x - valuation_log_val q y := by
  rw [div_eq_mul_inv, valuation_mul_brunn_minkowski_lattice q hx (inv_ne_zero hy), valuation_inv_brunn_minkowski_lattice]
  ring

theorem valuation_add_le_min_valuation_algebraic_properties_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuation_log_val q x) (valuation_log_val q y) ≤ valuation_log_val q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [valuation_log_val]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def valuation_add_subgroup_valuation_algebraic_properties_2 (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ valuation_log_val q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (valuation_add_le_min_valuation_algebraic_properties_2 q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [valuation_neg_brunn_minkowski_lattice]; exact hx)

theorem valuation_add_subgroup_mem_iff_valuation_algebraic_properties_2 {n : ℤ} {x : K} : x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q n ↔ x = 0 ∨ n ≤ valuation_log_val q x := Iff.rfl

theorem valuation_subgroup_antitone {n n' : ℤ} (h : n ≤ n') : valuation_add_subgroup_valuation_algebraic_properties_2 q n' ≤ valuation_add_subgroup_valuation_algebraic_properties_2 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem valuation_subgroup_mul_shift {n : ℤ} {x c : K} (hx : x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q n) (hc : c ≠ 0) :
    x * c ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n + valuation_log_val q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [valuation_mul_brunn_minkowski_lattice q hx0 hc]; omega)

theorem neighborhood_as_coset {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : reduce_element P n x q = {y | y - x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n q)} := by
  ext y
  simp [reduce_element, hq, valuation_add_subgroup_mem_iff_valuation_algebraic_properties_2, sub_eq_zero]

theorem neighborhood_eq_iff {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : reduce_element P n x q = reduce_element P n y q ↔ x - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n q) := by
  rw [neighborhood_as_coset q n x hq, neighborhood_as_coset q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem valuation_ratio_bound_valuation_algebraic_properties_2 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ valuation_log_val q (c₁ - c₀)) : k - valuation_log_val q c₀ ≤ valuation_log_val q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, valuation_div_brunn_minkowski_lattice q hsub h₀]
  omega

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_algebraic_properties_2

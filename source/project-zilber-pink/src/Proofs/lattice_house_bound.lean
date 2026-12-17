module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace additive_combinatorics_sieve

open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

noncomputable def lattice_rounding_map (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w => (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open scoped Classical in
noncomputable def bounded_lattice_finset (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w => if w.IsReal then Finset.Icc (-(N : ℤ)) N ×ˢ {0}
    else Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem house_bound_iff_embedding_bound {α : K} {r : ℝ} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

theorem same_floor_implies_close_additive_combinatorics_sieve {s a b : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) :
    |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have h5 : |a / s - b / s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h5

theorem same_lattice_point_bounds_house {s : ℝ} (hs : 0 < s) {α β : K}
    (h : lattice_rounding_map s α = lattice_rounding_map s β) : house (α - β) ≤ 2 * s := by
  rw [house_bound_iff_embedding_bound (by linarith)]
  intro φ
  have hw := congrFun h (InfinitePlace.mk φ)
  simp only [lattice_rounding_map, Prod.mk.injEq] at hw
  have hasFDeriv_re_of_hasDerivAt := same_floor_implies_close_additive_combinatorics_sieve hs hw.1
  have hasFDeriv_im_of_hasDerivAt := same_floor_implies_close_additive_combinatorics_sieve hs hw.2
  have key : ‖φ (α - β)‖ = ‖(InfinitePlace.mk φ).embedding (α - β)‖ := by
    rcases InfinitePlace.embedding_mk_eq φ with h' | h'
    · rw [h']
    · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  rw [key, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem bounded_house_in_lattice_finset {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    lattice_rounding_map s α ∈ bounded_lattice_finset ⌈R / s⌉₊ := by
  classical
  have hR : 0 ≤ R := (house_nonneg α).trans hα
  have hN : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hbound : ∀ t : ℝ, |t| ≤ R →
      ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) (⌈R / s⌉₊ : ℤ) := by
    intro t ht
    rw [abs_le] at ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ hs]
      nlinarith [div_mul_cancel₀ R hs.ne']
    · have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 : t / s ≤ R / s := div_le_div_of_nonneg_right ht.2 hs.le
      exact_mod_cast h1.trans (h2.trans hN)
  simp only [bounded_lattice_finset, Fintype.mem_piFinset]
  intro w
  have hb : ‖w.embedding α‖ ≤ R := (house_bound_iff_embedding_bound hR).1 hα _
  have hasFDeriv_re_of_hasDerivAt : |(w.embedding α).re| ≤ R := (Complex.abs_re_le_norm _).trans hb
  have hasFDeriv_im_of_hasDerivAt : |(w.embedding α).im| ≤ R := (Complex.abs_im_le_norm _).trans hb
  split_ifs with hw
  · rw [Finset.mem_product]
    refine ⟨hbound _ hasFDeriv_re_of_hasDerivAt, ?_⟩
    have h0 : (w.embedding α).im = 0 := by
      rw [← (isReal_iff.1 hw).coe_embedding_apply]
      exact Complex.ofReal_im _
    simp [lattice_rounding_map, h0]
  · rw [Finset.mem_product]
    exact ⟨hbound _ hasFDeriv_re_of_hasDerivAt, hbound _ hasFDeriv_im_of_hasDerivAt⟩

theorem lattice_finset_cardinality (N : ℕ) : (bounded_lattice_finset (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [bounded_lattice_finset, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [apply_ite Finset.card, Finset.card_product, hI, Finset.card_singleton, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp only [← not_isReal_iff_isComplex]

end additive_combinatorics_sieve

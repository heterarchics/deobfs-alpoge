import Proofs.adic_valuation_chain

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_integralize_2
open coefficient_bundle

def map_data {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem hahn_series_map_ring_hom_apply_hahn_series_integralize {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) :
    map_data ρ x = x.map ρ := rfl

theorem laurent_map_coeff_apply {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) (n : ℤ) :
    (map_data ρ x).coeff n = ρ (x.coeff n) := rfl

variable {L : Type} [Field L] (O : ValuationSubring L)

open Classical in
def hahn_series_integralize (y : L⸨X⸩) : O⸨X⸩ where
  coeff n := if h : y.coeff n ∈ O then ⟨y.coeff n, h⟩ else 0
  isPWO_support' := y.isPWO_support.mono (by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    simp [h0]
    rfl)

theorem hahn_series_integralize_coeff_in_O {y : L⸨X⸩} {n : ℤ} (h : y.coeff n ∈ O) : (hahn_series_integralize O y).coeff n = ⟨y.coeff n, h⟩ := by
  simp [hahn_series_integralize, h]

theorem hahn_series_integralize_roundtrip {y : L⸨X⸩} (h : ∀ n, y.coeff n ∈ O) : map_data O.subtype (hahn_series_integralize O y) = y := by
  ext n
  rw [laurent_map_coeff_apply, hahn_series_integralize_coeff_in_O O (h n)]
  rfl

theorem hahn_series_map_subtype_injective : Function.Injective (map_data O.subtype) := by
  intro x y hxy
  ext n
  have := congrArg (fun w : L⸨X⸩ => w.coeff n) hxy
  simp only [laurent_map_coeff_apply] at this
  exact this

theorem hahn_series_map_subtype_range {y : L⸨X⸩} : y ∈ (map_data O.subtype).range ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro ⟨w, rfl⟩ n
    rw [laurent_map_coeff_apply]
    exact (w.coeff n).2
  · intro h
    exact ⟨hahn_series_integralize O y, hahn_series_integralize_roundtrip O h⟩

theorem injective_add_monoid_hom_tsum {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (hφ : Function.Injective φ) (f : ℕ → M) : φ (∑ᶠ i, f i) = ∑ᶠ i, φ (f i) := by
  by_cases hf : (Function.support f).Finite
  · exact φ.map_finsum hf
  · have hs : Function.support (fun i => φ (f i)) = Function.support f :=
      Function.support_comp_eq φ (fun {x} => ⟨fun h => hφ (h.trans φ.map_zero.symm), fun h => h ▸ φ.map_zero⟩) f
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), φ.map_zero]

theorem integralize_preserves_ring_membership (cells : pair_with_step_bound) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (h_key_input : ∀ n, y.coeff n ∈ O) : hahn_series_integralize O y ∈ D.ring := by
  have interleaved_element_construction := cells.height_with_iff.ring_span_char
  have hDL : (D.map O.subtype).good_hypotheses := ((interleaved_element_construction O g D hD).2.2.2.2.2.1 L O.subtype).1
  have h2 := ((interleaved_element_construction L g (D.map O.subtype) hDL).1 y).mp hy
  refine ((interleaved_element_construction O g D hD).1 (hahn_series_integralize O y)).mpr (hahn_series_map_subtype_injective O ?_)
  rw [hahn_series_integralize_roundtrip O h_key_input]
  rw [show (map_data O.subtype) (∑ᶠ l : ℕ, (hahn_series_integralize O y).coeff (-(l : ℤ)) • D.f l) =
      ∑ᶠ l : ℕ, map_data O.subtype ((hahn_series_integralize O y).coeff (-(l : ℤ)) • D.f l) from
    injective_add_monoid_hom_tsum (map_data O.subtype).toAddMonoidHom (hahn_series_map_subtype_injective O) _]
  conv_lhs => rw [h2]
  congr 1
  ext1 l
  ext n
  simp only [laurent_map_coeff_apply, HahnSeries.coeff_smul,
    smul_eq_mul, map_mul, hahn_series_integralize_coeff_in_O O (h_key_input _)]
  rfl

theorem valuation_bound_z_pow_a_minus_y_pow_b {a b : ℕ} {y z : L⸨X⸩} {F : MvPolynomial (Fin 2) L}
    (h_key_input : ∀ n, y.coeff n ∈ O) (h_xj_in_o : ∀ n, z.coeff n ∈ O) (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F)
    (h_j_bound_5 : ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1) (n : ℤ) :
    O.valuation ((z ^ a - y ^ b).coeff n) < 1 := by
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have h_option_equiv_eq : z ^ a - y ^ b = -MvPolynomial.aeval ![y, z] G := by
    rw [hG, map_add, map_sub, hF.1, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    ring
  have h_continuous_on_4 : ∀ d, O.valuation (G.coeff d) < 1 := by
    intro d
    by_cases hd : d ∈ G.support
    · have hw := hF.2 d hd
      have h1 : d ≠ Finsupp.single 1 a := by
        rintro rfl; simp at hw
      have h0 : d ≠ Finsupp.single 0 b := by
        rintro rfl; simp [mul_comm] at hw
      have : G.coeff d = F.coeff d := by
        simp [hG, MvPolynomial.coeff_X_pow, Ne.symm h1, Ne.symm h0]
      rw [this]; exact h_j_bound_5 d h1 h0
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]; exact zero_lt_one
  have hP : ∀ d : Fin 2 →₀ ℕ, ∀ n, (∏ i : Fin 2, (![y, z] i) ^ d i).coeff n ∈ O := by
    intro d
    rw [← hahn_series_map_subtype_range]
    refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
    fin_cases i
    · exact (hahn_series_map_subtype_range O).mpr h_key_input
    · exact (hahn_series_map_subtype_range O).mpr h_xj_in_o
  rw [h_option_equiv_eq, HahnSeries.coeff_neg, Valuation.map_neg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    HahnSeries.coeff_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    Valuation.map_mul]
  calc O.valuation (G.coeff d) * O.valuation ((∏ i : Fin 2, (![y, z] i) ^ d i).coeff n)
      ≤ O.valuation (G.coeff d) * 1 :=
        mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hP d n))
    _ < 1 := by rw [mul_one]; exact h_continuous_on_4 d

theorem residue_field_nat_nonzero {g : ℕ} (hs : IsUnit (small g : O)) (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4 * g + 1) :
    (n : ResidueField O) ≠ 0 := by
  have hdvd : n ∣ small g := Nat.dvd_factorial hn (by
    calc n ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _)
  have hu : IsUnit (n : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
  have := hu.map (residue O)
  rw [map_natCast] at this
  exact this.ne_zero

theorem lift_to_residue_field_solution (cells : pair_with_step_bound) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) (Y : ℕ → L⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ leading_term_at_k j (Y j))
    (h_coeff_in_o : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O)
    (F : ℕ → MvPolynomial (Fin 2) L)
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∃ Z : ℕ → (ResidueField O)⸨X⸩,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Z j ∈ (D.map (residue O)).ring ∧ leading_term_at_k j (Z j)) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g), Z (j + 1) ^ j = Z j ^ (j + 1) := by
  have interleaved_element_construction := cells.height_with_iff.ring_span_char
  refine ⟨fun j => map_data (residue O) (hahn_series_integralize O (Y j)), fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · exact ((interleaved_element_construction O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 _ (integralize_preserves_ring_membership O cells D hD (hY j hj).1 (h_coeff_in_o j hj))
  · obtain ⟨h1, h0⟩ := (hY j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [laurent_map_coeff_apply, hahn_series_integralize_coeff_in_O O (h_coeff_in_o j hj _)]
      have : (⟨(Y j).coeff (-(j : ℤ)), h_coeff_in_o j hj _⟩ : O) = 1 := Subtype.ext h1
      rw [this, map_one]
    · rw [laurent_map_coeff_apply, hahn_series_integralize_coeff_in_O O (h_coeff_in_o j hj _)]
      have : (⟨(Y j).coeff n, h_coeff_in_o j hj _⟩ : O) = 0 := Subtype.ext (h0 n hn)
      rw [this, map_zero]
  · have witness_exists_2 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    obtain ⟨hrel, -, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hF j hj
    have frame_derivative_formula := valuation_bound_z_pow_a_minus_y_pow_b O (h_coeff_in_o j witness_exists_2) (h_coeff_in_o _ hj1) hrel aeval_homogeneous_scaling_span_integrality_transcendence
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    ext n
    rw [laurent_map_coeff_apply, HahnSeries.coeff_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have he : map_data O.subtype (hahn_series_integralize O (Y (j + 1)) ^ j - hahn_series_integralize O (Y j) ^ (j + 1)) =
        Y (j + 1) ^ j - Y j ^ (j + 1) := by
      rw [map_sub, map_pow, map_pow, hahn_series_integralize_roundtrip O (h_coeff_in_o j witness_exists_2), hahn_series_integralize_roundtrip O (h_coeff_in_o _ hj1)]
    have := frame_derivative_formula n
    rw [← he, laurent_map_coeff_apply] at this
    exact this

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_integralize_2

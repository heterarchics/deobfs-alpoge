module
public import Proofs.torsion_bound_weierstrass
public import Proofs.place_sum_height_formula
public import Proofs.valuation_properties

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_of_naturals_bounded (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

private theorem nat_valuation_lt_one_implies_mem {w : HeightOneSpectrum (𝓞 L)} {n : ℕ}
    (hw : w.valuation L (n : L) < 1) : (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap] at hw
  exact (w.intValuation_lt_one_iff_mem _).1 hw

theorem valuation_zero_for_coprime_prime {w : HeightOneSpectrum (𝓞 L)} {l n : ℕ} (hl : l.Prime)
    (hw : w.valuation L (l : L) < 1) (hn : ¬ l ∣ n) : valuation_log_at w (n : L) = 0 := by
  have h_log_height_8 := nat_valuation_lt_one_implies_mem hw
  have norm_sq_bound_2 : (n : 𝓞 L) ∉ w.asIdeal := by
    intro norm_sq_bound_2
    obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn)
    have h1 : (a : 𝓞 L) * (l : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L) hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact add_mem (Ideal.mul_mem_left _ _ h_log_height_8) (Ideal.mul_mem_left _ _ norm_sq_bound_2)
  exact number_field_height_valuation_bounds.valuation_of_divisor w norm_sq_bound_2 (dvd_pow_self n one_ne_zero)

theorem valuation_positive_for_integral_prime {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l ≠ 0)
    (hw : w.valuation L (l : L) < 1) :
    0 < valuation_log_at w (l : L) := by
  have h := number_field_height_valuation_bounds.valuation_of_nat_ge_one w hl (nat_valuation_lt_one_implies_mem hw)
  exact lt_of_lt_of_le one_pos h

private theorem unique_integral_prime_at_height_one {w : HeightOneSpectrum (𝓞 L)} {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : w.valuation L (l : L) < 1) (h' : w.valuation L (l' : L) < 1) :
    l = l' := by
  by_contra kernel_nonzero
  have h0 := valuation_zero_for_coprime_prime hl h
    (fun hd => kernel_nonzero ((Nat.prime_dvd_prime_iff_eq hl hl').1 hd))
  have hpos := valuation_positive_for_integral_prime hl'.ne_zero h'
  omega

private theorem sum_valuation_times_log_norm_j_invariant_torsion {l : ℕ} (hl : l ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), (valuation_log_at w (l : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ L * log l := by
  rw [(height_decomposition_main_result L (l : L)).2.1 (Nat.cast_ne_zero.2 hl)]
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]

theorem finite_places_trivial_outside_finset (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 L))) (r : HeightOneSpectrum (𝓞 L) → ℕ),
      (∀ w ∈ T, r w ∈ P ∧ w.valuation L (r w : L) < 1) ∧
      ∑ w ∈ T, (valuation_log_at w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank ℚ L * ∑ l ∈ P, log l := by
  have hfin : ∀ l : ℕ, (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
      valuation_log_at w (l : L)).Finite := fun l => (height_decomposition_main_result L (l : L)).1
  set S : ℕ → Finset (HeightOneSpectrum (𝓞 L)) := fun l => (hfin l).toFinset with h_s_def_3
  have hS : ∀ l ∈ P, ∀ w, w ∈ S l ↔ w.valuation L (l : L) < 1 := by
    intro l hl w
    have hx : (l : L) ≠ 0 := Nat.cast_ne_zero.2 (hP l hl).ne_zero
    simp only [h_s_def_3, Set.Finite.mem_toFinset, Function.mem_support]
    rw [show valuation_log_at w (l : L) = number_field_height_valuation_bounds.valuation_log_at w (l : L) from rfl,
      number_field_height_valuation_bounds.valuation_nonzero_iff_number_field_height_valuation_bounds w hx]
    exact ⟨fun h => lt_of_le_of_ne (valuation_of_naturals_bounded w l) h, ne_of_lt⟩
  set r : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w => if h : ∃ l ∈ P, w ∈ S l then h.choose else 0 with h_def_3
  have hr : ∀ l ∈ P, ∀ w ∈ S l, r w = l := by
    intro l hl w hw
    have h : ∃ l ∈ P, w ∈ S l := ⟨l, hl, hw⟩
    simp only [h_def_3, h, ↓reduceDIte]
    obtain ⟨next_witness, imag_lower_bound⟩ := h.choose_spec
    exact unique_integral_prime_at_height_one (hP _ next_witness) (hP l hl) ((hS _ next_witness w).1 imag_lower_bound) ((hS l hl w).1 hw)
  have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
    intro l hl l' hl' kernel_nonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact kernel_nonzero ((hr l hl w h1).symm.trans (hr l' hl' w h2))
  refine ⟨P.biUnion S, r, ?_, ?_⟩
  · intro w hw
    obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.1 hw
    rw [hr l hl w hwl]
    exact ⟨hl, (hS l hl w).1 hwl⟩
  · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [hr l hl w hw],
      ← sum_valuation_times_log_norm_j_invariant_torsion (L := L) (hP l hl).ne_zero]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.mem_coe, h_s_def_3, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hw (by rw [h0]; simp)

theorem finite_ring_hom_number_field (F : Type) [Field F] [NumberField F] : Finite (F →+* L) :=
  inferInstance

theorem card_ring_hom_le_finrank (F : Type) [Field F] [NumberField F] : Nat.card (F →+* L) ≤ finrank ℚ F := by
  rw [Nat.card_congr (RingHom.equivRatAlgHom F L)]
  have h := cardinalMk_algHom ℚ F L
  rw [Module.finrank_linearMap_self, ← Nat.cast_card] at h
  exact_mod_cast h

end valuation_height_bounds_4.entropy_structure

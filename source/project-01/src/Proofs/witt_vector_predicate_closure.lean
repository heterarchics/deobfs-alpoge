import Proofs.witt_vector_filtration_6
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V

namespace witt_vector_predicate_closure
open abelian_variety_data

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem predicate_monotone_real_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℝ} {a : WittVector p S} (h : derivation_in_unit_ball p K n x c a)
    (hc : c ≤ c') : derivation_in_unit_ball p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem predicate_monotone_nat_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a : WittVector p S} (h : derivation_in_unit_ball p K n x c a)
    (hc : c ≤ c') : derivation_in_unit_ball p K n x c' a :=
  predicate_monotone_real_bound hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem predicate_holds_at_zero_witt_vector_predicate_closure (c : ℝ) : derivation_in_unit_ball p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem predicate_holds_integer_coe (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (m : ℤ) : derivation_in_unit_ball p K n x c (m : WittVector p S) :=
  predicate_monotone_real_bound hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem predicate_closed_under_addition_witt_vector_predicate_closure (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a b : WittVector p S} (ha : derivation_in_unit_ball p K n x c a)
    (hb : derivation_in_unit_ball p K n x c b) : derivation_in_unit_ball p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem predicate_closed_under_negation_witt_vector_predicate_closure (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : derivation_in_unit_ball p K n x c a) :
    derivation_in_unit_ball p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem predicate_multiplicative_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a b : WittVector p S} (ha : derivation_in_unit_ball p K n x c a)
    (hb : derivation_in_unit_ball p K n x c' b) : derivation_in_unit_ball p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem predicate_closed_under_finset_sum (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, derivation_in_unit_ball p K n x c (f i)) : derivation_in_unit_ball p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (derivation_in_unit_ball p K n x c) (fun _ _ => predicate_closed_under_addition_witt_vector_predicate_closure hL) (predicate_holds_at_zero_witt_vector_predicate_closure _) h

private theorem predicate_power_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : derivation_in_unit_ball p K n x c a) (m : ℕ) :
    derivation_in_unit_ball p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using predicate_holds_integer_coe hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact predicate_multiplicative_bound hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_verschiebung_coeff (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem zero_const_coeff_power_is_verschiebung [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0) (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end witt_vector_predicate_closure

open witt_vector_predicate_closure in
theorem inverse_bound_scaling (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ} {u a : WittVector p S}
    (hu : abelian_variety_data.derivation_in_unit_ball p K n x c u) (ha : a.coeff 0 ∈ abelian_variety_data.witt_filter_submodule p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : abelian_variety_data.derivation_in_unit_ball p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have moller_character_formula : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua, WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := zero_const_coeff_power_is_verschiebung moller_character_formula (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left, witt_verschiebung_coeff _ _ hj]
  have h_tendsto_11 : abelian_variety_data.derivation_in_unit_ball p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact Submodule.zero_mem _
  have hds : abelian_variety_data.derivation_in_unit_ball p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := predicate_holds_integer_coe hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact predicate_closed_under_addition_witt_vector_predicate_closure hL h1 (predicate_closed_under_negation_witt_vector_predicate_closure hL (predicate_multiplicative_bound hL hu h_tendsto_11))
  have hsum : abelian_variety_data.derivation_in_unit_ball p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    predicate_closed_under_finset_sum hL _ _ fun i hi => predicate_monotone_nat_bound hL (predicate_power_bound hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact predicate_monotone_nat_bound hL (predicate_multiplicative_bound hL h_tendsto_11 hsum) hle j hj

end bounded_height_framework_2.witt_vector_valuation_filtration

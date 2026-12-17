module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

namespace span_reduction_implication

theorem sum_bounded_by_bound_plus_cardinality (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, log_house (y i) ≤ B) : log_house (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, negation_vector, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have bound_add_diophantine_approximation_bounds_7 := ((f_is_additive F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (log_house (y a)) (log_house (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem homogeneous_decomposition_main {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem element_divides_integer_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end span_reduction_implication

open span_reduction_implication in
theorem main_results_bundle : span_reduction_implication := by
  intro f_is_additive residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H l_nonneg h_divisor_exists h_extra_10 l_le_l_plus_kq hxH hx
  have hD1 : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have hH : 1 ≤ H := hD1.trans h_divisor_exists
  obtain ⟨a, b, hab⟩ := homogeneous_decomposition_main hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 l_nonneg
  obtain ⟨c, hc⟩ := element_divides_integer_norm L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have valuation_compat_2 : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have ring_equiv_mul_div_identity : negation_vector (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((f_is_additive F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left h_extra_10 moller_character_formula)
  have hCD : C * discr_log_bound_height_bound_monomial_system F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left h_divisor_exists valuation_compat_2)
  have hr' : ∀ f, log_house (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have log_height_bound : ∀ f ∈ Finset.univ, log_house (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((f_is_additive F).2 (r f) (L f)).1
    have := hr' f
    have := l_le_l_plus_kq f
    nlinarith
  have hS := sum_bounded_by_bound_plus_cardinality f_is_additive Finset.univ (fun f => r f * L f) (by nlinarith) log_height_bound
  rw [Finset.card_univ] at hS
  have hneg := ((f_is_additive F).2 (∑ f, r f * L f) 0).2.2.1
  have bound_add_diophantine_approximation_bounds_7 := ((f_is_additive F).2 x (-∑ f, r f * L f)).2.1
  have log_height_division_bound := ((f_is_additive F).2 μ L₀).2.2.2.2.1 l_nonneg
  have l0_ne_zero_2 := ((f_is_additive F).2 L₀ 0).2.2.2.1
  rw [hd] at log_height_division_bound
  rw [hμ] at log_height_division_bound
  have hmax : max (log_house x) (log_house (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have tower_degree_lower_bound : ((d : ℝ) - 1) * log_house L₀ ≤ d * H := by nlinarith
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds

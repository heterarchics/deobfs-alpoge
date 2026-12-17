module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open NumberField Module Ideal IsDedekindDomain
open NumberField.FinitePlace (maximalIdeal)

namespace prime_part_ideals

variable {F : Type} [Field F] [NumberField F]

def prime_part_ideal (D : Ideal (𝓞 F)) (w : FinitePlace F) : Ideal (𝓞 F) :=
  (maximalIdeal w).asIdeal ^ multiplicity (maximalIdeal w).asIdeal D

theorem prime_part_ideals_coprime {D : Ideal (𝓞 F)} {w w' : FinitePlace F} (h : w ≠ w') :
    IsCoprime (prime_part_ideal D w) (prime_part_ideal D w') := by
  refine IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  refine Ideal.IsMaximal.coprime_of_ne (maximalIdeal w).isMaximal (maximalIdeal w').isMaximal ?_
  intro he
  exact h ((FinitePlace.maximalIdeal_inj w w').mp (HeightOneSpectrum.ext he))

theorem prime_part_coprime_to_unit_ideal {D I : Ideal (𝓞 F)} {w : FinitePlace F} (h : ∃ x ∈ I, w (x : F) = 1) :
    IsCoprime (prime_part_ideal D w) I := by
  obtain ⟨x, hxI, hx⟩ := h
  refine IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  have hxP : x ∉ (maximalIdeal w).asIdeal := by
    rw [← FinitePlace.norm_eq_one_iff_notMem F]
    simpa using hx
  refine (maximalIdeal w).isMaximal.1.2 _ (lt_of_le_of_ne le_sup_left fun he => hxP ?_)
  exact he ▸ Ideal.mem_sup_right hxI

theorem product_prime_parts_divides_principal {I : Ideal (𝓞 F)} {u : 𝓞 F} (hu : u ∈ I) (t : Finset (FinitePlace F))
    (ht : ∀ w ∈ t, ∃ x ∈ I, w (x : F) = 1) :
    (∏ w ∈ t, prime_part_ideal (span {u}) w) * I ∣ span {u} := by
  refine IsCoprime.mul_dvd (IsCoprime.prod_left fun w hw => prime_part_coprime_to_unit_ideal (ht w hw)) ?_ ?_
  · exact Finset.prod_dvd_of_coprime (fun w _ w' _ h => prime_part_ideals_coprime h)
      fun w _ => pow_multiplicity_dvd _ _
  · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hu)

theorem log_abs_norm_prime_part {u : 𝓞 F} (hu : u ≠ 0) (w : FinitePlace F) :
    -Real.log (w (u : F)) = Real.log (Ideal.absNorm (prime_part_ideal (span {u}) w)) := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hu
  rw [prime_part_ideal, map_pow, Nat.cast_pow, eq_inv_of_mul_eq_one_right h, Real.log_inv]

end prime_part_ideals

open prime_part_ideals in
theorem prime_part_bundle_result : prime_part_ideals := by
  intro F _ _ I u hu hu0 S hS
  classical
  have hfin : (S ∩ Function.mulSupport fun w : FinitePlace F => w (u : F)).Finite :=
    Set.Finite.inter_of_right (FinitePlace.hasFiniteMulSupport_int hu0) S
  have hsum : ∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) =
      ∑ w ∈ hfin.toFinset, Real.log (w (u : F)) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext w
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset, Function.mem_support, Function.mem_mulSupport]
    exact ⟨fun h => ⟨⟨h.1, fun h1 => h.2 (by rw [h1, Real.log_one])⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have ht : ∀ w ∈ hfin.toFinset, ∃ x ∈ I, w (x : F) = 1 := fun w hw =>
    hS w (hfin.mem_toFinset.mp hw).1
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (product_prime_parts_divides_principal hu _ ht))
  rw [map_mul, map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hN : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
  have hpos : 0 < (Algebra.norm ℤ u).natAbs := Int.natAbs_pos.mpr hN
  have hle := Nat.le_of_dvd hpos hdvd
  have hA := Nat.pos_of_dvd_of_pos ((dvd_mul_right _ _).trans hdvd) hpos
  have hI := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans hdvd) hpos
  have ring_equiv_mul_div_identity : bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ u) = Real.log ((Algebra.norm ℤ u).natAbs : ℝ) := by
    rw [bounded_height_framework_2.iterate_F_R, max_eq_right (by exact_mod_cast Int.one_le_abs hN), Nat.cast_natAbs, Int.cast_abs]
  rw [hsum, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun w _ => log_abs_norm_prime_part hu0 w, ring_equiv_mul_div_identity,
    ← Real.log_prod fun w hw => ?_, ← Real.log_div (by positivity) (by positivity)]
  · refine Real.log_le_log (by exact_mod_cast hA) ?_
    rw [le_div_iff₀ (by exact_mod_cast hI)]
    exact_mod_cast hle
  · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hA.ne' w hw)

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds

import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace main_theorem_4

open bounded_height_framework.derivation_valuation_complex

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [valuation_int_part, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem residue_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp [valuation_int_part]; rfl
  | succ n ih =>
    rw [pow_succ, second_component_multiplicative (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem v_order_le_from_w_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (rank_subset_le : log_cubed_bound x = 0) (hensel_lift_result : log_cubed_bound y = 0)
    (h : x ≤ y) : valuation_int_part y ≤ valuation_int_part x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at rank_subset_le hensel_lift_result
  simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem commutes_with_ring_hom_quartic_invariant_polynomials {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (quartic_invariant u) = quartic_invariant (f ∘ u) := by
  simp [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, map_ofNat]

end main_theorem_4

theorem main_theorem_4 : complex_power_sum_condition := by
  intro h_extension_3 image_subset_x L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, kernel_nonzero_3, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => kernel_nonzero_3 i (by simp [h]; omega)
  have key := h_extension_3 L (fun i => a i ^ N) hC hg hsum kernel_nonzero_3 hoff ?_ ?_
  · obtain ⟨j, hj⟩ := image_subset_x _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, main_theorem_4.commutes_with_ring_hom_quartic_invariant_polynomials]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v boolean_component_weight _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have cons_le_sum_pairs : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := main_theorem_4.v_order_le_from_w_le (by rw [map_pow]; exact pow_ne_zero _ (cons_le_sum_pairs i))
      (by rw [map_pow]; exact pow_ne_zero _ (cons_le_sum_pairs m)) (boolean_component_weight.1 _) (boolean_component_weight.1 _) hle
    rw [map_pow, map_pow, main_theorem_4.residue_pow (cons_le_sum_pairs i), main_theorem_4.residue_pow (cons_le_sum_pairs m)] at h1
    have he : to_fin_conversion v (fun i => a i ^ N) i =
        N * (derivation_valuation_complex.valuation_int_part (v (a i)) - derivation_valuation_complex.valuation_int_part (v (a m))) := by
      show derivation_valuation_complex.valuation_int_part (v (a i ^ N)) - derivation_valuation_complex.valuation_int_part (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, main_theorem_4.residue_pow (cons_le_sum_pairs i), main_theorem_4.residue_pow (cons_le_sum_pairs m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ derivation_valuation_complex.valuation_int_part (v (a i)) - derivation_valuation_complex.valuation_int_part (v (a m)) := by nlinarith
    show to_fin_conversion v (fun i => a i ^ N) i = 0 ∨ 7 ≤ to_fin_conversion v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end bounded_height_framework.quartic_invariant_dependence_conjectures

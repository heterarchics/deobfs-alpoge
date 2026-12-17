module

public import Proofs.power_values_separable_poly
public import Proofs.resultant_translation_invariance
public import Mathlib.NumberTheory.MahlerMeasure

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem exists_nonvanishing_shifted_eval {f : ℤ[X]} (hf : f ≠ 0) (L : ℕ) :
    ∃ b ≤ f.natDegree, ∀ i < L, f.eval ((b * L + i : ℕ) : ℤ) ≠ 0 := by
  classical
  set Z := (Finset.range ((f.natDegree + 1) * L)).filter fun n : ℕ => f.eval (n : ℤ) = 0
  have morphism_evaluation_at_points : Z.card ≤ f.natDegree := by
    refine (Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) (t := f.roots.toFinset)
      (fun n hn => ?_) fun m _ n _ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' f))
    · simp only [Z, Finset.mem_coe, Finset.mem_filter] at hn
      simp [hf, hn.2]
    · exact Nat.cast_injective h
  have hcard : (Z.image (· / L)).card < (Finset.range (f.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans morphism_evaluation_at_points)
  obtain ⟨b, hb, h_in_span_2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hb
  refine ⟨b, Nat.lt_succ_iff.mp hb, fun i hi h0 => h_in_span_2 (Finset.mem_image.mpr
    ⟨b * L + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0⟩, ?_⟩)⟩
  · calc b * L + i < (b + 1) * L := by rw [add_mul, one_mul]; omega
      _ ≤ (f.natDegree + 1) * L := Nat.mul_le_mul_right _ hb
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

private theorem taylor_preserves_primitivity {g : ℤ[X]} (hg : g.IsPrimitive) (a : ℤ) :
    (taylor a g).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hg ⊢
  intro d hd
  refine hg d ?_
  simpa [taylor_taylor] using map_dvd (taylorAlgHom (-a)) hd

private theorem root_bound_by_mahler_measure {q : ℂ[X]} (hlc : 1 ≤ ‖q.leadingCoeff‖) {w : ℂ}
    (hw : q.IsRoot w) : ‖w‖ ≤ q.mahlerMeasure := by
  have hq : q ≠ 0 := by
    rintro rfl
    norm_num at hlc
  calc ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
    _ ≤ (q.roots.map fun a => max 1 ‖a‖).prod :=
      Multiset.mem_le_prod_of_one_le (fun a => le_max_left 1 ‖a‖) ((mem_roots hq).mpr hw)
    _ ≤ q.mahlerMeasure := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc

private theorem lift_growth_inequality_algebraic_height_bounds_2_2 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    (r + 1) * (3 * G r + 1) ≤ G' r := by
  have h := hL.1
  have h₁ : r + 1 ≤ G^[1] r := h.lower_tail_sup r
  have hB : G r ≤ G^[1] r := le_rfl
  have h₃ : 3 ≤ G^[2] r := le_trans (by norm_num) (h.thousand_le_double_iterate r)
  have h₄ : 3 * G r ≤ G^[3] r := h.entropy_subadditive h₃ (h.up hB (by norm_num))
  have h₅ : 3 * G r + 1 ≤ G^[4] r :=
    h.c_plus_8_le_C h₄ (h.up (le_trans (by norm_num) (h.thousand_le_double_iterate r)) (by norm_num))
  exact hL.le (h.entropy_subadditive (h.up h₁ (by norm_num)) h₅) (by norm_num)

theorem lift_mahler_implies_nonvanishing : implication_chain_4_algebraic_height_bounds_2 := by
  intro G G' hL hM r p c hp moller_column_decomposition hdr hdisc hc h_basis_ext h_defect_zero
  set B := G r
  set L := 3 * B + 1
  have hlen := lift_growth_inequality_algebraic_height_bounds_2_2 hL r
  obtain ⟨b, hb, h_claim⟩ := exists_nonvanishing_shifted_eval hp.ne_zero L
  have commutator_in_r : b ≤ r := hb.trans hdr
  have key (j : ℕ) (hj : j ≤ 2 * B + 1) (z : ℂ) (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
      ‖z - ((b * L + j : ℕ) : ℂ)‖ ≤ B := by
    set q := taylor ((b * L + j : ℕ) : ℤ) p
    have h_fourth_component_3 : q.discr = p.discr := by
      simp only [q, taylor_apply]
      exact discriminant_translation_invariant_valuation_height_bounds_5_4 p _
    have hq : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B := by
      refine hM r q c (taylor_preserves_primitivity hp _) (by rwa [natDegree_taylor])
        (by rwa [h_fourth_component_3]) hc h_basis_ext fun i hi => ?_
      have heval : q.eval (i : ℤ) = p.eval ((b * L + (j + i) : ℕ) : ℤ) := by
        rw [taylor_eval]
        push_cast
        ring_nf
      have hlt : b * L + (j + i) < G' r :=
        calc b * L + (j + i) < (b + 1) * L := by rw [add_mul, one_mul]; omega
          _ ≤ (r + 1) * L := Nat.mul_le_mul_right _ (by omega)
          _ ≤ G' r := hlen
      have kernel_nonzero := h_claim (j + i) (by omega)
      rw [leadingCoeff_taylor, h_fourth_component_3, heval]
      exact ⟨kernel_nonzero, (h_defect_zero _ hlt).resolve_left kernel_nonzero⟩
    refine le_trans (root_bound_by_mahler_measure ?_ ?_) hq
    · rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast,
        Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (taylor_preserves_primitivity hp _).ne_zero)
    · rw [IsRoot.def, map_taylor, taylor_eval, eq_intCast, Int.cast_natCast, sub_add_cancel]
      exact hz
  have total_coeff_degree : 0 < (p.map (Int.castRingHom ℂ)).degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_pos_iff_degree_pos.mp moller_column_decomposition
  obtain ⟨z, hz⟩ := Complex.exists_root total_coeff_degree
  have h₀ := key 0 (by omega) z hz
  have h₁ := key (2 * B + 1) le_rfl z hz
  have hdist : ((2 * B + 1 : ℕ) : ℂ) = (z - ((b * L + 0 : ℕ) : ℂ)) -
      (z - ((b * L + (2 * B + 1) : ℕ) : ℂ)) := by
    push_cast
    ring
  have h₂ : ((2 * B + 1 : ℕ) : ℝ) ≤ B + B := by
    rw [← Complex.norm_natCast, hdist]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  push_cast at h₂
  linarith

end valuation_height_bounds_4.algebraic_height_bounds

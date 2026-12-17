module
public import Proofs.vojta_height_conjectures
public import Proofs.resultant_height_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def poly_bounded_coeffs (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def poly_cleared_bounded (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ poly_bounded_coeffs (Polynomial.C (m : ℚ) * P) e H

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem poly_bounded_coeffs.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : poly_bounded_coeffs P e H) (he : e ≤ e') (hH : H ≤ H') :
    poly_bounded_coeffs P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem poly_cleared_bounded.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : poly_cleared_bounded P e H) (he : e ≤ e') (hH : H ≤ H') :
    poly_cleared_bounded P e' H' := by
  obtain ⟨m, hm0, h_log_height_bound_7, hz⟩ := h
  exact ⟨m, hm0, h_log_height_bound_7.trans hH, hz.mono he hH⟩

theorem poly_bounded_coeffs.poly_bounded_implies_cleared {P : ℚ[X]} {e H : ℕ} (h : poly_bounded_coeffs P e H) (hH : 1 ≤ H) : poly_cleared_bounded P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem int_poly_map_bounded (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    poly_bounded_coeffs (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem number_field_bound_mono_delta {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : height_bound_property_valuation_height_bounds_5_3 F δ B) : height_bound_property_valuation_height_bounds_5_3 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ normalized_varying_places_height y + B := by
    by_contra hneg
    have : (1 + δ) * (normalized_varying_places_height y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [height_nonneg_height_reduction_main_theorem y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem poly_approx_bound_mono_C {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : vojta_inequality_for_field F f ε C) : vojta_inequality_for_field F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem poly_approx_bound_mono_epsilon {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : vojta_inequality_for_field F f ε C) : vojta_inequality_for_field F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (height_nonneg_height_reduction_main_theorem x)).trans (h x hx)

theorem separable_degree_bound {f : ℚ[X]} (hf : f.Separable) :
    nonrational_root_count f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_set_eq_singleton : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [h_set_eq_singleton, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [nonrational_root_count, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (h_set_eq_singleton ▸ Finset.finite_toSet _)

theorem poly_cleared_bounded.poly_cleared_bounded_valuation {P : ℚ[X]} {e H : ℕ} (h : poly_cleared_bounded P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, h_log_height_bound_7, total_coeff_degree, hcoeff⟩ := h
  refine ⟨m, hm0, h_log_height_bound_7, fun F _ _ x v hm hx => ?_⟩
  have hvm : v.valuation F (m : F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint : aeval x (Polynomial.C (m : ℚ) * P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint

end valuation_height_bounds_4

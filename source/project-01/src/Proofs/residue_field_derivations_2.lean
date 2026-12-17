module
public import Proofs.residue_field_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem valuation_trunc_eq_zero_iff_strict_lt (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    residue_map_dual_number_valuation v x hx = 0 ↔ v x < 1 := by
  rw [residue_map_dual_number_valuation, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra dual_algebraic_closure_Q F] {g : ℕ}

theorem kaehler_differential_update_preserves_condition (h_witness_97 : dual_kaehler_jacobian_transcendence) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : matrix_submodule_retraction v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D dual_algebraic_closure_Q F u = ∑ j, a j • KaehlerDifferential.D dual_algebraic_closure_Q F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : matrix_submodule_retraction v (Function.update T i u) := by
  classical
  have a_i_ne_zero : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have h_alg_closure_result := h_witness_97 dual_algebraic_closure_Q F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent dual_algebraic_closure_Q (Function.update T i u) := by
      rw [(h_alg_closure_result (Function.update T i u)).2.1]
      have height_bound_bilinear : ∀ j, KaehlerDifferential.D dual_algebraic_closure_Q F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D dual_algebraic_closure_Q F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(h_alg_closure_result T).1 1 _ _ height_bound_bilinear, one_mul]
      have det_bound_divisibility : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [det_bound_divisibility]
      have h1 : eval_2 dual_algebraic_closure_Q (1 : F) T ≠ 0 := (h_alg_closure_result T).2.1.1 hT.basis.1
      have e : eval_2 dual_algebraic_closure_Q (a i) T = a i • eval_2 dual_algebraic_closure_Q 1 T := by simp [eval_2, smul_smul]
      rw [e]
      exact smul_ne_zero a_i_ne_zero h1
    exact ((h_alg_closure_result T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, bilinear_form_action_on_basis⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have main_hypothesis_chain_two_unconditional : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using main_hypothesis_chain_two_unconditional
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' main_hypothesis_chain_two_unconditional (ha j)
    · have h_update_col : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D dual_algebraic_closure_Q F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D dual_algebraic_closure_Q F (T j)) i
            ((b i / a i) • KaehlerDifferential.D dual_algebraic_closure_Q F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => h_update_col j, Finset.sum_update_of_mem (Finset.mem_univ i), bilinear_form_action_on_basis, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ a_i_ne_zero, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem main_result_dual_derivations_frobenius (hA : derivation_kernel) (hB : residue_subalgebra) (hC : dual_derivations_exist_on_residue_field_residue_field_derivations_2) : dual_implication_a := by
  intro h_witness_97 h_intro_15 F _ _ s v g T u hT hu house_pow_le_pow_house
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, kaehler_differential_update_preserves_condition h_witness_97 hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, h_d_in_adjoin, hDf⟩ := hC h_witness_97 F s v g T hT.frame hT.place
  have h_selector_def : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : dual_algebraic_closure_Q)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : short_element_data v) = 0 := by
    have e : ((s.p : ℕ) : short_element_data v) = residue_map_dual_number_valuation v (s.p : F) h_selector_def.le := by
      rw [residue_map_dual_number_valuation, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, valuation_trunc_eq_zero_iff_strict_lt]
    exact h_selector_def
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (short_element_data v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (short_element_data v) s.p g (fun i => residue_map_dual_number_valuation v (T i) (hT.frame.mem i)) D h_d_in_adjoin
    (hB h_intro_15 F s v g T hT) (residue_map_dual_number_valuation v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((valuation_trunc_eq_zero_iff_strict_lt v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : residue_map_dual_number_valuation v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [residue_map_dual_number_valuation, hs, map_sub, map_pow, hy, residue_map_dual_number_valuation, sub_self]
  exact absurd ((valuation_trunc_eq_zero_iff_strict_lt v _ h1).1 e) (not_lt.2 (house_pow_le_pow_house t))

end bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations

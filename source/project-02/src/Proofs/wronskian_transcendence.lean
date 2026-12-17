import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_theorem_66

open bounded_height_framework.V.extended_scheme_height_properties

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem cast_succ_2 {n k : ℕ} (hn : has_transcendence_basis L K n) (s : Fin k → K) (hs : AlgebraicIndependent L s) :
    ∃ (z : Fin n → K) (f : Fin k → Fin n), IsTranscendenceBasis L z ∧ Function.Injective f ∧
      ∀ i, z (f i) = s i := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨T, h_mul_le_19, hT⟩ := exists_isTranscendenceBasis_superset (R := L) (A := K)
    (s := Set.range s) hs.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (hb.cardinalMk_eq hT)
  refine ⟨fun i => (e i : K), fun i => e.symm ⟨s i, h_mul_le_19 ⟨i, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact (isTranscendenceBasis_equiv e).2 hT
  · intro i j h
    have h' := congrArg (fun w => ((e w : T) : K)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact hs.injective h'
  · intro i
    simp

theorem wronskian_cons_identity {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (hD : ∀ a i, D a (z i) = if a = i then 1 else 0) (i : Fin n) (J : Fin p → Fin n)
    (left_kernel_of_one_minus_eps : ∀ k, J k ≠ i) (y : Fin p → K) :
    reindexed_matrix_det (D ∘ Fin.cons i J) (Fin.cons (z i) y : Fin (p + 1) → K) = reindexed_matrix_det (D ∘ J) y := by
  unfold reindexed_matrix_det
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hD, left_kernel_of_one_minus_eps,
    ite_true, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

variable [CharZero L]

theorem eval_neg_coeff_zero (wedge_well_defined : wedge_well_defined_property) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (h : submodule_2 L c y = 0) (D : Fin p → Derivation L K K) : ∑ a, c a * reindexed_matrix_det D (y a) = 0 := by
  have h' := ((wedge_well_defined L K p).2 t 0 c y Fin.elim0 (fun a => Fin.elim0 a)).1
    (by rw [h]; simp [submodule_2]) D
  simpa using h'

end main_theorem_66

theorem main_theorem_66 : decompose_prop_main_implication := by
  intro trdeg wedge_well_defined dual L K _ _ _ _ p t c y hX
  obtain ⟨n, hn⟩ := trdeg L K hX
  have key : ∀ {k : ℕ} (s : Fin k → K) (z : Fin n → K) (f : Fin k → Fin n)
      (D : Fin n → Derivation L K K), lattice_pairing_integer_def D z → (∀ i, z (f i) = s i) →
      (∀ i, submodule_2 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) →
      ∀ (J : Fin p → Fin n) i, (∀ k, J k ≠ f i) → ∑ a, c a * reindexed_matrix_det (D ∘ J) (y a) = 0 := by
    intro k s z f D hD hzs hs J i left_kernel_of_one_minus_eps
    have h := main_theorem_66.eval_neg_coeff_zero wedge_well_defined _ _ (hs i) (D ∘ Fin.cons (f i) J)
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hzs i, main_theorem_66.wronskian_cons_identity D z hD.1 (f i) J left_kernel_of_one_minus_eps]
  refine ⟨fun s hs hω => ?_, fun s hs hω => ?_⟩
  · obtain ⟨z, f, hz, hf, hzs⟩ := main_theorem_66.cast_succ_2 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    refine ⟨∑ a, c a * reindexed_matrix_det (D ∘ f) (y a), ?_⟩
    have hr : (∑ a, c a * reindexed_matrix_det (D ∘ f) (y a)) • bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge L p s =
        submodule_2 L (fun _ : Fin 1 => ∑ a, c a * reindexed_matrix_det (D ∘ f) (y a)) (fun _ => s) := by
      simp [submodule_2]
    rw [hr]
    refine ((wedge_well_defined L K p).2 t 1 c y _ _).2 n D z hD fun J left_kernel_of_one_minus_eps => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hc : ∃ i, ∀ k, J k ≠ f i
    · obtain ⟨i, hi⟩ := hc
      have hm : reindexed_matrix_det (D ∘ J) s = 0 := Matrix.det_eq_zero_of_column_eq_zero i fun k => by
        simp [← hzs i, hD.1, hi k]
      rw [key s z f D hD hzs hω J i hi, hm, mul_zero]
    · push Not at hc
      choose σ hσ using hc
      have hσi : Function.Injective σ := fun i j h => hf (by rw [← hσ i, ← hσ j, h])
      let e : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
      have dg_deg_bot_eq : ∀ w : Fin p → K,
          reindexed_matrix_det (D ∘ f) w = ((Equiv.Perm.sign e : ℤ) : K) * reindexed_matrix_det (D ∘ J) w := by
        intro w
        unfold reindexed_matrix_det
        rw [← Matrix.det_permute]
        congr 1
        ext k l
        simp [e, hσ]
      have hsq : ((Equiv.Perm.sign e : ℤ) : K) * ((Equiv.Perm.sign e : ℤ) : K) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      have h_fin_family : ∀ w : Fin p → K,
          reindexed_matrix_det (D ∘ J) w = ((Equiv.Perm.sign e : ℤ) : K) * reindexed_matrix_det (D ∘ f) w := by
        intro w
        rw [dg_deg_bot_eq, ← mul_assoc, hsq, one_mul]
      have house_one_le_one_house_function_and_theta_polynomials : reindexed_matrix_det (D ∘ f) s = 1 := by
        have : (Matrix.of fun k l => (D ∘ f) k (s l)) = 1 := by
          ext k l
          simp [Matrix.one_apply, ← hzs, hD.1, hf.eq_iff]
        unfold reindexed_matrix_det
        rw [this, Matrix.det_one]
      simp only [h_fin_family, house_one_le_one_house_function_and_theta_polynomials]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · obtain ⟨z, f, hz, hf, hzs⟩ := main_theorem_66.cast_succ_2 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    have h0 : (0 : ⋀[K]^p Ω[K⁄L]) = submodule_2 L (Fin.elim0 : Fin 0 → K) (fun a => Fin.elim0 a) := by
      simp [submodule_2]
    rw [h0]
    refine ((wedge_well_defined L K p).2 t 0 c y _ _).2 n D z hD fun J left_kernel_of_one_minus_eps => ?_
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, J k ≠ f i := by
      by_contra h
      push Not at h
      choose g hg using h
      have hg' : Function.Injective g := fun i j e => hf (by rw [← hg i, ← hg j, e])
      simpa using Fintype.card_le_of_injective g hg'
    rw [key s z f D hD hzs hω J i hi]
    simp

end bounded_height_framework.schanuel_main

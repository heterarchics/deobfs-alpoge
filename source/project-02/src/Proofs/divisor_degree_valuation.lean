import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_bound_single_extension (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    {A : divisor_data k F} {P : valuation_subring_data_reduced_basis_valuation k F} {f : F} (hf : f ∈ bounded_element_submodule k (A + Finsupp.single P 1)) :
    P.upper_tail_sup 0 (f * P.frame_K_of_other_place ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · exact Or.inl (by simp [rational_in_zmultiples_implies_zero])
  have ht := P.valuation_uniformizer_is_nonzero hP
  right
  rw [hM k F P _ _ rational_in_zmultiples_implies_zero (zpow_ne_zero _ ht), P.valuation_int_pow_scales hM ht, P.valuation_uniformizer_val hP]
  rcases h with h | h
  · exact absurd h rational_in_zmultiples_implies_zero
  · linarith

private theorem valuation_bound_implies_membership_reduced_basis_valuation_3 (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    {A : divisor_data k F} {P : valuation_subring_data_reduced_basis_valuation k F} {f : F} (hf : f ∈ bounded_element_submodule k (A + Finsupp.single P 1))
    (house_one_le_one_house_function_and_theta_polynomials : P.upper_tail_sup 1 (f * P.frame_K_of_other_place ^ (A P + 1))) : f ∈ bounded_element_submodule k A := by
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · rw [rational_in_zmultiples_implies_zero]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.valuation_uniformizer_is_nonzero hP
    right
    rcases house_one_le_one_house_function_and_theta_polynomials with h | h
    · exact absurd h (mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ rational_in_zmultiples_implies_zero (zpow_ne_zero _ ht), Q.valuation_int_pow_scales hM ht, Q.valuation_uniformizer_val hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem rank_one_extension_decomposition (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) (A : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ g : F, bounded_element_submodule k (A + Finsupp.single P 1) ≤ bounded_element_submodule k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ bounded_element_submodule k (A + Finsupp.single P 1), g ∉ bounded_element_submodule k A
  · obtain ⟨g, g_in_closure, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.frame_K_of_other_place ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply valuation_bound_implies_membership_reduced_basis_valuation_3 hI hM hP g_in_closure
      simpa [h0] using P.val_residue_exists hV (valuation_bound_single_extension hI hM hP g_in_closure)
    set c := P.val (f * P.frame_K_of_other_place ^ (A P + 1)) / P.val (g * P.frame_K_of_other_place ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ bounded_element_submodule k A := by
      apply valuation_bound_implies_membership_reduced_basis_valuation_3 hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c g_in_closure))
      have hcb : c * P.val (g * P.frame_K_of_other_place ^ (A P + 1)) = P.val (f * P.frame_K_of_other_place ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.frame_K_of_other_place ^ (A P + 1) =
          (f * P.frame_K_of_other_place ^ (A P + 1) - algebraMap k F (P.val (f * P.frame_K_of_other_place ^ (A P + 1)))) -
            algebraMap k F c * (g * P.frame_K_of_other_place ^ (A P + 1) -
              algebraMap k F (P.val (g * P.frame_K_of_other_place ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.val_sub_valuation_algebraic_properties_3 hM hA (P.val_residue_exists hV (valuation_bound_single_extension hI hM hP hf)) ?_
      have h := P.field_valuation_mul hM (P.zero_algebraMap hC c) (P.val_residue_exists hV (valuation_bound_single_extension hI hM hP g_in_closure))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem rank_one_extension_finite_dimensional_bound (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) (A : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F)
    [FiniteDimensional k (bounded_element_submodule k A)] :
    FiniteDimensional k (bounded_element_submodule k (A + Finsupp.single P 1)) ∧
      Module.finrank k (bounded_element_submodule k (A + Finsupp.single P 1)) ≤ Module.finrank k (bounded_element_submodule k A) + 1 := by
  obtain ⟨g, hg⟩ := rank_one_extension_decomposition hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have h_deformation : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (bounded_element_submodule k (A + Finsupp.single P 1))
      ≤ Module.finrank k (bounded_element_submodule k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (bounded_element_submodule k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (bounded_element_submodule k A) + 1 := by omega

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem degree_nonneg_reduced_basis_valuation {D : divisor_data k F} (hD : 0 ≤ D) : 0 ≤ D.degree_2 := by
  unfold divisor_data.degree_2 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem nonneg_divisor_zero_implies_zero {D : divisor_data k F} (hD : 0 ≤ D)
    (total_coeff_degree : D.degree_2 = 0) : D = 0 := by
  unfold divisor_data.degree_2 Finsupp.sum at total_coeff_degree
  have house_zero_eq_zero_house_function_and_theta_polynomials := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp total_coeff_degree
  ext P
  by_cases hP : P ∈ D.support
  · simpa using house_zero_eq_zero_house_function_and_theta_polynomials P hP
  · simpa using hP

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem degree_single_point (P : valuation_subring_data_reduced_basis_valuation k F) :
    divisor_data.degree_2 (Finsupp.single P (1 : ℤ) : divisor_data k F) = 1 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_single_index rfl]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem divisor_difference_nonneg {A B : divisor_data k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem dimension_bound_by_divisor_degree (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) (n : ℕ) :
    ∀ A B : divisor_data k F, A ≤ B → (B - A).degree_2 = n → FiniteDimensional k (bounded_element_submodule k A) →
      FiniteDimensional k (bounded_element_submodule k B) ∧
        (Module.finrank k (bounded_element_submodule k B) : ℤ) ≤ Module.finrank k (bounded_element_submodule k A) + n := by
  induction n with
  | zero =>
    intro A B hAB total_coeff_degree hfin
    have hBA : B - A = 0 :=
      nonneg_divisor_zero_implies_zero (divisor_difference_nonneg hAB) (by simpa using total_coeff_degree)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB total_coeff_degree hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra kernel_nonzero
      simp only [not_exists, not_lt] at kernel_nonzero
      exact hBA (le_antisymm (Finsupp.le_def.mpr kernel_nonzero) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have h_deriv_degree_le : (B - (A + Finsupp.single P 1)).degree_2 = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, divisor_data.degree_sub, total_coeff_degree, degree_single_point]
      push_cast
      ring
    obtain ⟨h_frobenius, hrank⟩ := rank_one_extension_finite_dimensional_bound hI hM hA hC hP hV A P
    obtain ⟨h_dedekind_finite, h_inductive_result_4⟩ := ih _ B hnext h_deriv_degree_le h_frobenius
    exact ⟨h_dedekind_finite, by push_cast; omega⟩

theorem eight_hypotheses_to_conjunction_main : eight_hypotheses_imply_finite_dimensional_and_rank_inequality := by
  intro hI hM hA hC hypothesis_h hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
      (A B : divisor_data k F), A ≤ B → FiniteDimensional k (bounded_element_submodule k A) →
        FiniteDimensional k (bounded_element_submodule k B) ∧
          (Module.finrank k (bounded_element_submodule k B) : ℤ) ≤ Module.finrank k (bounded_element_submodule k A) + (B - A).degree_2 := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).degree_2 := degree_nonneg_reduced_basis_valuation (divisor_difference_nonneg hAB)
    have h := dimension_bound_by_divisor_degree hI hM hA hC hP hV (B - A).degree_2.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : valuation_ring_finite_dimensional := by
    intro k F _ _ _ _ E
    let D : divisor_data k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have h_one_le_pow_5 : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : bounded_element_submodule k (0 : divisor_data k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (bounded_element_submodule k (0 : divisor_data k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (frame_rank_monotone hI h_one_le_pow_5)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end bounded_height_framework.reduced_basis_valuation

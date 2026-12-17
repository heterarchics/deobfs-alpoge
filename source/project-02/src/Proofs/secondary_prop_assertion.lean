import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem secondary_result_placeholder_assertion : prop_i_valuation_subring_separation_implication := by
  intro standard dedekind_val_props_2 parts nonempty_extension_existence_valuation_ideal_multiplicative_properties degree_plus_one_le_val_plus_bound k K _ _ _ _ h_identity_fixes_period h_le_hi Q hQ h_degree_6
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact h_degree_6 (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have h_subalgebra_incl : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have h_valuation_filtration : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((nonempty_extension_existence_valuation_ideal_multiplicative_properties k K h_identity_fixes_period).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K h_identity_fixes_period u⁻¹ h_valuation_filtration
  set t : K := u⁻¹ with ht
  set A := convex_closure k t with hA
  set B := convex_closure k t⁻¹ with hB
  have h_aeval_eq_15 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr h_subalgebra_incl
  have h_periodic_affine := hcov.1
  have h_closure_3 : IsDedekindDomain A.toSubring := h_periodic_affine.is_dedekind_domain_2
  have h_intro_44 : IsFractionRing A.toSubring K := h_periodic_affine.fraction
  have evaluate_at_onepoint : FiniteDimensional k (H A B) := (degree_plus_one_le_val_plus_bound k K h_identity_fixes_period h_le_hi t h_valuation_filtration).1
  have h_cubic_bound_3 : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring h_closure_3 h_intro_44 {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact h_aeval_eq_15)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW h_w_bound_2 => ?_⟩
    exact hf2 W (by simpa using hW) h_w_bound_2
  choose f lin_indep h_orthogonal_6 using h_cubic_bound_3
  have valuation_over_k : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (dedekind_val_props_2 K A.toSubring h_closure_3 h_intro_44).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases subgroup_le : W = Q
    · subst subgroup_le
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem h_subalgebra_incl _) (lin_indep j)) W.one_mem
    · have h_local_bound_7 : t ∈ W := (hsub W (valuation_over_k W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem h_local_bound_7 _) (h_orthogonal_6 j W subgroup_le hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have not_indep_x : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have h_succ_le_pow_two : a ∈ A := ha
  have h_bounded_height_3n : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro h_b_ne_zero_2
    have h_s_q_le_eta : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (h_aeval_eq_15 h_succ_le_pow_two) h_b_ne_zero_2
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (lin_indep i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem h_s_q_le_eta hdiff
      simpa using this
    have kernel_nonzero : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' kernel_nonzero with hm
    have h_eq_bound : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem kernel_nonzero
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have log_height_bound : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have cons_le_sum_pairs : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have hasFDeriv_im_of_hasDerivAt : i ≠ m := by simpa using hi
        rw [log_height_bound m h_eq_bound]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ cons_le_sum_pairs)
        · rw [log_height_bound i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => hasFDeriv_im_of_hasDerivAt (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [log_height_bound m h_eq_bound] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' h_second_intro
    rcases hcov.2.2 Q' h_second_intro with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (h_second_intro _) (h_orthogonal_6 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' h_succ_le_pow_two)
    · exact hB' h_bounded_height_3n

end bounded_height_framework.smooth_proper_integral_curve

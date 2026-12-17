import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

open Equiv

variable {d : ℕ}

private lemma mul_aut_unique_from_perm {π : Perm (Fin d)} {φ φ' : MulAut (involution_group d)} (h : good_element_condition_growth_sequence_moments π φ) (h' : good_element_condition_growth_sequence_moments π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma identity_perm_satisfies_relation : good_element_condition_growth_sequence_moments (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [involution_of_finset, product_eval]

private lemma swap_order_preservation_root_continuation_monodromy {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (kernel_nonzero : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem order_prop_7_main_result : order_prop_7_order_weight_and_properties_2 := by
  intro intro_var_3 indep_composed h_ae_linear d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (involution_group d), good_element_condition_growth_sequence_moments π φ ∧ (∀ g, involution_weight (φ g) = involution_weight g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding) := by
    refine h_ae_linear d _ ⟨1, identity_perm_satisfies_relation, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, h_tendsto_5, h_witt_coeff⟩
      obtain ⟨φ, hφ⟩ := (intro_var_3 d a b).1 hab
      refine ⟨φ * ψ, ((intro_var_3 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, indep_composed d a b φ hφ, h_tendsto_5]
      · have h_val_lt_one_9 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine swap_order_preservation_root_continuation_monodromy hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, h_witt_coeff P h_val_lt_one_9, ((intro_var_3 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift linear_indep_scaling lift_exists using hex
  refine ⟨lift, ?_, linear_indep_scaling, lift_exists⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, order_reversing_compatible π π' → ∀ ψ, good_element_condition_growth_sequence_moments π ψ → good_element_condition_growth_sequence_moments (π' * π) (lift π' * ψ) := by
    refine h_ae_linear d (fun π' => ∀ π, order_reversing_compatible π π' → ∀ ψ, good_element_condition_growth_sequence_moments π ψ → good_element_condition_growth_sequence_moments (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [mul_aut_unique_from_perm (hlift 1) identity_perm_satisfies_relation]
      simpa using hψ
    · rintro π' a b hab hlt IH π bound_add_diophantine_approximation_bounds_7 ψ hψ
      obtain ⟨φ, hφ⟩ := (intro_var_3 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        mul_aut_unique_from_perm (hlift _) (((intro_var_3 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have additive : order_reversing_compatible π π' := fun p q hpq hinv => by
        refine swap_order_preservation_root_continuation_monodromy hab (by simpa [Perm.mul_apply] using bound_add_diophantine_approximation_bounds_7 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := bound_add_diophantine_approximation_bounds_7 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((intro_var_3 d a b).2 φ hφ).2 _ _ hlt' (IH π additive ψ hψ)
  intro π π' h
  exact mul_aut_unique_from_perm (hlift _) (key π' π h (lift π) (hlift π))

end bounded_height_framework.height_bound_conjectures_2.Order

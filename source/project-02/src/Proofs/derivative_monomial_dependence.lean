import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem derivative_linear_in_second_arg (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.basis_enum z i (∑ j, c j • r j) = ∑ j, c j * P.basis_enum z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.uniformizer_embedding_laurent_2 k F P z hz
  have key : ∀ f, P.basis_enum z i f = (φ f).coeff i := by
    intro f
    have support_is_pwo : (Function.support fun i => P.basis_enum z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.to_fin_conversion f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [valuation_subring_data_reduced_basis_valuation.basis_enum, not_le.mp h])
    simp only [hφ f, valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, support_is_pwo, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem active_vertex_implies_monomial_dependence_valuation_residue_field_approximation : linear_dependence_implication := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (valuation_subring_data_reduced_basis_valuation k F), ∀ x, x ∈ T ↔ C x ∧ x.to_fin_conversion u ≠ 0 :=
    ⟨_, fun x => (valuation_finitely_supported hC C hu).mem_toFinset⟩
  have add_order_eq_n : ∀ x, C x → 0 ≤ x.to_fin_conversion u := fun x hx => (x.iff_le_valuation hu).1 (hint x hx).1
  have h_factorization_11 : ∑ x ∈ T, (x.to_fin_conversion u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.to_fin_conversion u = n :=
      (tsum_finite_support_eq_finset_sum C (fun x => x.to_fin_conversion u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.to_fin_conversion u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (add_order_eq_n x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.to_fin_conversion u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.basis_enum p.1.1.frame_K_of_other_place (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, h_alg_map_in_e, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.upper_tail_sup 0 (∑ j, c j • r j) := x.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases h_prod_ne_zero : x ∈ T
  · have hz := x.valuation_uniformizer_val hC.h_val_surjective
    have h_deg : ∀ i : ℕ, i < (x.to_fin_conversion u).toNat → x.basis_enum x.frame_K_of_other_place i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨h_prod_ne_zero, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp h_alg_map_in_e]
        rfl
      rw [derivative_linear_in_second_arg hC x hz]
      exact h
    have hgn : 0 ≤ x.to_fin_conversion (∑ j, c j • r j) := (x.iff_le_valuation hg).1 hg0
    have hle : x.to_fin_conversion u ≤ x.to_fin_conversion (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.coeff_nonvanishing k F x x.frame_K_of_other_place _ hz hg).2
      have h := h_deg (x.to_fin_conversion (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hg hu]
    omega
  · have h0 : x.to_fin_conversion u = 0 := by
      by_contra h
      exact h_prod_ne_zero ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hg0 (x.integral_inv_of_unit_residue hC hu h0)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

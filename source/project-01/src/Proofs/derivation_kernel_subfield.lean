module
public import Proofs.residue_field_derivations

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations
open Polynomial

namespace derivation_kernel

variable {κ : Type} [Field κ]

def derivation_kernel_subfield_derivation_kernel (D : Derivation ℤ κ κ) : Subfield κ where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq, Derivation.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq]
  zero_mem' := D.map_zero
  neg_mem' {a} ha := by simp_all [Set.mem_setOf_eq]
  inv_mem' x hx := by simp_all [Set.mem_setOf_eq, Derivation.leibniz_inv]

theorem derivation_commutes_with_aeval (D : Derivation ℤ κ κ) (K : Subfield κ) (hK : ∀ a ∈ K, D a = 0) (z : κ) (q : K[X]) :
    D (aeval z q) = aeval z (derivative q) * D z := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr, add_mul]
  | monomial n a =>
    have ha : D (algebraMap K κ a) = 0 := hK _ a.2
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, ha, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

end derivation_kernel

open derivation_kernel in
public theorem dual_pth_power_condition_holds : derivation_kernel := by
  intro κ _ p _ _ g t D hD hgen x hx
  set divisibility_constraints_full : Set κ := Set.range fun y : κ => y ^ p
  have hp : p.Prime := Fact.out
  have h_divisibility_zero : ∀ j, ∀ z ∈ divisibility_constraints_full, D j z = 0 := by
    rintro j _ ⟨y, rfl⟩
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have key : ∀ s : Finset (Fin g), ∀ z ∈ Subfield.closure (divisibility_constraints_full ∪ t '' s), (∀ k ∈ s, D k z = 0) →
      ∃ y, y ^ p = z := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro z hz _
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hz
      have hle : Subfield.closure divisibility_constraints_full ≤ (frobenius κ p).fieldRange :=
        Subfield.closure_le.2 (by rintro _ ⟨y, rfl⟩; exact ⟨y, by rw [frobenius_def]⟩)
      obtain ⟨y, hy⟩ := hle hz
      exact ⟨y, by rw [← hy, frobenius_def]⟩
    · intro j s hj ih z hz null_space_span_bound_bounded_integral_element
      set K := Subfield.closure (divisibility_constraints_full ∪ t '' s)
      have h_d_zero : ∀ a ∈ K, D j a = 0 := by
        have hle : K ≤ derivation_kernel_subfield_derivation_kernel (D j) := Subfield.closure_le.2 (by
          rintro _ (h | ⟨k, hk, rfl⟩)
          · exact h_divisibility_zero j _ h
          · show D j (t k) = 0
            rw [hD, if_neg (by rintro rfl; exact hj (Finset.mem_coe.1 hk))])
        exact fun a ha => hle ha
      have weighted_sum_bound_sieve_approximation_implications : t j ∉ K := fun h => by simpa [hD] using h_d_zero _ h
      have h_tj_pow_mem : t j ^ p ∈ K := Subfield.subset_closure (Or.inl ⟨t j, rfl⟩)
      set a : K := ⟨t j ^ p, h_tj_pow_mem⟩
      have hirr : Irreducible (X ^ p - C a : K[X]) := X_pow_sub_C_irreducible_of_prime hp fun b hb => weighted_sum_bound_sieve_approximation_implications (by
        have hb' : (b : κ) ^ p = t j ^ p := by simpa [a] using congrArg Subtype.val hb
        have h0 : ((b : κ) - t j) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
        rw [← sub_eq_zero.1 ((pow_eq_zero_iff hp.ne_zero).1 h0)]
        exact b.2)
      have h_nat_degree_bound_3 : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
      have bounded_integral_power_and_root : aeval (t j) (X ^ p - C a : K[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, aeval_C]
        exact sub_self _
      have exists_orthogonal_nilpotent_element : X ^ p - C a = minpoly K (t j) := minpoly.eq_of_irreducible_of_monic hirr bounded_integral_power_and_root h_nat_degree_bound_3
      have hint : IsIntegral K (t j) := ⟨_, h_nat_degree_bound_3, by rwa [← aeval_def]⟩
      have total_coeff_degree : (minpoly K (t j)).natDegree = p := by rw [← exists_orthogonal_nilpotent_element, natDegree_X_pow_sub_C]
      have z_not_in_lattice : z ∈ IntermediateField.adjoin K {t j} := by
        have hle : Subfield.closure (divisibility_constraints_full ∪ t '' ↑(insert j s)) ≤ (IntermediateField.adjoin K {t j}).toSubfield :=
          Subfield.closure_le.2 (by
            rintro _ (h | ⟨k, hk, rfl⟩)
            · exact IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Or.inl h)⟩ : K)
            · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
              · exact IntermediateField.mem_adjoin_simple_self K _
              · exact IntermediateField.algebraMap_mem _
                  (⟨_, Subfield.subset_closure (Or.inr ⟨k, Finset.mem_coe.2 hk, rfl⟩)⟩ : K))
        exact hle hz
      obtain ⟨f, h_eq_aeval, hf⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨z, z_not_in_lattice⟩
      have hzf : z = aeval (t j) f := by
        have := congrArg Subtype.val hf
        simpa [IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using this
      rw [IntermediateField.adjoin.powerBasis_dim, total_coeff_degree] at h_eq_aeval
      have fderiv_of_smooth_map_differentiable : aeval (t j) (derivative f) = 0 := by
        have := null_space_span_bound_bounded_integral_element j (Finset.mem_insert_self j s)
        rwa [hzf, derivation_commutes_with_aeval (D j) K h_d_zero, hD, if_pos rfl, mul_one] at this
      have derivative_zero_2 : derivative f = 0 := by
        by_contra kernel_nonzero
        have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K (t j) kernel_nonzero fderiv_of_smooth_map_differentiable)
        have h2 := natDegree_derivative_le f
        rw [total_coeff_degree] at h1
        omega
      have hcoeff : ∀ N, 0 < N → f.coeff N = 0 := by
        intro N hN
        by_cases h_intro_50 : N < p
        · have h1 : (derivative f).coeff (N - 1) = 0 := by rw [derivative_zero_2, coeff_zero]
          rw [coeff_derivative, Nat.sub_add_cancel hN] at h1
          have hN' : ((N - 1 : ℕ) : K) + 1 = (N : K) := by rw [Nat.cast_pred hN, sub_add_cancel]
          rw [hN'] at h1
          rcases mul_eq_zero.1 h1 with h | h
          · exact h
          · exfalso
            have hk : (N : κ) = 0 := by rw [← map_natCast (algebraMap K κ) N, h, map_zero]
            exact h_intro_50.not_ge (Nat.le_of_dvd hN ((CharP.cast_eq_zero_iff κ p N).1 hk))
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hfC : f = C (f.coeff 0) :=
        eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN => hcoeff N hN)
      have z_in_closed_ball : z ∈ K := by
        rw [hzf, hfC, aeval_C]
        exact (f.coeff 0).2
      exact ih z z_in_closed_ball fun k hk => null_space_span_bound_bounded_integral_element k (Finset.mem_insert_of_mem hk)
  have h_in_closure : x ∈ Subfield.closure (divisibility_constraints_full ∪ t '' ↑(Finset.univ : Finset (Fin g))) := by
    rw [Finset.coe_univ, Set.image_univ, hgen]
    exact Subfield.mem_top x
  exact key Finset.univ x h_in_closure fun k _ => hx k

end bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations

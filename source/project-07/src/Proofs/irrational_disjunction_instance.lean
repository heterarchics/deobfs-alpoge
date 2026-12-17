module
public import Proofs.bivariate_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main

private lemma total_degree_coefficient_nonzero_at_max_weight (f : lie_adjoint_and_bilinear_forms) (hf : f ≠ 0) : good_configuration_coupling_entropy_bounds f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem irrational_disjunction_implication_instance : irrational_disjunction_implication := by
  intro eval_linear_fiber_at_infinity hRoot symplectic_faithful hOdd height_with_unity_prepended hEven f a total_coeff_degree ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  have htop := total_degree_coefficient_nonzero_at_max_weight f hf
  rcases Nat.eq_zero_or_pos (summand_weight f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (eval_linear_fiber_at_infinity f a total_coeff_degree ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, exists_orthogonal_nilpotent_element⟩ | ⟨-, hμ, hk, exists_orthogonal_nilpotent_element⟩ | ⟨hμ, -⟩
  · exact Or.inl (symplectic_faithful f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := summand_weight f 1 f.totalDegree a with k_def
    rw [hμ] at htop k_def
    exact Or.inl (hOdd f k a htop ha hirr exists_orthogonal_nilpotent_element hpos k_def.symm)
  · set k := summand_weight f 1 f.totalDegree a with k_def
    rw [hμ] at htop k_def
    rcases height_with_unity_prepended f k a htop exists_orthogonal_nilpotent_element hk k_def.symm with volume_real_thin_eq | ⟨b, hb⟩
    · exact Or.inr volume_real_thin_eq
    · exact Or.inl (hEven f k a b hirr exists_orthogonal_nilpotent_element hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting

import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Lat

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

private theorem approximation_prefix_of_append {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : orthogonal_basis b ν (Fin.append e e')) : orthogonal_basis b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  have hs : ∑ i, Fin.append a (0 : Fin s → Ω) i • Fin.append e e' i = ∑ i, a i • e i := by
    simp [Fin.sum_univ_add]
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ j)
    · simp
  · apply Finset.sup_le
    intro j _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s j))
    simpa using this

theorem submodule_of_approximating_span_is_approximated (hN : valuation_lattice_structure Ω V V b) {n : ℕ} {f : Fin n → V} (hf : orthogonal_basis b ν f)
    {W : Submodule Ω V} (hW : W ≤ Submodule.span Ω (Set.range f)) : has_orthogonal_basis b ν W := by
  obtain ⟨r, s, e, e', he, -, h_witness_3⟩ := hN.sub ν _ W ⟨n, f, rfl, hf⟩ hW
  exact ⟨r, e, he, approximation_prefix_of_append h_witness_3⟩

end Lat

theorem valuation_of_polynomial_is_sup_of_coeff_valuations {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}
    (hP : gauss_valuation_axioms L b) {N : ℕ} (c : Fin N → Ω) :
    gauss_valuation_poly b (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) = Finset.univ.sup fun n => b (c n) := by
  have co_intertwining : ∀ k, (∑ n : Fin N, C (c n) * X ^ (n : ℕ)).coeff k =
      ∑ n : Fin N, if k = (n : ℕ) then c n else 0 := by
    intro k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hP.is_match_at (∑ n : Fin N, C (c n) * X ^ (n : ℕ))
    rw [hk, co_intertwining]
    by_cases transition_bound : k < N
    · rw [Finset.sum_eq_single ⟨k, transition_bound⟩]
      · simpa using Finset.le_sup (f := fun n => b (c n)) (Finset.mem_univ ⟨k, transition_bound⟩)
      · intro n _ hn
        rw [ite_eq_right_iff]
        intro h; exact absurd (Fin.ext h.symm) hn
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [ite_eq_right_iff]
        intro h; exact absurd (h ▸ n.2) transition_bound
  · apply Finset.sup_le
    intro n _
    have := hP.coeff (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) n
    rw [co_intertwining, Finset.sum_eq_single n] at this
    · simpa using this
    · intro m _ hm
      rw [ite_eq_right_iff]
      intro h; exact absurd (Fin.ext h).symm hm
    · intro h; exact absurd (Finset.mem_univ _) h

theorem approximation_integral_basis_extension {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    {b : Valuation Ω ℝ≥0} (hP : gauss_valuation_axioms L b) {z : F} {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0}
    {i₀ : ι} (complex_sign_to_zmod2 : ∀ p, v i₀ (aeval z p) = gauss_valuation_poly b p) {r : ℕ} {e : Fin r → F}
    (h_witness_3 : orthogonal_basis ((v i₀).comap (algebraMap Ω⟮z⟯ F)) (sup_valuation_family v) e) {q : Polynomial Ω} (hq : gauss_valuation_poly b q = 1) (N : ℕ) :
    orthogonal_basis b (sup_valuation_family v) fun t : Fin (N * r) =>
      z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2 := by
  intro c
  set Q := aeval z q
  set g := AdjoinSimple.gen Ω z
  have hQ : v i₀ Q = 1 := by rw [complex_sign_to_zmod2, hq]
  set P : Fin r → Polynomial Ω := fun j => ∑ n : Fin N, C (c (finProdFinEquiv (n, j))) * X ^ (n : ℕ)
  set A : Fin r → Ω⟮z⟯ := fun j => aeval g (P j) / aeval g q
  have hA : ∀ j, (A j : F) = aeval z (P j) / Q := by
    intro j
    have hc : ∀ p : Polynomial Ω, ((aeval g p : Ω⟮z⟯) : F) = aeval z p := by
      intro p
      have h1 := Polynomial.aeval_algHom_apply (Ω⟮z⟯).val g p
      simp only [IntermediateField.coe_val, g, AdjoinSimple.coe_gen] at h1
      exact h1.symm
    simp only [A, Q, IntermediateField.coe_div, hc]
  have hsum : ∑ t, c t • (z ^ ((finProdFinEquiv.symm t).1 : ℕ) / Q * e (finProdFinEquiv.symm t).2) =
      ∑ j, A j • e j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hA j]
    simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.sum_div, Finset.sum_mul, Algebra.smul_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum, h_witness_3]
  have hw : ∀ j, (v i₀).comap (algebraMap Ω⟮z⟯ F) (A j) = Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j))) := by
    intro j
    rw [Valuation.comap_apply, IntermediateField.algebraMap_apply, hA j, map_div₀, hQ, div_one, complex_sign_to_zmod2]
    exact valuation_of_polynomial_is_sup_of_coeff_valuations hP _
  simp only [hw]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro n _
    exact Finset.le_sup (f := fun t => b (c t)) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro t _
    obtain ⟨⟨n, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    refine le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ j))
    exact Finset.le_sup (f := fun n : Fin N => b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ n)

theorem valuation_ring_implication_b_valuation_residue_field_approximation_3 : valuation_ring_implication_b_valuation_residue_field_approximation_2 := by
  intro normalized_cross_term hPL all_evals_vanish h_cross_param L Ω F _ _ _ _ _ b hb z ι _ _ v hfin h_wronskian_data W hW
  have hP : gauss_valuation_axioms L b := hPL L Ω b hb
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hG : valuation_subring_condition_Frame b (v i₀) z := (h_wronskian_data _).2 ⟨i₀, rfl⟩
  obtain ⟨complex_sign_to_zmod2, -, hden⟩ := all_evals_vanish L Ω F b hb (v i₀) z hG
  obtain ⟨r, e, h_deformation, h_witness_3⟩ := h_cross_param L Ω F b hb z ι v i₀ hfin h_wronskian_data
  set B := Module.finBasis Ω W
  set m := finrank Ω W
  have hmem : ∀ k, ∃ a : Fin r → Ω⟮z⟯, (B k : F) = ∑ j, a j • e j := by
    intro k
    have : (B k : F) ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [h_deformation]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).mp this
    exact ⟨a, ha.symm⟩
  choose a ha using hmem
  obtain ⟨p, q, hq, hpq⟩ := hden (Fin m × Fin r) fun mul_decompose_succ => a mul_decompose_succ.1 mul_decompose_succ.2
  set Q := aeval z q
  have hQ : Q ≠ 0 := by
    intro h0
    have := complex_sign_to_zmod2 q
    rw [show aeval z q = Q from rfl, h0, map_zero, hq] at this
    exact zero_ne_one this
  set N := (Finset.univ.sup fun mul_decompose_succ : Fin m × Fin r => (p mul_decompose_succ).natDegree) + 1
  set f : Fin (N * r) → F := fun t =>
    z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2
  have hf : orthogonal_basis b (sup_valuation_family v) f := approximation_integral_basis_extension hP complex_sign_to_zmod2 h_witness_3 hq N
  refine submodule_of_approximating_span_is_approximated (normalized_cross_term.norm Ω F F b) hf ?_
  have hB : ∀ k, (B k : F) ∈ Submodule.span Ω (Set.range f) := by
    intro k
    rw [ha k]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hkj := (hpq (k, j)).2
    have hcoe : ((a k j : Ω⟮z⟯) : F) = aeval z (p (k, j)) / Q := by
      rw [eq_div_iff hQ]; exact hkj
    have total_coeff_degree : (p (k, j)).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun mul_decompose_succ : Fin m × Fin r => (p mul_decompose_succ).natDegree) (Finset.mem_univ (k, j)))
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe, aeval_eq_sum_range' total_coeff_degree,
      Finset.sum_range, Finset.sum_div, Finset.sum_mul]
    refine Submodule.sum_mem _ fun n _ => ?_
    have bilinear_form_neg_left : f (finProdFinEquiv (n, j)) = z ^ (n : ℕ) / Q * e j := by
      simp only [f, Equiv.symm_apply_apply]
      rfl
    have : (p (k, j)).coeff n • z ^ (n : ℕ) / Q * e j = (p (k, j)).coeff n • f (finProdFinEquiv (n, j)) := by
      rw [bilinear_form_neg_left, Algebra.smul_def, Algebra.smul_def]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  intro x hx
  have hx' : x = ∑ k, (B.repr ⟨x, hx⟩ k) • (B k : F) := by
    have h1 := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    exact h1.symm
  rw [hx']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB k)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

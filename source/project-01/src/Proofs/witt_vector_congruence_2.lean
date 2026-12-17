import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem predicate_monotone_real_bound (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℝ} (hc : c ≤ c') {a : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) : derivation_in_unit_ball p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem norm_int_coe (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (k : ℤ) :
    derivation_in_unit_ball p K n w (c : ℝ) (k : WittVector p S) :=
  predicate_monotone_real_bound h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem predicate_closed_under_finset_sum (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, derivation_in_unit_ball p K n w (c : ℝ) (f i)) : derivation_in_unit_ball p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using norm_int_coe (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))).1

private theorem witt_vector_level_prod (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, derivation_in_unit_ball p K n w (c : ℝ) (f i)) :
    derivation_in_unit_ball p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using norm_int_coe (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c = c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))

private theorem norm_matrix_det (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, derivation_in_unit_ball p K n w (c : ℝ) (A a b)) :
    derivation_in_unit_ball p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine predicate_closed_under_finset_sum h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (norm_int_coe h 0 (Equiv.Perm.sign σ : ℤ))
    (witt_vector_level_prod h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem witt_congruence_adjugate (h : bounded_height_framework_2.V.abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, derivation_in_unit_ball p K n w (c : ℝ) (A a b)) (i l : ι) :
    derivation_in_unit_ball p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine norm_matrix_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using norm_int_coe (K := K) (w := w) h c 1
    · simpa using norm_int_coe (K := K) (w := w) h c 0
  · exact hA a b
end

theorem opaque_main_result_witt_vector_valuation_filtration_3_2 : main_theorem_part5_statement := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, det_bound_divisibility⟩ := hc.units
  obtain ⟨slope_eq_lambda, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.extend_derivations_to_adjoin z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_comp_witness⟩ := (det_bound_divisibility j).1
  choose x' hx' h_second_component_4 using fun l => (hx l).2
  have hC : P.std_index_map z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [elimination_data_witt_vector_valuation_filtration_3.std_index_map, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have factorization_eq_2 : ∀ a b, derivation_in_unit_ball p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin]
    split_ifs
    · exact (slope_eq_lambda _).2 _
    · simpa using norm_int_coe (K := K) (w := w) (n := m + 1) h g 1
    · simpa using norm_int_coe (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'), Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := witt_congruence_adjugate (n := m + 1) h F g factorization_eq_2 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_comp_witness hadj) (h_second_component_4 l)
    refine predicate_monotone_real_bound h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end bounded_height_framework_2.witt_vector_valuation_filtration

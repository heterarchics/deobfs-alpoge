import Proofs.index_type_convenience

section

noncomputable section

namespace multivariate_polynomial_homogeneous

open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

def witt_vector_bounds {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section section_name_5

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def monomial_one_bounded_degree (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem variable_is_monomial_one_degree_one (x : σ) : monomial_one_bounded_degree (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem monomial_one_bounded_degree.mono (hf : monomial_one_bounded_degree f n) (h : n ≤ n') :
    monomial_one_bounded_degree f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem monomial_one_bounded_degree.mul (hf : monomial_one_bounded_degree f m) (hg : monomial_one_bounded_degree g n) :
    monomial_one_bounded_degree (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem monomial_one_bounded_degree.pow (hf : monomial_one_bounded_degree f n) (e : ℕ) :
    monomial_one_bounded_degree (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem monomial_one_bounded_degree.finset_prod_x {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, monomial_one_bounded_degree (F i) n) : monomial_one_bounded_degree (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem monomial_one_bounded_degree.witt_bound_monotone_in_n (hf : monomial_one_bounded_degree f n) (h : n ≤ n') :
    witt_vector_bounds f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, total_coeff_degree⟩ := hf
  refine ⟨total_coeff_degree.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end section_name_5

namespace witt_vector_bounds

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem sub_2 (hf : witt_vector_bounds f n c) (hg : witt_vector_bounds g n c') :
    witt_vector_bounds (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : witt_vector_bounds f n c) (hn : n ≤ n') (hc : c ≤ c') :
    witt_vector_bounds f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end witt_vector_bounds

private theorem ghost_component_bound_multivariate_polynomial_homogeneous {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    monomial_one_bounded_degree (bounded_height_framework.height_bound_monomial_system.power_2 r v) (r ^ 4 + r ^ 2) := by
  have := monomial_one_bounded_degree.finset_prod_x (n := r ^ 2) Finset.univ fun j _ ↦
    ((variable_is_monomial_one_degree_one (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j)).pow (ex r j)).mono
      (by simpa using (ex_bounds_prime_factorization_radical_bounds_2 hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem ghost_sum_bound {r : ℕ} (hr : 1 ≤ r) :
    monomial_one_bounded_degree (bounded_height_framework.height_bound_monomial_system.power_param r) (3 * (r ^ 4 + r ^ 2)) := by
  have := monomial_one_bounded_degree.finset_prod_x Finset.univ fun v _ ↦
    (monomial_one_bounded_degree.finset_prod_x (n := r ^ 2) Finset.univ fun j _ ↦
      ((variable_is_monomial_one_degree_one (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (ex_bounds_prime_factorization_radical_bounds_2 hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem rel_bound {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    witt_vector_bounds (bounded_height_framework.height_bound_monomial_system.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := ghost_component_bound_multivariate_polynomial_homogeneous (by omega : 1 ≤ r)
  have hX := variable_is_monomial_one_degree_one (σ := bounded_height_framework.height_bound_monomial_system.index_type_convenience r)
  have h_witness_29 x := (hX x).witt_bound_monotone_in_n (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [bounded_height_framework.height_bound_monomial_system.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((h_witness_29 _).sub_2 (((hU 0).mul ((hU 2).mul (hX _))).witt_bound_monotone_in_n (by omega))).sub_2
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).witt_bound_monotone_in_n (by omega))
  · rw [mul_sub]
    exact (h_witness_29 _).sub_2 ((((hU 1).mul ((hU 2).mul (hX _))).witt_bound_monotone_in_n (by omega)).sub_2
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).witt_bound_monotone_in_n (by omega)))
  · exact ((h_witness_29 _).sub_2 ((((hX _).pow r).mul (hX _)).witt_bound_monotone_in_n (by omega))).mono le_rfl
      (by norm_num)
  · exact ((h_witness_29 _).sub_2 ((((hX _).pow r).mul (hX _)).witt_bound_monotone_in_n (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((h_witness_29 _).sub_2 (h_witness_29 _)).sub_2 (h_witness_29 _)
  · rw [← sub_sub]
    exact ((h_witness_29 _).sub_2 (((hX _).mul (hX _)).witt_bound_monotone_in_n (by omega))).sub_2
      (((hX _).mul (hX _)).witt_bound_monotone_in_n (by omega))
  · exact ((h_witness_29 _).sub_2 ((ghost_sum_bound (by omega)).witt_bound_monotone_in_n
      (by omega))).mono le_rfl (by norm_num)

end multivariate_polynomial_homogeneous

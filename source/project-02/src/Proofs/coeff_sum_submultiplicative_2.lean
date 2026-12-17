module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.coefficient_norm_and_ball_containment
open MvPolynomial

variable {σ α β : Type}

def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors support_add,
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

theorem height_monomial_le_coeff_natAbs (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors support_monomial_subset]
  simp

theorem height_mul_le_mul_height (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  have hsum : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ ℤ),
      sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) :=
    Finset.le_sum_of_subadditive _ (by simp [sum_abs_coeffs_bounded_complexity_framework]) nat_abs_sum_add_le_number_field_approximation_and_witt_vectors
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (hsum _ _).trans ?_
  rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (hsum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simp [height_monomial_le_coeff_natAbs, Int.natAbs_mul]

theorem height_one_number_field_approximation_and_witt_vectors_2 : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using height_monomial_le_coeff_natAbs (0 : σ →₀ ℕ) 1

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem constant_one_genericity : bounded_height_number_field_structure 0 (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem valuation_mul_ball_containment_transcendence {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P) (hQ : bounded_height_number_field_structure b Q) :
    bounded_height_number_field_structure (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1), (height_mul_le_mul_height P Q).trans <| by
    rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2⟩

theorem height_finset_prod_number_field_approximation_and_witt_vectors {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e : ℕ}
    (h : ∀ i ∈ s, bounded_height_number_field_structure e (f i)) : bounded_height_number_field_structure (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_one_genericity
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact valuation_mul_ball_containment_transcendence (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height (R : MvPolynomial (α ⊕ β) ℤ) (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff m).coeff n = R.coeff (Finsupp.sumElim m n) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial k r =>
    obtain ⟨⟨k₁, k₂⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
    simp only [sumAlgEquiv, monomial, AlgEquiv.trans_apply,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h₁ : k₁ = m
    · subst h₁
      by_cases h₂ : k₂ = n
      · simp [h₂]
      · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim k₁ n := fun h => h₂ <| by
          ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
        simp [h, h₂]
    · have h : Finsupp.sumElim k₁ k₂ ≠ Finsupp.sumElim m n := fun h => h₁ <| by
        ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
      simp [h, h₁]
  | add p q hp hq => simp [hp, hq]

theorem sum_elim_total_degree_add (m : α →₀ ℕ) (n : β →₀ ℕ) :
    ((Finsupp.sumElim m n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
  rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

theorem sumAlgEquiv_coeff {g : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : bounded_height_number_field_structure g R)
    (m : α →₀ ℕ) : bounded_height_number_field_structure g ((sumAlgEquiv ℤ α β R).coeff m) := by
  classical
  set p := (sumAlgEquiv ℤ α β R).coeff m
  have hmem : ∀ n ∈ p.support, Finsupp.sumElim m n ∈ R.support := fun n hn => by
    rw [mem_support_iff, ← sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height]; exact mem_support_iff.mp hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · refine le_trans ?_ ((le_totalDegree (hmem n hn)).trans hR.1)
    rw [sum_elim_total_degree_add]; exact Nat.le_add_left _ _
  · refine le_trans ?_ hR.2
    have hinj : Set.InjOn (Finsupp.sumElim m) (p.support : Set (β →₀ ℕ)) := fun a _ b _ h => by
      ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    calc sum_abs_coeffs_bounded_complexity_framework p = ∑ n ∈ p.support.image (Finsupp.sumElim m), (R.coeff n).natAbs := by
          rw [Finset.sum_image hinj]; simp [sum_abs_coeffs_bounded_complexity_framework, p]
      _ ≤ sum_abs_coeffs_bounded_complexity_framework R := Finset.sum_le_sum_of_subset (by
          intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact hmem n hn)

theorem aeval_sum_decomposition {L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : α → K)
    (v : β → L) (R : MvPolynomial (α ⊕ β) ℤ) :
    aeval u (map (aeval (R := ℤ) v : MvPolynomial β ℤ →+* L) (sumAlgEquiv ℤ α β R)) =
      aeval (Sum.elim u (algebraMap L K ∘ v)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.coefficient_norm_and_ball_containment

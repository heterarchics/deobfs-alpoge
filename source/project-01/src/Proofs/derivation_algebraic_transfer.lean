import Mathlib
set_option autoImplicit false

namespace parametrization_bound_main_framework.derivation_algebraic_transfer
open MvPolynomial Set
variable {Ω σ ι : Type} [Field Ω] [CharZero Ω]
theorem parametrized_family_existence [Fintype σ] (D : Derivation ℚ Ω Ω) (w : σ → Ω) (P : MvPolynomial σ ℤ) :
    D (aeval w P) = ∑ o, aeval w (pderiv o P) * D (w o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, a, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply,
      apply_ite (aeval w), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum, mul_assoc]
theorem mem_2 {A : Subalgebra ℚ Ω} {w : σ → Ω} (h : ∀ o, w o ∈ A) (P : MvPolynomial σ ℤ) : aeval w P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact intCast_mem A c
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (h i)
theorem const_nat_is_pred (D : Derivation ℚ Ω Ω) {a : Ω} (h : IsAlgebraic ℚ a) : D a = 0 := by
  have e := D.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a))
theorem reduction_map_lift_addMonoidHom {J : MvPolynomial σ ℤ → Prop} (h : ∀ P s, J P → J (pderiv s P)) (n : ℕ) : ∀ P, P ≠ 0 → (∀ m, P.coeff m ≠ 0 → m.degree < n) → J P →
    ∃ c ≠ 0, J (C c) := by
  classical
  induction n with
  | zero => exact fun P o d _ => let ⟨m, e⟩ := ne_zero_iff.1 o; (Nat.not_lt_zero _ (d m e)).elim
  | succ n ih =>
    intro P o d j
    by_cases e : ∃ m s, P.coeff (m + Finsupp.single s 1) ≠ 0
    · obtain ⟨m, s, e⟩ := e
      refine ih (pderiv s P) (ne_zero_iff.2 ⟨m, ?_⟩) (fun k c => ?_) (h P s j)
      · rw [coeff_pderiv]
        exact mul_ne_zero e (by positivity)
      · rw [coeff_pderiv] at c
        simpa using d _ (left_ne_zero_of_mul c)
    push Not at e
    have : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with z
      · rw [z]
      · obtain ⟨s, z⟩ := Finsupp.ne_iff.1 z
        rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero z.symm) : Finsupp.single s 1 ≤ m), e]
    exact ⟨_, fun z => o (by rw [this, z, C_0]), this ▸ j⟩
theorem index_type_constructor [DecidableEq ι] {S : Finset ι} {β : ι → Ω} (ρ : ι → MvPolynomial (Option S) ℤ) (top : Subfield.closure (range β) = ⊤)
    (al : ∀ a : Ω, IsAlgebraic (Algebra.adjoin ℤ (range fun t : S => β t)) a)
    (D : S → Derivation ℚ Ω Ω) (hD : ∀ s t : S, D s (β t) = (Pi.single s 1 : S → Ω) t)
    (r : ∀ i ∉ S, aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)) ≠ 0) {B : Subalgebra ℚ Ω} (b : ∀ i, β i ∈ B)
    (b' : ∀ i, (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)))⁻¹ ∈ B) {a : Ω} (h : IsAlgebraic ℚ a) : a ∈ B := by
  set A := Algebra.adjoin ℚ (range β ∪ range fun i => (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) (pderiv none (ρ i)))⁻¹)
  refine (show A ≤ B from Algebra.adjoin_le (union_subset (range_subset_iff.2 b) (range_subset_iff.2 b'))) ?_
  have m : ∀ i, β i ∈ A := fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have complement_wrt_subalgebra_sup : ∀ i (o : Option S), o.elim (β i) (fun t : S => β t) ∈ A := by rintro i (_ | t) <;> exact m _
  have h0 : ∀ s t : S, D s (β t) ∈ A := fun s t => by
    rw [hD, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h1 : ∀ s i, D s (β i) ∈ A := fun s i => if c : i ∈ S then h0 s ⟨i, c⟩ else by
    have e := parametrized_family_existence (D s) (fun o : Option S => o.elim (β i) fun t : S => β t) (ρ i)
    rw [r i c, map_zero, Fintype.sum_option, eq_comm, add_eq_zero_iff_eq_neg, ← eq_inv_mul_iff_mul_eq₀ (d i)] at e
    exact e.symm ▸ mul_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) (neg_mem (sum_mem fun t _ => mul_mem (mem_2 (complement_wrt_subalgebra_sup i) _) (h0 s t)))
  have st : ∀ s, ∀ y ∈ A, D s y ∈ A := fun s y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y c =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := c
      · exact h1 s i
      · rw [Derivation.leibniz_inv, parametrized_family_existence, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (Algebra.subset_adjoin (.inr ⟨i, rfl⟩)) _)) (sum_mem fun o _ => mul_mem (mem_2 (complement_wrt_subalgebra_sup i) _) (by
          rcases o with _ | t <;> exact h1 s _))
    | algebraMap q => rw [Derivation.map_algebraMap]; exact zero_mem _
    | add x y _ _ p q => rw [map_add]; exact add_mem p q
    | mul x y u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem u q) (mul_mem v p)
  obtain ⟨u, mu, w, complement_wrt_subalgebra_sup, rfl⟩ := Subfield.mem_closure_iff.1 (top.ge (Subfield.mem_top a))
  have cl : Subring.closure (range β) ≤ A.toSubring := Subring.closure_le.2 (range_subset_iff.2 m)
  by_cases kronecker_delta_index : w = 0
  · rw [kronecker_delta_index, div_zero]; exact zero_mem _
  have addition_is_invariant : ∀ x : Algebra.adjoin ℤ (range fun t : S => β t), ∃ P : MvPolynomial S ℤ, aeval (fun t : S => β t) P = x := fun x =>
    (Algebra.adjoin_range_eq_range_aeval ℤ _).le x.2
  obtain ⟨t, mt, x, x0, e⟩ := (al w).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero kronecker_delta_index)
  replace mt : t ∈ A := Subring.closure_le (t := A.toSubring).2 (union_subset (range_subset_iff.2 fun x => let ⟨P, e⟩ := addition_is_invariant x
    show x.1 ∈ A from e ▸ mem_2 (fun t => m _) P) (singleton_subset_iff.2 (cl complement_wrt_subalgebra_sup))) (Algebra.mem_adjoin_iff.1 mt)
  obtain ⟨P, hP⟩ := addition_is_invariant x
  obtain ⟨c, c0, j⟩ := reduction_map_lift_addMonoidHom (J := fun P => u / w * aeval (fun t : S => β t) P ∈ A) (fun P s j => by
    have := st s _ j
    rw [Derivation.leibniz, const_nat_is_pred _ h, smul_zero, add_zero, parametrized_family_existence] at this
    simpa [hD, Pi.single_apply] using this) (P.totalDegree + 1) P (fun z => x0 (Subtype.ext (by rw [← hP, z, map_zero]; rfl)))
    (fun k c => Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 c))) (by
      show _ * _ ∈ A
      rw [hP, show x.1 = w * t from e.symm, ← mul_assoc, div_mul_cancel₀ _ kronecker_delta_index]
      exact mul_mem (cl mu) mt)
  have := mul_mem j (A.algebraMap_mem (c : ℚ)⁻¹)
  rwa [aeval_C, map_inv₀, map_intCast, eq_intCast, mul_inv_cancel_right₀ (Int.cast_ne_zero.2 c0)] at this

end parametrization_bound_main_framework.derivation_algebraic_transfer

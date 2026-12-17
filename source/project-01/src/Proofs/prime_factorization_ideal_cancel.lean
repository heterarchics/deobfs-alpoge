import Proofs.special_prime_polynomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.frobenius_lift_framework
open MvPolynomial E291425
open height_chain_conjectures.L (stabilizer_of_fixed_point structure_involution_properties linear_map_preserves_reduction map_aeval_2 triple_common_zero_implies_zero)
section
variable (κ : Type) [Field κ]
def prime_divisor_correspondence : Prop := ∀ N (f : E291425.homogeneous_injective_system κ N) (p : hermitian_complex_structure κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def fiber_cardinality_measure_bound : Prop := (∀ A B : hermitian_complex_structure κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (linear_map_preserves_reduction n) ∧ ∀ A : hermitian_complex_structure κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (linear_map_preserves_reduction n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → linear_map_preserves_reduction n ∣ A
def ideal_membership_power_cancellation : Prop := ∀ (A B D u : hermitian_complex_structure κ 2) (n : ℕ), complex_structure_matrix A → complex_structure_matrix B → complex_structure_matrix D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → triple_common_zero_implies_zero A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def ideal_descent_from_base : Prop := fiber_cardinality_measure_bound κ → ideal_membership_power_cancellation κ
def projection_finite_fiber_property : Prop := ∀ N (f : E291425.homogeneous_injective_system κ N), 2 ≤ f.d → (∀ q, Prime q → stabilizer_of_fixed_point f q → q ^ (f.d - 1) ∣ f.to_matrix) ∧
  (∀ q l n, stabilizer_of_fixed_point (f.pow l) q → stabilizer_of_fixed_point (f.pow (l * n)) q) ∧
  ∀ s : Finset (hermitian_complex_structure κ N), (∀ q ∈ s, structure_involution_properties f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def implies_degree_factorization : Prop := prime_divisor_correspondence κ → projection_finite_fiber_property κ
def ranking_property : Prop := ∀ q : hermitian_complex_structure κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ linear_map_preserves_reduction n ∣ map_aeval_2 v q ∧
  triple_common_zero_implies_zero (linear_map_preserves_reduction n) (map_aeval_2 w q) q
def degree3_from_base : Prop := fiber_cardinality_measure_bound κ → ranking_property κ
def no_prime_divisor_degree3 : Prop := ∀ (f : E291425.homogeneous_injective_system κ 2) (q : hermitian_complex_structure κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ stabilizer_of_fixed_point f q
def prop_combined_hypotheses_implication : Prop := prime_divisor_correspondence κ → fiber_cardinality_measure_bound κ → ideal_membership_power_cancellation κ → projection_finite_fiber_property κ → ranking_property κ → no_prime_divisor_degree3 κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem prime_lifts_along_integral_injection {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with h_p_def_4
  set Q : Ideal R := P.under R with q_zero_eq
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have h_q_ne_bot : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, h_mem_3, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ h_q_ne_bot
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 h_mem_3
  obtain ⟨P', h_witness_63, hP', h_lies_over_3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have span_eq_3 : Ideal.span {q} = P'.under R := h_lies_over_3.over
  have p_ne_bot : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := span_eq_3 ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, prime_mem, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' p_ne_bot
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (h_witness_63 prime_mem)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have p_in_p_prime : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c prime_mem
  have h_poly_decomp_2 : P' = P := le_antisymm h_witness_63 ((Ideal.span_singleton_le_iff_mem _).2 p_in_p_prime)
  have h_comap_eq_8 : Q = Ideal.span {q} := by rw [span_eq_3, h_poly_decomp_2]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← h_comap_eq_8]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem frobenius_composition : prime_divisor_correspondence κ := by
  intro N f p hp
  exact prime_lifts_along_integral_injection f.pull.toRingHom f.pull_map_injective f.pull_is_integral p hp
theorem nullstellensatz_radical_membership_ideal_membership_and_prime_factorization {N : ℕ} (I : Ideal (hermitian_complex_structure κ N)) (q : hermitian_complex_structure κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem rel_prime_from_common_zero (A B : hermitian_complex_structure κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : hermitian_complex_structure κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine nullstellensatz_radical_membership_ideal_membership_and_prime_factorization (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : hermitian_complex_structure κ 1) ^ m0) ((X 1 : hermitian_complex_structure κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem nonzero_root_of_vanishing_at_zero (B : hermitian_complex_structure κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra kernel_nonzero
  have hr := rel_prime_from_common_zero B B (fun y hy _ => by
    by_contra hy0
    exact kernel_nonzero ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem norm_of_nonzero_vector_is_prime {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (linear_map_preserves_reduction n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : hermitian_complex_structure κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : linear_map_preserves_reduction n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : hermitian_complex_structure κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [linear_map_preserves_reduction, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : hermitian_complex_structure κ N →ₐ[κ] hermitian_complex_structure κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : hermitian_complex_structure κ N →ₐ[κ] hermitian_complex_structure κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have h_psi_inclusion_eq : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have h_adjoin_ratio : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : hermitian_complex_structure κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (hermitian_complex_structure κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, h_psi_inclusion_eq, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (hermitian_complex_structure κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, h_adjoin_ratio, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : hermitian_complex_structure κ N ≃ₐ[κ] hermitian_complex_structure κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = linear_map_preserves_reduction n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : hermitian_complex_structure κ N ≃* hermitian_complex_structure κ N)).mpr X_prime

theorem span_single : fiber_cardinality_measure_bound κ := by
  refine ⟨rel_prime_from_common_zero, fun n hn => ⟨norm_of_nonzero_vector_is_prime n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro h_poly_coeff_nonneg
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : hermitian_complex_structure κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → hermitian_complex_structure κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (linear_map_preserves_reduction n) = 0 := by
      intro z
      simp only [linear_map_preserves_reduction, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have coeff_ne_zero_2 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, h_fiber_eq⟩ := nonzero_root_of_vanishing_at_zero (bind₁ g A) (by
      rw [hb, hg, coeff_ne_zero_2]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, h_poly_coeff_nonneg])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, h_fiber_eq]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := norm_of_nonzero_vector_is_prime _ hn
    have hI : (Ideal.span {linear_map_preserves_reduction (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {linear_map_preserves_reduction (crossProduct p s)}).radical := by
      refine nullstellensatz_radical_membership_ideal_membership_and_prime_factorization _ A (fun y hy => ?_)
      have hy0 : eval y (linear_map_preserves_reduction (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [linear_map_preserves_reduction, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem power_of_vanishing_poly_in_ideal (A B D : hermitian_complex_structure κ 2) (h : triple_common_zero_implies_zero A B D) (p : hermitian_complex_structure κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : hermitian_complex_structure κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem homogeneous_poly_vanishes_at_zero {σ : Type} (A : MvPolynomial σ κ) (hA : complex_structure_matrix A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem fiber_finite_for_homogeneous_triple (A B D : hermitian_complex_structure κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : triple_common_zero_implies_zero A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : E291425.homogeneous_injective_system κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      factorial_from_nonvanishing := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, pm_intertwining_2, hp⟩ := f.pull_is_integral (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (pm_intertwining_2.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [E291425.homogeneous_injective_system.pull]
      · intro j
        fin_cases j <;>
          simp [E291425.homogeneous_injective_system.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q zero_character_bounded_denominator hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (zero_character_bounded_denominator i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem bind_inverse_composition_identity (c0 c1 : κ) (q : hermitian_complex_structure κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) (bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) ((![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem divisibility_after_substitution (c0 c1 : κ) (x : hermitian_complex_structure κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem eval_commutes_with_bind_substitution (c0 c1 : κ) (A : hermitian_complex_structure κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : hermitian_complex_structure κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : hermitian_complex_structure κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem ideal_membership_via_linear_form (hL : fiber_cardinality_measure_bound κ) (A B : hermitian_complex_structure κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : hermitian_complex_structure κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have cone_witt_cond := bind_inverse_composition_identity c0 c1
  have hcong := divisibility_after_substitution c0 c1
  have h_eval_commutes_2 := eval_commutes_with_bind_substitution c0 c1
  have rho_witness : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have h_last_bound_2 : (X 2 + C c0 * X 0 + C c1 * X 1 : hermitian_complex_structure κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → hermitian_complex_structure κ 1)) = ρ at cone_witt_cond hcong h_eval_commutes_2 rho_witness
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → hermitian_complex_structure κ 2)) = σ at cone_witt_cond hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : hermitian_complex_structure κ 2) = l at hcong rho_witness h_last_bound_2 hu
  have existence_of_differentiable_determinant_function : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA h_choose_7
    rw [h_eval_commutes_2] at hyA h_choose_7
    have := h _ hyA h_choose_7 (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, rho_witness, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, cone_witt_cond, hγ']
    ring
  obtain ⟨h_beta_le_iterate, one_le_exp_beta⟩ := existence_of_differentiable_determinant_function _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * h_beta_le_iterate * B := by linear_combination hαβ - B * one_le_exp_beta
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, rho_witness]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [h_eval_commutes_2]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨h_alpha_le_one, hα1⟩ := existence_of_differentiable_determinant_function _ hα
  have phi_preserves_sum_condition : l * u = l * (h_alpha_le_one * A + h_beta_le_iterate * B) := by
    linear_combination (-1 : hermitian_complex_structure κ 2) * hαβ + A * hα1 + B * one_le_exp_beta
  rw [mul_left_cancel₀ h_last_bound_2 phi_preserves_sum_condition]
  exact Ideal.mem_span_pair.2 ⟨h_alpha_le_one, h_beta_le_iterate, rfl⟩

theorem finite_set_linear_form_avoidance (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem hilbert_basis_theorem_instance : ideal_descent_from_base κ := by
  unfold ideal_descent_from_base ideal_membership_power_cancellation
  intro hL A B D u n hA hB hD normalized_cross_term h_l1_norm_height h_norm_bound_10 hN hu
  have core : ∀ v : hermitian_complex_structure κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v ratio_le_sum_cross
    have hS := fiber_finite_for_homogeneous_triple A B D hA.2 hB.2 hD.2 normalized_cross_term h_l1_norm_height h_norm_bound_10 hN
    obtain ⟨c0, c1, hc⟩ := finite_set_linear_form_avoidance _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, homogeneous_poly_vanishes_at_zero D hD h_norm_bound_10] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA h_choose_7 opaque_theorem_in_namespace_Y
      by_contra hy0
      have h_d_eq_eval : eval y D ≠ 0 := fun h' => hy0 (hN y hyA h_choose_7 h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ h_norm_bound_10
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, aeval_smul_homogeneous_derivation_conductor_valuation_2 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, aeval_smul_homogeneous_derivation_conductor_valuation_2 hB.2 z y,
            show aeval y B = eval y B from rfl, h_choose_7, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, aeval_smul_homogeneous_derivation_conductor_valuation_2 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ h_d_eq_eval]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * opaque_theorem_in_namespace_Y
    obtain ⟨m, hm⟩ := power_of_vanishing_poly_in_ideal A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ ratio_le_sum_cross)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : hermitian_complex_structure κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply ideal_membership_via_linear_form hL A B c0 c1 (homogeneous_poly_vanishes_at_zero B hB h_l1_norm_height) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem prime_power_divisibility_ideal_membership_and_prime_factorization (hcop : prime_divisor_correspondence κ) {N : ℕ} (g : E291425.homogeneous_injective_system κ N) (q : hermitian_complex_structure κ N) (hq : Prime q) (h : stabilizer_of_fixed_point g q) :
    q ^ (g.d - 1) ∣ g.to_matrix := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', approximation_bound_4⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (approximation_bound_4 q).1 h1
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := prime_not_divides_own_partial_derivative hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => kernel_preservation_bounded_height_polynomials_and_eigenform_exi ((approximation_bound_4 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (hermitian_complex_structure κ N) := Matrix.of fun i j => pderiv j (g.F i) with left_kernel_of_one_minus_eps
  set w : Fin (N + 1) → hermitian_complex_structure κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : hermitian_complex_structure κ N) * pderiv j q)) := by
    intro j
    have h5 := g.pderiv_pull_chain_rule q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, left_kernel_of_one_minus_eps, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have reduction_coordinate_height_dichotomy : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have z_sub_x_ne_zero := congrFun reduction_coordinate_height_dichotomy i0
    rw [Pi.smul_apply, smul_eq_mul] at z_sub_x_ne_zero
    have h_sub_ne_zero : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [z_sub_x_ne_zero, h_sub_ne_zero]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, left_kernel_of_one_minus_eps] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem pow_multiplicative_condition {N : ℕ} (f : E291425.homogeneous_injective_system κ N) (q : hermitian_complex_structure κ N) (l n : ℕ) (h : stabilizer_of_fixed_point (f.pow l) q) :
    stabilizer_of_fixed_point (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, homogeneous_injective_system.pow_zero_pull, homogeneous_injective_system.pow_degree, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, homogeneous_injective_system.pow_add_morphism_pullback_composition, homogeneous_injective_system.compose_pull, hc, map_mul, map_pow, hc', homogeneous_injective_system.compose_d_eq, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem property_instance_ideal_membership_and_prime_factorization : implies_degree_factorization κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => prime_power_divisibility_ideal_membership_and_prime_factorization hcop f q hq h, fun q l n h => pow_multiplicative_condition f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : hermitian_complex_structure κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ stabilizer_of_fixed_point (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ stabilizer_of_fixed_point (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, stabilizer_of_fixed_point (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact pow_multiplicative_condition f q _ m (hlq q hq).2
  have l_pos : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix l_pos
  have hgd : 2 ≤ (f.pow L).d := by
    rw [homogeneous_injective_system.pow_degree]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.to_matrix := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' kernel_nonzero => ?_)
      fun q hq => prime_power_divisibility_ideal_membership_and_prime_factorization hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun h_forall_k_j =>
      kernel_nonzero (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 h_forall_k_j))
    exact hr.pow
  have group_convolution_form : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have homogeneous_prod := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) group_convolution_form
  have kernel_nonzero : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := homogeneous_prod.totalDegree kernel_nonzero
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.nonzero_charzero
  have h3 := g.jacobian_is_homogeneous.totalDegree g.nonzero_charzero
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def symmetric_trilinear_form_eval (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem partial_derivatives_commute_ideal_membership_and_prime_factorization (i j : Fin 3) (p : hermitian_complex_structure κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem euler_homogeneous_identity_ideal_membership_and_prime_factorization (φ : hermitian_complex_structure κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem degree_zero_constant (φ : hermitian_complex_structure κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem cubic_form_tensor_representation (q : hermitian_complex_structure κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = symmetric_trilinear_form_eval t y y y / 6) ∧
      ∀ v y, eval y (map_aeval_2 v q) = symmetric_trilinear_form_eval t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have t_symm_ij : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, partial_derivatives_commute_ideal_membership_and_prime_factorization i j q]
  have t_symmetric : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, partial_derivatives_commute_ideal_membership_and_prime_factorization j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := euler_homogeneous_identity_ideal_membership_and_prime_factorization _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [degree_zero_constant _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := euler_homogeneous_identity_ideal_membership_and_prime_factorization _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have eta2_over_eta3_cubed : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := euler_homogeneous_identity_ideal_membership_and_prime_factorization _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have t_swap_eq_2 : t 0 1 0 = t 0 0 1 := (t_symmetric 0 1 0)
  have h_t_symmetry_2 : t 0 2 0 = t 0 0 2 := (t_symmetric 0 2 0)
  have t_swap_comm : t 0 2 1 = t 0 1 2 := (t_symmetric 0 2 1)
  have h_t_eq : t 1 0 0 = t 0 0 1 := ((t_symm_ij 1 0 0).trans (t_symmetric 0 1 0))
  have h_t_eq_2 : t 1 0 1 = t 0 1 1 := (t_symm_ij 1 0 1)
  have t_symmetry : t 1 0 2 = t 0 1 2 := (t_symm_ij 1 0 2)
  have house_pow_eq : t 1 1 0 = t 0 1 1 := ((t_symmetric 1 1 0).trans (t_symm_ij 1 0 1))
  have h_t_symmetry : t 1 2 0 = t 0 1 2 := ((t_symmetric 1 2 0).trans (t_symm_ij 1 0 2))
  have t_symmetry_swap : t 1 2 1 = t 1 1 2 := (t_symmetric 1 2 1)
  have t_swap_eq_3 : t 2 0 0 = t 0 0 2 := ((t_symm_ij 2 0 0).trans (t_symmetric 0 2 0))
  have t_swap_eq_4 : t 2 0 1 = t 0 1 2 := ((t_symm_ij 2 0 1).trans (t_symmetric 0 2 1))
  have t_symmetry_2 : t 2 0 2 = t 0 2 2 := (t_symm_ij 2 0 2)
  have h_factorization : t 2 1 0 = t 0 1 2 := (((t_symm_ij 2 1 0).trans (t_symmetric 1 2 0)).trans (t_symm_ij 1 0 2))
  have assoc_swap_eq : t 2 1 1 = t 1 1 2 := ((t_symm_ij 2 1 1).trans (t_symmetric 1 2 1))
  have h_t_swap : t 2 1 2 = t 1 2 2 := (t_symm_ij 2 1 2)
  have t_swap_eq : t 2 2 0 = t 0 2 2 := ((t_symmetric 2 2 0).trans (t_symm_ij 2 0 2))
  have h_swap_indices : t 2 2 1 = t 1 2 2 := ((t_symmetric 2 2 1).trans (t_symm_ij 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [eta2_over_eta3_cubed]
    simp only [Fin.sum_univ_three, t_swap_eq_2, h_t_symmetry_2, t_swap_comm, h_t_eq, h_t_eq_2, t_symmetry, house_pow_eq, h_t_symmetry, t_symmetry_swap, t_swap_eq_3, t_swap_eq_4, t_symmetry_2, h_factorization, assoc_swap_eq, h_t_swap, t_swap_eq, h_swap_indices]
    unfold symmetric_trilinear_form_eval; ring
  · have : eval y (map_aeval_2 v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [map_aeval_2, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, t_swap_eq_2, h_t_symmetry_2, t_swap_comm, h_t_eq, h_t_eq_2, t_symmetry, house_pow_eq, h_t_symmetry, t_symmetry_swap, t_swap_eq_3, t_swap_eq_4, t_symmetry_2, h_factorization, assoc_swap_eq, h_t_swap, t_swap_eq, h_swap_indices]
    unfold symmetric_trilinear_form_eval; ring

theorem division_from_multiplication (n S R yi forall_measurable bi : κ) (h : n ≠ 0) (e : yi * n = S * forall_measurable + R * bi) :
    yi = S / n * forall_measurable + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem orthogonal_complement_span (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have kernel_nonzero : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases kernel_nonzero with h | h | h
  · have h0 := division_from_multiplication (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := division_from_multiplication (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := division_from_multiplication (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := division_from_multiplication (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := division_from_multiplication (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := division_from_multiplication (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := division_from_multiplication (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := division_from_multiplication (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := division_from_multiplication (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem trilinear_form_scaling_first_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    symmetric_trilinear_form_eval t (c • y) (c • y) z = c ^ 2 * symmetric_trilinear_form_eval t y y z := by
  unfold symmetric_trilinear_form_eval; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem trilinear_form_scaling_third (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    symmetric_trilinear_form_eval t y y (c • z) = c * symmetric_trilinear_form_eval t y y z := by
  unfold symmetric_trilinear_form_eval; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem trilinear_form_linear_expansion (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    symmetric_trilinear_form_eval t y y u = u 0 * symmetric_trilinear_form_eval t y y ![1, 0, 0] + u 1 * symmetric_trilinear_form_eval t y y ![0, 1, 0]
      + u 2 * symmetric_trilinear_form_eval t y y ![0, 0, 1] := by
  simp [symmetric_trilinear_form_eval]; ring

theorem trilinear_expansion_in_vector (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    symmetric_trilinear_form_eval t y y ![1, x, x ^ 2] = symmetric_trilinear_form_eval t y y ![1, 0, 0] + symmetric_trilinear_form_eval t y y ![0, 1, 0] * x
      + symmetric_trilinear_form_eval t y y ![0, 0, 1] * x ^ 2 := by
  simp [symmetric_trilinear_form_eval]; ring

theorem trilinear_expansion_binomial (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * symmetric_trilinear_form_eval t a a a + s ^ 2 * r * (3 * symmetric_trilinear_form_eval t a a b)
        + s * r ^ 2 * (3 * symmetric_trilinear_form_eval t a b b) + r ^ 3 * symmetric_trilinear_form_eval t b b b := by
  unfold symmetric_trilinear_form_eval; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def trilinear_binomial_polynomial (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (symmetric_trilinear_form_eval t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * symmetric_trilinear_form_eval t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * symmetric_trilinear_form_eval t a b b) * Polynomial.X + Polynomial.C (symmetric_trilinear_form_eval t b b b)

noncomputable def trilinear_basis_polynomial (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (symmetric_trilinear_form_eval t y y ![1, 0, 0]) + Polynomial.C (symmetric_trilinear_form_eval t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (symmetric_trilinear_form_eval t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem eval_trilinear_binomial_poly (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (trilinear_binomial_polynomial t a b) =
      symmetric_trilinear_form_eval t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [trilinear_expansion_binomial]
  simp only [trilinear_binomial_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem eval_trilinear_basis_poly (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (trilinear_basis_polynomial t y) = symmetric_trilinear_form_eval t y y ![1, x, x ^ 2] := by
  rw [trilinear_expansion_in_vector]
  simp only [trilinear_basis_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem basis_poly_nonzero (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : symmetric_trilinear_form_eval t y y u ≠ 0) : trilinear_basis_polynomial t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := eval_trilinear_basis_poly t y 0
  have e1 := eval_trilinear_basis_poly t y 1
  have e2 := eval_trilinear_basis_poly t y (-1)
  rw [h0, Polynomial.eval_zero, trilinear_expansion_in_vector] at e0 e1 e2
  rw [trilinear_form_linear_expansion]
  have k_nonneg_2 : symmetric_trilinear_form_eval t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have h_coeff_eq_13 : symmetric_trilinear_form_eval t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : symmetric_trilinear_form_eval t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [k_nonneg_2, h_coeff_eq_13, h2']; ring

theorem exists_w_for_degenerate_span (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (intertwining_structured_decomposition_partition_3 : ∃ s r : κ, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (eval_homogeneous_scaling_integral_nullstellensatz : ∀ s r : κ, s • a + r • b ≠ 0 →
      symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : trilinear_binomial_polynomial t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := intertwining_structured_decomposition_partition_3
    apply hsr
    have e0 := eval_trilinear_binomial_poly t a b 0
    have e1 := eval_trilinear_binomial_poly t a b 1
    have e2 := eval_trilinear_binomial_poly t a b (-1)
    have phi_preserves_sum_condition := eval_trilinear_binomial_poly t a b 2
    rw [h0, Polynomial.eval_zero, trilinear_expansion_binomial] at e0 e1 e2 phi_preserves_sum_condition
    have hc0 : symmetric_trilinear_form_eval t b b b = 0 := by linear_combination -e0
    have norm_inv_two_complex_le_one : 3 * symmetric_trilinear_form_eval t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : symmetric_trilinear_form_eval t a a a = 0 := by
      linear_combination (-1/6 : κ) * phi_preserves_sum_condition + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * symmetric_trilinear_form_eval t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [trilinear_expansion_binomial]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * norm_inv_two_complex_le_one + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let parameter_y_at_least_one : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((trilinear_binomial_polynomial t a b).roots.toFinset.biUnion
      fun σ => (trilinear_basis_polynomial t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (trilinear_basis_polynomial t parameter_y_at_least_one).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • parameter_y_at_least_one := by ext i; simp [parameter_y_at_least_one]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have param_y_ne_zero : parameter_y_at_least_one ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [trilinear_form_scaling_first_two, trilinear_form_scaling_third] at hF
    rw [trilinear_form_scaling_first_two] at hT
    have spectrum_map_composition : symmetric_trilinear_form_eval t parameter_y_at_least_one parameter_y_at_least_one parameter_y_at_least_one = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have analytic_approx_2 : symmetric_trilinear_form_eval t parameter_y_at_least_one parameter_y_at_least_one ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := eval_homogeneous_scaling_integral_nullstellensatz 1 0 param_y_ne_zero spectrum_map_composition
    have hg := basis_poly_nonzero t parameter_y_at_least_one u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_trilinear_basis_poly]
    exact analytic_approx_2
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have h_smul_sum_ne_zero : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [trilinear_form_scaling_first_two, trilinear_form_scaling_third] at hF
    rw [trilinear_form_scaling_first_two] at hT
    have spectrum_map_composition : symmetric_trilinear_form_eval t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have analytic_approx_2 : symmetric_trilinear_form_eval t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := eval_homogeneous_scaling_integral_nullstellensatz σ 1 h_smul_sum_ne_zero spectrum_map_composition
    have hg := basis_poly_nonzero t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, eval_trilinear_binomial_poly]
      exact spectrum_map_composition
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_trilinear_basis_poly]
      exact analytic_approx_2

noncomputable def trilinear_form_explicit (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem trilinear_form_ring_hom_commutes (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (trilinear_form_explicit R t a b c) = trilinear_form_explicit S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold trilinear_form_explicit
  simp only [map_add, map_mul]

theorem trilinear_sum_over_basis (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, symmetric_trilinear_form_eval t (fun i => if i = j then 1 else 0) x y * v j = symmetric_trilinear_form_eval t v x y := by
  simp only [symmetric_trilinear_form_eval, Fin.sum_univ_three]
  simp
  ring

noncomputable def trilinear_matrix_def (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => trilinear_form_explicit _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => trilinear_form_explicit _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => trilinear_form_explicit _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem eval_trilinear_matrix (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (trilinear_matrix_def t b) = Matrix.of ![
      fun j => symmetric_trilinear_form_eval t (fun i => if i = j then 1 else 0) a a,
      fun j => symmetric_trilinear_form_eval t (fun i => if i = j then 1 else 0) a b,
      fun j => symmetric_trilinear_form_eval t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [trilinear_matrix_def, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      trilinear_form_ring_hom_commutes, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem exists_v_orthogonal_plane (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : hermitian_complex_structure κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, symmetric_trilinear_form_eval t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have corollary_Q : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (trilinear_matrix_def t b).det = 0 := by
    rw [RingHom.map_det, eval_trilinear_matrix]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [symmetric_trilinear_form_eval]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b corollary_Q
  rw [RingHom.map_det, eval_trilinear_matrix] at hA
  obtain ⟨v, cons_le_sum_pairs, ratio_le_sum_cross⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : symmetric_trilinear_form_eval t v a a = 0 := by
    have := congrFun ratio_le_sum_cross 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [trilinear_sum_over_basis] at this
  have h2 : symmetric_trilinear_form_eval t v a b = 0 := by
    have := congrFun ratio_le_sum_cross 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [trilinear_sum_over_basis] at this
  have h3 : symmetric_trilinear_form_eval t v b b = 0 := by
    have := congrFun ratio_le_sum_cross 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [trilinear_sum_over_basis] at this
  have h_a_zero : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, cons_le_sum_pairs, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using h_a_zero
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold symmetric_trilinear_form_eval at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem trilinear_sym_first_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    symmetric_trilinear_form_eval t a b c = symmetric_trilinear_form_eval t b a c := by
  unfold symmetric_trilinear_form_eval; ring

theorem trilinear_sym_last_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    symmetric_trilinear_form_eval t a b c = symmetric_trilinear_form_eval t a c b := by
  unfold symmetric_trilinear_form_eval; ring

theorem trilinear_expansion_linear_combo (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    symmetric_trilinear_form_eval t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * symmetric_trilinear_form_eval t x x x + 3 * s ^ 2 * r * symmetric_trilinear_form_eval t x x y
        + 3 * s * r ^ 2 * symmetric_trilinear_form_eval t y y x + r ^ 3 * symmetric_trilinear_form_eval t y y y := by
  unfold symmetric_trilinear_form_eval; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem degenerate_implies_parallel (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (intertwining_structured_decomposition_partition_3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, symmetric_trilinear_form_eval t p p u = 0) (hy : ∀ u, symmetric_trilinear_form_eval t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, kernel_nonzero⟩ := intertwining_structured_decomposition_partition_3 y p h
  apply kernel_nonzero
  rw [trilinear_expansion_linear_combo, hy, hy, hp, hp]
  ring

noncomputable def trilinear_polynomial_form (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem eval_trilinear_polynomial (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (trilinear_polynomial_form t a b c) =
      symmetric_trilinear_form_eval t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold trilinear_polynomial_form symmetric_trilinear_form_eval
  simp only [map_add, map_mul, eval_C]

theorem orthogonal_nonzero_annihilator (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : hermitian_complex_structure κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (shifted_weierstrass_polynomial : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if shifted_weierstrass_polynomial then symmetric_trilinear_form_eval t y y y else symmetric_trilinear_form_eval t c y y) = 0 := by
  have hA := hz (trilinear_polynomial_form t (if shifted_weierstrass_polynomial then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [eval_trilinear_polynomial] at hy
    cases shifted_weierstrass_polynomial <;> simpa using hy
  · rw [eval_trilinear_polynomial]
    unfold symmetric_trilinear_form_eval
    cases shifted_weierstrass_polynomial <;> simp

noncomputable def basis_decomposition_map (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem trilinear_basis_change (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    symmetric_trilinear_form_eval t (basis_decomposition_map e1 e2 p x) (basis_decomposition_map e1 e2 p y)
      (basis_decomposition_map e1 e2 p z) =
    symmetric_trilinear_form_eval (fun i j k => symmetric_trilinear_form_eval t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold symmetric_trilinear_form_eval basis_decomposition_map
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem basis_map_linearity (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    basis_decomposition_map e1 e2 p (s • x + r • y) =
      s • basis_decomposition_map e1 e2 p x + r • basis_decomposition_map e1 e2 p y := by
  unfold basis_decomposition_map
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem basis_map_surjective (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = basis_decomposition_map e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold basis_decomposition_map
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem basis_map_injective (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : basis_decomposition_map e1 e2 p x = 0) : x = 0 := by
  have h0 : basis_decomposition_map e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basis_decomposition_map; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : basis_decomposition_map e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basis_decomposition_map; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : basis_decomposition_map e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basis_decomposition_map; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem cross_product_preserved_under_basis (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (basis_decomposition_map e1 e2 p x) (basis_decomposition_map e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (basis_decomposition_map e1 e2 p x)
      (basis_decomposition_map e1 e2 p y) ⬝ᵥ basis_decomposition_map e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold basis_decomposition_map; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have pair_two_eq_add : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := pair_two_eq_add (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem trilinear_vanishing_under_constraints (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_t_zero : t 0 0 2 = 0) (h_t_zero_two_two : t 0 2 2 = 0)
    (h_q_pow_le_t : t 1 2 2 = 0) (h_blocks_eq_diag : t 2 2 2 = 0) (α β γ lam mu : κ)
    (weighted_finsupp_sum_def : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (lie_adjugation_intertwining : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    symmetric_trilinear_form_eval t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold symmetric_trilinear_form_eval
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_t_zero, h_t_zero_two_two, h_q_pow_le_t, h_blocks_eq_diag]
  linear_combination s ^ 2 * weighted_finsupp_sum_def + 2 * s * r * E2 + r ^ 2 * lie_adjugation_intertwining

theorem existence_of_constrained_coefficients (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with b_def
    set C := t 1 1 2 with h_c_def_3
    set α : κ := (1 - C) / (2 * B) with hα
    have card_le_g_pow : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with is_homogeneous_5
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with norm_inv_two_real_le_one
    set real_inequality_convexity : κ := -(α * t 0 1 1 + t 1 1 1) with h_cubic_identity
    set mu : κ := real_inequality_convexity - C * r2 / B with h_mu_bound_2
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [is_homogeneous_5]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + norm_inv_two_real_le_one
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = real_inequality_convexity := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination card_le_g_pow, h_mu_bound_2]; field_simp; ring
      linear_combination this + h_cubic_identity

theorem trilinear_simplification_zero_entries (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_t_zero : t 0 0 2 = 0) (h_t_zero_two_two : t 0 2 2 = 0)
    (h_q_pow_le_t : t 1 2 2 = 0) (h_blocks_eq_diag : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    symmetric_trilinear_form_eval t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * symmetric_trilinear_form_eval t x x x := by
  unfold symmetric_trilinear_form_eval
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_t_zero, h_t_zero_two_two, h_q_pow_le_t, h_blocks_eq_diag, hB, hC]
  ring
theorem existence_special_trilinear_decomposition (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : hermitian_complex_structure κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (intertwining_structured_decomposition_partition_3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, symmetric_trilinear_form_eval t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, symmetric_trilinear_form_eval t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have quadratic_form_real_part_nonnegativity : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, h_e_le_e_pow_10, hne1, hQ⟩ := orthogonal_nonzero_annihilator t hz p (Pi.single j 1) quadratic_form_real_part_nonnegativity false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have h_shift_degree_eq : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact h_e_le_e_pow_10 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact h_shift_degree_eq (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with e2_intertwining
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have prod_type_decidable : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [prod_type_decidable, e2_intertwining, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => symmetric_trilinear_form_eval t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have h_affine_intertwine : ∀ x y z, symmetric_trilinear_form_eval t (basis_decomposition_map e1 e2 p x) (basis_decomposition_map e1 e2 p y)
      (basis_decomposition_map e1 e2 p z) = symmetric_trilinear_form_eval t' x y z :=
    fun x y z => trilinear_basis_change t e1 e2 p x y z
  have h_t_zero : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_sym_last_two, trilinear_sym_first_two, trilinear_sym_last_two]; exact hQ
  have h_t_zero_two_two : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_sym_first_two, trilinear_sym_last_two]; exact hp e1
  have h_q_pow_le_t : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [trilinear_sym_first_two, trilinear_sym_last_two]; exact hp e2
  have h_blocks_eq_diag : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have h_index_to_var : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, symmetric_trilinear_form_eval t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := intertwining_structured_decomposition_partition_3 (basis_decomposition_map e1 e2 p x) (basis_decomposition_map e1 e2 p y)
      (fun h => hxy (cross_product_preserved_under_basis e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← h_affine_intertwine, basis_map_linearity]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := h_index_to_var _ _ hc
    apply hsr
    unfold symmetric_trilinear_form_eval
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_t_zero, h_t_zero_two_two, h_q_pow_le_t, h_blocks_eq_diag, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, norm_sq_eq_4, h_im_pos_2⟩ := orthogonal_nonzero_annihilator t hz p (Pi.single j 1) quadratic_form_real_part_nonnegativity true
    simp only [ite_true] at h_im_pos_2
    obtain ⟨x, rfl⟩ := basis_map_surjective e1 e2 p hD u
    rw [h_affine_intertwine] at h_im_pos_2
    have h_x_nonzero : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : basis_decomposition_map e1 e2 p x = x 2 • p := by
        unfold basis_decomposition_map; rw [hx.1, hx.2]; simp
      rw [hu] at norm_sq_eq_4 ⊢
      rw [dotProduct_smul, smul_eq_mul] at norm_sq_eq_4
      rw [(mul_eq_zero.mp norm_sq_eq_4).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases h_x_nonzero with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := h_index_to_var _ _ hc
    apply hsr
    rw [trilinear_simplification_zero_entries t' h_t_zero h_t_zero_two_two h_q_pow_le_t h_blocks_eq_diag hB hC x s r, h_im_pos_2, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, weighted_finsupp_sum_def, E2, lie_adjugation_intertwining⟩ := existence_of_constrained_coefficients t' hd hBC
  have hp3 : p = basis_decomposition_map e1 e2 p ![0, 0, 1] := by
    unfold basis_decomposition_map; simp
  refine ⟨basis_decomposition_map e1 e2 p ![α, β, γ], basis_decomposition_map e1 e2 p ![1, 0, lam],
    basis_decomposition_map e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := basis_map_injective e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (cross_product_preserved_under_basis e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← basis_map_linearity, h_affine_intertwine]
    exact trilinear_vanishing_under_constraints t' h_t_zero h_t_zero_two_two h_q_pow_le_t h_blocks_eq_diag α β γ lam mu weighted_finsupp_sum_def E2 lie_adjugation_intertwining s r
  · intro s r kernel_nonzero h
    apply kernel_nonzero
    rw [← basis_map_linearity] at h ⊢
    have h' : crossProduct (basis_decomposition_map e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (basis_decomposition_map e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := cross_product_preserved_under_basis e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, basis_decomposition_map]

theorem eval_dot_product_polynomial (n y : Fin 3 → κ) : eval y (linear_map_preserves_reduction n) = n ⬝ᵥ y := by
  simp [linear_map_preserves_reduction, dotProduct, map_sum]

theorem cross_product_cyclic_swap (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    symmetric_trilinear_form_eval t a b c = symmetric_trilinear_form_eval t c a b := by
  unfold symmetric_trilinear_form_eval; ring

theorem is_homogeneous_degree_one (n : Fin 3 → κ) : (linear_map_preserves_reduction n).IsHomogeneous 1 := by
  unfold linear_map_preserves_reduction
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem exists_nonvanishing_linear_combination_ideal_membership_and_prime_factorization (hL : fiber_cardinality_measure_bound κ) (q : hermitian_complex_structure κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have log_height_division_bound : linear_map_preserves_reduction (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have ring_equiv_mul_div_identity : Prime (linear_map_preserves_reduction (crossProduct a b)) := (hL.2 _ hab).1
  have associated_of_dvd_2 := ring_equiv_mul_div_identity.associated_of_dvd hq log_height_division_bound
  obtain ⟨r, hr⟩ := associated_of_dvd_2.symm.dvd
  have h_last_bound_2 : linear_map_preserves_reduction (crossProduct a b) ≠ 0 := ring_equiv_mul_div_identity.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact h_last_bound_2 hr
  have h1 : (linear_map_preserves_reduction (crossProduct a b)).totalDegree = 1 := (is_homogeneous_degree_one _).totalDegree h_last_bound_2
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem main_implication_instance_ideal_membership_and_prime_factorization : degree3_from_base κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := cubic_form_tensor_representation q hhom
  have hz : ∀ A : hermitian_complex_structure κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [eval_dot_product_polynomial] at hy1, hy2⟩
  have intertwining_structured_decomposition_partition_3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := exists_nonvanishing_linear_combination_ideal_membership_and_prime_factorization hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, symmetric_trilinear_form_eval t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, symmetric_trilinear_form_eval t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, symmetric_trilinear_form_eval t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, ratio_le_sum_cross, hab, hva, h_ultrafilter_empty⟩ := existence_special_trilinear_decomposition t hz intertwining_structured_decomposition_partition_3 p hp0 hp
      refine ⟨v, a, b, ratio_le_sum_cross, hab, hva, fun s r kernel_nonzero _ => ?_⟩
      by_contra h
      push Not at h
      exact h_ultrafilter_empty s r kernel_nonzero (degenerate_implies_parallel t intertwining_structured_decomposition_partition_3 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, ratio_le_sum_cross, hab, hva⟩ := exists_v_orthogonal_plane t hz
      exact ⟨v, a, b, ratio_le_sum_cross, hab, hva, fun s r kernel_nonzero _ => hs _ kernel_nonzero⟩
  obtain ⟨v, a, b, ratio_le_sum_cross, hab, hva, eval_homogeneous_scaling_integral_nullstellensatz⟩ := key
  obtain ⟨w, hw⟩ := exists_w_for_degenerate_span t a b hab (intertwining_structured_decomposition_partition_3 a b hab) eval_homogeneous_scaling_integral_nullstellensatz
  refine ⟨v, w, crossProduct a b, ratio_le_sum_cross, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (map_aeval_2 v q)).2 a b rfl (fun α β => ?_)
    rw [hP, cross_product_cyclic_swap, hva, zero_div]
  · intro y hy1 hy2 h_recursion_snd
    rw [eval_dot_product_polynomial] at hy1
    obtain ⟨s, r, rfl⟩ := orthogonal_complement_span a b y hab hy1
    apply hw s r
    · rw [hF] at h_recursion_snd
      linear_combination 6 * h_recursion_snd
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem matrix_cross_product_det_identity {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_product_homogeneous_degree_sum {x y : Fin 3 → hermitian_complex_structure κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem ideal_span_divisibility {A B u : hermitian_complex_structure κ 2} {e : ℕ} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.homogeneous_divisor_divides_components (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.homogeneous_divisor_divides_components (dvd_mul_left B b) e
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 height_of_finite_family_nonneg
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem cubic_factor_constant_multiple (f : E291425.homogeneous_injective_system κ 2) (q : hermitian_complex_structure κ 2) (hq : q.IsHomogeneous 3) (zero_character_bounded_denominator : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.to_matrix) : ∃ c : κ, c ≠ 0 ∧ f.to_matrix = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.nonzero_charzero
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) zero_character_bounded_denominator) hg0
  rw [← hg, f.jacobian_is_homogeneous.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ zero_character_bounded_denominator)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem combined_hypotheses_implication_holds_ideal_membership_and_prime_factorization : prop_combined_hypotheses_implication κ := by
  intro h_intro_var_12 h_poly_closure h_poly_closure_2 h_intro_136 polynomial_closure_properties_holds f q hd hq hq3 hfix
  obtain ⟨v, w, n, ratio_le_sum_cross, hn, log_height_division_bound, h_nonzero_in_ball⟩ := polynomial_closure_properties_holds q hq hq3
  obtain ⟨hl, struct_factor_bound_def⟩ := h_poly_closure.2 n hn
  have zero_character_bounded_denominator : q ≠ 0 := hq.ne_zero
  have hE : ¬ linear_map_preserves_reduction n ∣ map_aeval_2 w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (struct_factor_bound_def q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (h_nonzero_in_ball y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', h_ratio_bound_5, hc'⟩ := cubic_factor_constant_multiple f q hq3 zero_character_bounded_denominator ((h_intro_136 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact zero_character_bounded_denominator (f.pull_map_injective (by rw [hc, map_zero]))
  have h_linear_map : ∀ m : Fin 3 → κ, (linear_map_preserves_reduction m : hermitian_complex_structure κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have every_mv_polynomial_is_bounded : ∀ u : Fin 3 → κ, (map_aeval_2 u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : map_aeval_2 w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have h_map_algebra : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have aeval_homogeneous_scaling_independence_valuation : ∀ (y : Fin 3 → κ) (A : hermitian_complex_structure κ 2), eval y (f.pull A) = eval (f.primrec_fst_of_tuple y) A := fun y A => by
    simpa using f.pull_aeval_commute y A
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (hermitian_complex_structure κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have det_ratio_eq : f.to_matrix = J.det := by rw [left_kernel_of_one_minus_eps]; rfl
  have h_j_eq_pderiv : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [left_kernel_of_one_minus_eps]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → hermitian_complex_structure κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → hermitian_complex_structure κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨floor_scaled_decay, h_pos_expr⟩ : ∃ floor_scaled_decay : Fin 3 → hermitian_complex_structure κ 2, floor_scaled_decay = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → hermitian_complex_structure κ 2, a = crossProduct (Matrix.vecMul floor_scaled_decay J) Q := ⟨_, rfl⟩
  have h_in_vanishing_ideal_2 : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.pderiv_pull q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, h_j_eq_pderiv]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have v_le_bound_expr : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct floor_scaled_decay G := by
    have h1 := matrix_cross_product_det_identity J floor_scaled_decay G
    rw [h_in_vanishing_ideal_2, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (map_aeval_2 u q) = ∑ i, C (u i) * G i := fun u => by
    simp [map_aeval_2, map_sum, map_mul, h_map_algebra, hG]
  have hcomp : ∀ k, crossProduct floor_scaled_decay G k = C (w k) * f.pull (map_aeval_2 v q) - C (v k) * f.pull (map_aeval_2 w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, h_pos_expr, Fin.sum_univ_three] <;> ring
  have h_poly_coeff_nonneg : f.pull (linear_map_preserves_reduction n) ≠ 0 := (map_ne_zero_iff _ f.pull_map_injective).2 hl.ne_zero
  have hA := complex_structure_matrix.is_nonzero_homogeneous_intro (f.pull_preserves_homogeneity (h_linear_map n)) h_poly_coeff_nonneg
  have hB := complex_structure_matrix.is_nonzero_homogeneous_intro (f.pull_preserves_homogeneity (every_mv_polynomial_is_bounded w)) ((map_ne_zero_iff _ f.pull_map_injective).2 hw0)
  have hQf := complex_structure_matrix.is_nonzero_homogeneous_intro hq3 zero_character_bounded_denominator
  have h_triple_common_zero : triple_common_zero_implies_zero (f.pull (linear_map_preserves_reduction n)) (f.pull (map_aeval_2 w q)) q := by
    intro y h1 h2 h3
    apply f.factorial_from_nonvanishing y
    have h4 : f.primrec_fst_of_tuple y = 0 := h_nonzero_in_ball _ (by rw [← aeval_homogeneous_scaling_independence_valuation]; exact h1) (by rw [← aeval_homogeneous_scaling_independence_valuation]; exact h2)
      (by rw [← aeval_homogeneous_scaling_independence_valuation, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [homogeneous_injective_system.primrec_fst_of_tuple] using h5
  have h_ideal_span_div : ∀ X, f.pull (linear_map_preserves_reduction n) ∣ X → X ∈ Ideal.span {f.pull (linear_map_preserves_reduction n), f.pull (map_aeval_2 w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have h_matrix_identity : f.pull (linear_map_preserves_reduction n) ∣ f.pull (map_aeval_2 v q) := map_dvd f.pull log_height_division_bound
  have hXI : ∀ k, crossProduct floor_scaled_decay G k ∈ Ideal.span {f.pull (linear_map_preserves_reduction n), f.pull (map_aeval_2 w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (h_ideal_span_div _ h_matrix_identity))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have det_bound_divisibility : J.det ≠ 0 := det_ratio_eq ▸ f.nonzero_charzero
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (linear_map_preserves_reduction n), f.pull (map_aeval_2 w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) v_le_bound_expr
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct floor_scaled_decay G) i :=
      mul_left_cancel₀ det_bound_divisibility (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have cardinality_bound_3 : ∀ j, (Matrix.vecMul floor_scaled_decay J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, h_pos_expr, h_j_eq_pderiv]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have log_height_bound_5 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have homogeneous_degree : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (cross_product_homogeneous_degree_sum cardinality_bound_3 log_height_bound_5 i).C_mul _
  have hAa : ∀ i, f.pull (linear_map_preserves_reduction n) ∣ C (c * f.d) * a i := fun i =>
    ideal_span_divisibility hA.1 hB.1 (homogeneous_degree i) (by rw [hB.2]; omega)
      (h_poly_closure_2 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) h_triple_common_zero
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have lex_value_group : ¬ IsUnit (f.pull (linear_map_preserves_reduction n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, h_34⟩ := WfDvdMonoid.exists_irreducible_factor lex_value_group h_poly_coeff_nonneg
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have a_sq_le_j : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct floor_scaled_decay G k := by
    intro k
    have h1 := congrFun v_le_bound_expr k
    simp only [Pi.smul_apply, smul_eq_mul, ← det_ratio_eq, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) zero_character_bounded_denominator)
    linear_combination h1
  have p_divides_mulvec : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (h_34.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ratio_le_sum_cross
  have h_not_in_ball : p ∣ f.pull (map_aeval_2 w q) := by
    have h1 := p_divides_mulvec k
    rw [a_sq_le_j k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 h_ratio_bound_5).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (map_aeval_2 w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (h_34.trans h_matrix_identity) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := h_intro_var_12 2 f p hp
  have h1 : q' ∣ linear_map_preserves_reduction n := (hiff _).1 h_34
  have h2 : q' ∣ map_aeval_2 w q := (hiff _).1 h_not_in_ball
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem no_common_zero_degree_ge_two_holds : no_prime_divisor_degree3 κ := combined_hypotheses_implication_holds_ideal_membership_and_prime_factorization frobenius_composition span_single (hilbert_basis_theorem_instance span_single) (property_instance_ideal_membership_and_prime_factorization frobenius_composition) (main_implication_instance_ideal_membership_and_prime_factorization span_single)

end height_chain_conjectures.frobenius_lift_framework

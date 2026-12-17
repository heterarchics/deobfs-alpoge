module
public import Proofs.cone_transcendence
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.coefficient_bound_shift

open MvPolynomial

variable {n : ℕ}

def shift (R : Type) [CommRing R] (c : Fin (n + 2) → ℤ) :
    MvPolynomial (Fin (n + 2)) R →ₐ[R] MvPolynomial (Fin (n + 2)) R :=
  aeval fun i => X i + C (c i : R) * X 0

def move {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S) : Fin (n + 2) → S :=
  fun i => t i - (c i : S) * t 0

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : Fin (n + 2) → ℤ)

theorem shift_eval_add (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval t (shift R c P) = aeval (fun i => t i + (c i : S) * t 0) P := by
  have h : (aeval t).comp (shift R c) = aeval fun i => t i + (c i : S) * t 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift]
  exact DFunLike.congr_fun h P

theorem shift_move_eval_identity_coefficient_bound_shift_2 (hc : c 0 = 0) (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval (move c t) (shift R c P) = aeval t P := by
  rw [shift_eval_add, show (fun i => move c t i + (c i : S) * move c t 0) = t from
    funext fun i => by simp [move, hc]]

theorem shift_neg_eval_move (t : Fin (n + 2) → S) (P : MvPolynomial (Fin (n + 2)) R) :
    aeval t (shift R (-c) P) = aeval (move c t) P := by
  rw [shift_eval_add, show (fun i => t i + (((-c) i : ℤ) : S) * t 0) = move c t from
    funext fun i => by simp only [move, Pi.neg_apply, Int.cast_neg]; ring]

theorem shift_comp_shift_neg_right (hc : c 0 = 0) : (shift R c).comp (shift R (-c)) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [shift, hc]

theorem shift_comp_shift_neg_left (hc : c 0 = 0) : (shift R (-c)).comp (shift R c) = AlgHom.id R _ := by
  have h := shift_comp_shift_neg_right (R := R) (-c) (by simp [hc])
  rwa [neg_neg] at h

theorem integer_shift_injective (hc : c 0 = 0) : Function.Injective (shift R c) := fun P Q h => by
  have := congrArg (shift R (-c)) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, shift_comp_shift_neg_left c hc] at this

theorem shift_preserves_homogeneous {P : MvPolynomial (Fin (n + 2)) R} {m : ℕ} (hP : P.IsHomogeneous m) :
    (shift R c P).IsHomogeneous m := by
  have h := hP.aeval _ fun i => (isHomogeneous_X R i).add (isHomogeneous_C_mul_X (c i : R) 0)
  rwa [one_mul] at h

theorem shift_move_eval_identity_coefficient_bound_shift_3 (hc : c 0 = 0) (t : Fin (n + 2) → S) (p : Polynomial (MvPolynomial (Fin (n + 2)) R))
    (y : S) : (p.map (shift R c).toRingHom).eval₂ (aeval (move c t)).toRingHom y =
      p.eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => by simp [shift_move_eval_identity_coefficient_bound_shift_2 c hc]

end

theorem homogeneous_coeff_single_zero {R : Type} [CommRing R] {G : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : G.coeff (Finsupp.single 0 d) = eval (Pi.single (0 : Fin (n + 1)) (1 : R)) G := by
  classical
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro s hs kernel_nonzero
    rw [eval_monomial]
    obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hsi⟩ : ∃ i, i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hs0 : s = Finsupp.single 0 (s 0) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Ne.symm hj, hcon j hj]
      have total_coeff_degree : s.degree = d := by
        by_contra hne'
        exact mem_support_iff.mp hs (hG.coeff_eq_zero hne')
      rw [hs0, Finsupp.degree_single] at total_coeff_degree
      exact kernel_nonzero (hs0.trans (by rw [total_coeff_degree]))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_)
    simp [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hsi]
  · intro h
    rw [notMem_support_iff.mp h, monomial_zero, map_zero]

theorem shift_eval_int (c : Fin (n + 2) → ℤ) (x : Fin (n + 2) → ℤ) (P : MvPolynomial (Fin (n + 2)) ℤ) :
    eval x (shift ℤ c P) = eval (fun i => x i + c i * x 0) P := by
  have h : (eval x).comp (shift ℤ c).toRingHom = eval fun i => x i + c i * x 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [shift]
      all_goals ring
  exact RingHom.congr_fun h P

theorem shift_coeff_derivative {Δ : MvPolynomial (Fin (n + 2)) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d) (b : Fin (n + 1) → ℤ) :
    (shift ℤ (Fin.cons 0 b) Δ).coeff (Finsupp.single 0 d) = eval (Fin.cons 1 b) Δ := by
  rw [homogeneous_coeff_single_zero (shift_preserves_homogeneous _ hΔ), shift_eval_int]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Pi.single_apply, Fin.succ_ne_zero]

theorem nonzero_homogeneous_has_nonvanishing_eval {Δ : MvPolynomial (Fin (n + 2)) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d) (h0 : Δ ≠ 0) :
    ∃ b : Fin (n + 1) → ℕ, (∀ i, b i ≤ d) ∧ eval (Fin.cons 1 fun i => (b i : ℤ)) Δ ≠ 0 := by
  classical
  set Q := finSuccEquiv ℤ (n + 1) Δ with hQ
  have total_coeff_degree : Δ.totalDegree = d := hΔ.totalDegree h0
  have hhom : ∀ i, (Q.coeff i).IsHomogeneous (d - i) := by
    intro i
    by_cases hi : i ≤ d
    · exact hΔ.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)
    · have : Q.coeff i = 0 := by
        by_contra kernel_nonzero
        have := totalDegree_coeff_finSuccEquiv_add_le Δ i kernel_nonzero
        omega
      rw [this]
      exact isHomogeneous_zero _ _ _
  set D := Q.eval 1 with hD
  have h_sum_sieve : D = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k := by
    rw [hD, Polynomial.eval_eq_sum_range]
    simp
  have hD0 : D ≠ 0 := by
    intro house_zero_eq_zero_house_function_and_theta_polynomials
    apply h0
    have h_log_height_nonneg_2 : Q = 0 := by
      ext1 i
      rw [Polynomial.coeff_zero]
      by_cases hi : i ≤ d
      · have h1 : homogeneousComponent (d - i) D = Q.coeff i := by
          rw [h_sum_sieve, map_sum, Finset.sum_eq_single i]
          · exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom i)) |>.trans
              (if_pos rfl)
          · intro k _ hki
            rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom k))]
            by_cases hk : k ≤ d
            · rw [if_neg (by omega)]
            · split_ifs
              · by_contra kernel_nonzero
                have := totalDegree_coeff_finSuccEquiv_add_le Δ k kernel_nonzero
                omega
              · rfl
          · intro hi'
            rw [Finset.mem_range, not_lt] at hi'
            exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hhom i)) |>.trans
              ((if_pos rfl).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))
        rw [← h1, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
      · by_contra kernel_nonzero
        have := totalDegree_coeff_finSuccEquiv_add_le Δ i kernel_nonzero
        omega
    simpa [hQ] using h_log_height_nonneg_2
  have total_deg_le_d : D.totalDegree ≤ d := by
    rw [h_sum_sieve]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (hhom k).totalDegree_le.trans (Nat.sub_le d k)
  by_contra hcon
  push Not at hcon
  apply hD0
  refine eq_zero_of_eval_zero_at_prod_finset D (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree D i).trans total_deg_le_d)
  · have hx' := fun i => Finset.mem_image.mp (hx i)
    choose m hm h_deriv_on_ratfunc using hx'
    have hx'' : x = fun i => ((m i : ℕ) : ℤ) := funext fun i => (h_deriv_on_ratfunc i).symm
    have := hcon m (fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i)))
    rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map] at this
    rw [hx'']
    exact this

section Extend
variable {L : Type} [Field L] [Algebra ℚ L] {N m : ℕ}

def embedding_difference_extension (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) : Fin (N + m) → L :=
  Fin.addCases z fun j => aeval z (e j)

@[simp] theorem extend_point_agrees_on_original (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (k : Fin N) :
    embedding_difference_extension z e (Fin.castAdd m k) = z k := by
  simp [embedding_difference_extension]

@[simp] theorem eval_extended_gen_eq_aeval (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (j : Fin m) :
    embedding_difference_extension z e (Fin.natAdd N j) = aeval z (e j) := by
  simp [embedding_difference_extension]

theorem eval_extended_gen_injective (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) :
    embedding_difference_extension z e ∘ Fin.castAdd m = z :=
  funext fun k => extend_point_agrees_on_original z e k

theorem adjoin_range_eval_extended_eq_adjoin_range_z (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) :
    Algebra.adjoin ℚ (Set.range (embedding_difference_extension z e)) = Algebra.adjoin ℚ (Set.range z) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left k => rw [extend_point_agrees_on_original]; exact Algebra.subset_adjoin ⟨k, rfl⟩
    | right j => rw [eval_extended_gen_eq_aeval, Algebra.adjoin_range_eq_range_aeval]; exact ⟨e j, rfl⟩
  · apply Algebra.adjoin_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨Fin.castAdd m k, extend_point_agrees_on_original z e k⟩

theorem kernel_extended_eval_from_relations (z : Fin N → L) (e : Fin m → MvPolynomial (Fin N) ℚ) (rel : ℕ → MvPolynomial (Fin N) ℚ)
    (h : RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range rel))
    (linearized_difference_wronskian_resultant_transcendence_invariance : ℕ → MvPolynomial (Fin (N + m)) ℚ)
    (h_linear_map : ∀ j : Fin m, linearized_difference_wronskian_resultant_transcendence_invariance j = X (Fin.natAdd N j) - rename (Fin.castAdd m) (e j))
    (germ_weighted_count : ∀ i, linearized_difference_wronskian_resultant_transcendence_invariance (m + i) = rename (Fin.castAdd m) (rel i)) :
    RingHom.ker (aeval (R := ℚ) (embedding_difference_extension z e)) = Ideal.span (Set.range linearized_difference_wronskian_resultant_transcendence_invariance) := by
  set π : MvPolynomial (Fin (N + m)) ℚ →ₐ[ℚ] MvPolynomial (Fin N) ℚ := aeval (Fin.addCases X e) with pi_def_eq
  have hπ : (aeval z).comp π = aeval (embedding_difference_extension z e) := by
    apply MvPolynomial.algHom_ext
    intro k
    induction k using Fin.addCases with
    | left k => simp [π]
    | right j => simp [π]
  set J := Ideal.span (Set.range linearized_difference_wronskian_resultant_transcendence_invariance) with left_kernel_of_one_minus_eps
  have hq : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd m)).comp π) = Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro k
    induction k using Fin.addCases with
    | left k => simp [π]
    | right j =>
      simp only [AlgHom.comp_apply, π, aeval_X, Fin.addCases_right, Ideal.Quotient.mkₐ_eq_mk]
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub, ← h_linear_map j]
      exact J.neg_mem (Ideal.subset_span ⟨j, rfl⟩)
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h1 : π p ∈ RingHom.ker (aeval (R := ℚ) z) := by
      rw [RingHom.mem_ker]
      rw [← AlgHom.comp_apply, hπ]
      exact hp
    rw [h] at h1
    have h2 : rename (Fin.castAdd m) (π p) ∈ J := by
      have := Ideal.mem_map_of_mem (rename (R := ℚ) (Fin.castAdd m)) h1
      rw [Ideal.map_span] at this
      refine Ideal.span_mono ?_ this
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨m + i, germ_weighted_count i⟩
    have h3 : Ideal.Quotient.mk J p = Ideal.Quotient.mk J (rename (Fin.castAdd m) (π p)) := by
      have := DFunLike.congr_fun hq p
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      exact this.symm
    rw [Ideal.Quotient.eq] at h3
    simpa using J.add_mem h3 h2
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases lt_or_ge i m with hi | hi
    · rw [show linearized_difference_wronskian_resultant_transcendence_invariance i = _ from h_linear_map ⟨i, hi⟩, map_sub, aeval_X, aeval_rename, eval_extended_gen_injective,
        eval_extended_gen_eq_aeval, sub_self]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [germ_weighted_count, aeval_rename, eval_extended_gen_injective]
      have : rel k ∈ RingHom.ker (aeval (R := ℚ) z) := h ▸ Ideal.subset_span ⟨k, rfl⟩
      exact this

end Extend

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.coefficient_bound_shift

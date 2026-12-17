import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

variable {K : Type} [Field K] {n : ℕ}

private def kernel_eval_hom (n g : ℕ) : Set (MvPolynomial (Option (Fin n)) ℤ) :=
  {H | H ≠ 0 ∧ bounded_height_number_field_conditions g H}

private def coeff_eval_map (g : ℕ) (H : MvPolynomial (Option (Fin n)) ℤ) :
    (Option (Fin n) → Fin (g + 1)) → ℤ :=
  fun m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))

private theorem coeff_natAbs_bounded {g : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : bounded_height_number_field_conditions g H)
    (d : Option (Fin n) →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem coeff_vanishes_beyond_degree_height_bound_roth_theorem {g : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ}
    (hH : bounded_height_number_field_conditions g H) {d : Option (Fin n) →₀ ℕ} {i : Option (Fin n)} (hi : g < d i) :
    H.coeff d = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_le_of_lt hH.1 (lt_of_lt_of_le hi this)

private theorem coeff_eval_injective (g : ℕ) : Set.InjOn (coeff_eval_map (n := n) g) (kernel_eval_hom n g) := by
  intro H hH H' h_apply_14 h
  ext d
  by_cases hd : ∀ i, d i ≤ g
  · have hd' : d = Finsupp.equivFunOnFinite.symm fun i =>
        ((⟨d i, Nat.lt_succ_of_le (hd i)⟩ : Fin (g + 1)) : ℕ) := by
      ext i
      simp
    rw [hd']
    exact congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_vanishes_beyond_degree_height_bound_roth_theorem hH.2 hi, coeff_vanishes_beyond_degree_height_bound_roth_theorem h_apply_14.2 hi]

private theorem bounded_coeff_set_finite (g : ℕ) : (kernel_eval_hom n g).Finite ∧
    (kernel_eval_hom n g).ncard ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) := by
  classical
  set box : Finset ((Option (Fin n) → Fin (g + 1)) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g) with height_product_bound_height_invariance_and_dependence
  have hmaps : Set.MapsTo (coeff_eval_map g) (kernel_eval_hom n g) (box : Set _) := by
    intro H hH
    rw [Finset.mem_coe, height_product_bound_height_invariance_and_dependence, Fintype.mem_piFinset]
    intro m
    have hc := coeff_natAbs_bounded hH.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc' : ((coeff_eval_map g H m).natAbs : ℤ) ≤ 2 ^ g := by exact_mod_cast hc
    rw [Finset.mem_Icc]
    rw [← Int.abs_eq_natAbs] at hc'
    exact abs_le.mp hc'
  have hinj := coeff_eval_injective (n := n) g
  have hcard : box.card = (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) := by
    rw [height_product_bound_height_invariance_and_dependence, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, Int.card_Icc]
    congr 1
    have : (2 ^ g + 1 - -(2 ^ g : ℤ)) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_finite_image ((box.finite_toSet).subset hmaps.image_subset) hinj, ?_⟩
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (box.finite_toSet)

private def univariate_polynomial_from_option_mv (T : Fin n → K) (H : MvPolynomial (Option (Fin n)) ℤ) : Polynomial K :=
  Polynomial.map (aeval T : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K).toRingHom
    (optionEquivLeft ℤ (Fin n) H)

private theorem aeval_option_elim_eq_eval (T : Fin n → K) (f : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim f T) H = (univariate_polynomial_from_option_mv T H).eval f := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [univariate_polynomial_from_option_mv]
  | add p q hp hq =>
    simp only [map_add, univariate_polynomial_from_option_mv, Polynomial.map_add, Polynomial.eval_add] at *
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, univariate_polynomial_from_option_mv, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some i => simp [optionEquivLeft_X_some]

private theorem univariate_nonzero_of_alg_indep [CharZero K] {T : Fin n → K} (hT : AlgebraicIndependent ℚ T)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : H ≠ 0) : univariate_polynomial_from_option_mv T H ≠ 0 := by
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K) := by
    intro p q hpq
    have hp : aeval T (MvPolynomial.map (algebraMap ℤ ℚ) p) =
        aeval T (MvPolynomial.map (algebraMap ℤ ℚ) q) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap]
      exact hpq
    exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (hT hp)
  have kernel_nonzero : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    rwa [ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨k, hk⟩ := Polynomial.ext_iff.not.mp kernel_nonzero |> not_forall.mp
  intro h0
  apply hk
  have h1 := congrArg (fun p => Polynomial.coeff p k) h0
  simp only [univariate_polynomial_from_option_mv, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  rw [Polynomial.coeff_zero]
  exact hinj (by simpa using h1)

private theorem univariate_degree_bound_height_bound_roth_theorem (T : Fin n → K) {g : ℕ}
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : bounded_height_number_field_conditions g H) : (univariate_polynomial_from_option_mv T H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans <| by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hH.1

private theorem count_scaled (g n : ℕ) (hn : n ≤ g) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g ≤ size (threshold_power g 2) := by
  unfold size threshold_power
  obtain ⟨A, hA⟩ : ∃ A, A = g + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by omega
  have h1 : 2 ^ A + 1 ≤ 2 ^ (A + 1) := by
    have := Nat.one_le_two_pow (n := A)
    rw [pow_succ]
    omega
  have h2 : A ^ (n + 1) ≤ A ^ A := Nat.pow_le_pow_right hA1 (by omega)
  have h3 : A ^ A ≤ 2 ^ (A * A) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le A
  have h_single_le_sum : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
  have hg : g ≤ 2 ^ A := by have := (Nat.lt_two_pow_self (n := A)).le; omega
  have mixed_sub : (2 ^ A + 1) ^ (A ^ (n + 1)) * g ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) * 2 ^ A := by
    apply Nat.mul_le_mul _ hg
    calc (2 ^ A + 1) ^ (A ^ (n + 1)) ≤ (2 ^ (A + 1)) ^ (A ^ (n + 1)) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((A + 1) * A ^ (n + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (h2.trans h3))
  have extended_function_space_existence : (A + 1) * 2 ^ (A * A) + A ≤ 2 ^ (A * A + A + 1) := by
    have e1 : (A + 1) * 2 ^ (A * A) ≤ 2 ^ (A * A + A) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ h_single_le_sum
    have e2 : A ≤ 2 ^ (A * A + A) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ]
    omega
  have step3 : A * A + A + 1 ≤ (1000 * A) ^ 2 := by nlinarith
  calc (2 ^ A + 1) ^ (A ^ (n + 1)) * g ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) * 2 ^ A := mixed_sub
    _ = 2 ^ ((A + 1) * 2 ^ (A * A) + A) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (A * A + A + 1) := Nat.pow_le_pow_right (by norm_num) extended_function_space_existence
    _ ≤ 2 ^ 2 ^ (1000 * A) ^ 2 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) step3)

theorem main_result_height_bound_roth_theorem_6 : finiteness_of_special_set := by
  intro K _ _ n g T hn hT
  classical
  obtain ⟨hfin, hcard⟩ := bounded_coeff_set_finite (n := n) g
  set S : Finset K := hfin.toFinset.biUnion fun H => (univariate_polynomial_from_option_mv T H).roots.toFinset with hS
  have hsub : {f | bounded_dependence_with_constant g T f} ⊆ (S : Set K) := by
    rintro f ⟨H, h_alg_indep_apply, h_second_component_25, h_def_3⟩
    rw [Finset.mem_coe, hS, Finset.mem_biUnion]
    refine ⟨H, hfin.mem_toFinset.mpr ⟨h_alg_indep_apply, h_second_component_25⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (univariate_nonzero_of_alg_indep hT h_alg_indep_apply), Polynomial.IsRoot,
      ← aeval_option_elim_eq_eval]
    exact h_def_3
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc S.card ≤ ∑ H ∈ hfin.toFinset, (univariate_polynomial_from_option_mv T H).roots.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ hfin.toFinset, g := by
      apply Finset.sum_le_sum
      intro H hH
      have h_apply_14 := hfin.mem_toFinset.mp hH
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (univariate_degree_bound_height_bound_roth_theorem T h_apply_14.2))
    _ = hfin.toFinset.card * g := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g := by
      apply Nat.mul_le_mul_right
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
    _ ≤ size (threshold_power g 2) := count_scaled g n hn

end bounded_height_framework_2.V.height_bound_roth_theorem

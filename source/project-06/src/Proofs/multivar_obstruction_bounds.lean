module
public import Proofs.transcendence_degree_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

variable {K τ : Type} [Field K] [Fintype τ]

private def bounded_coeff_set (τ : Type) (g : ℕ) : Set (MvPolynomial (Option τ) ℤ) :=
  {H | H ≠ 0 ∧ main_estimates_and_descent g H}

private def coeff_eval_map (g : ℕ) (H : MvPolynomial (Option τ) ℤ) : (Option τ → Fin (g + 1)) → ℤ :=
  fun m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))

private theorem coeff_natAbs_le_pow_height {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : main_estimates_and_descent g H)
    (d : Option τ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem coeff_vanishes_beyond_degree_height_bound_roth_theorem {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : main_estimates_and_descent g H)
    {d : Option τ →₀ ℕ} {i : Option τ} (hi : g < d i) : H.coeff d = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_le_of_lt hH.1 (lt_of_lt_of_le hi this)

private theorem coeff_eval_injective (g : ℕ) : Set.InjOn (coeff_eval_map (τ := τ) g) (bounded_coeff_set τ g) := by
  intro H hH H' h_apply_9 h
  ext d
  by_cases hd : ∀ i, d i ≤ g
  · have hd' : d = Finsupp.equivFunOnFinite.symm fun i =>
        ((⟨d i, Nat.lt_succ_of_le (hd i)⟩ : Fin (g + 1)) : ℕ) := by
      ext i
      simp
    rw [hd']
    exact congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  · push_neg at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_vanishes_beyond_degree_height_bound_roth_theorem hH.2 hi, coeff_vanishes_beyond_degree_height_bound_roth_theorem h_apply_9.2 hi]

private theorem bounded_coeff_set_finite (g : ℕ) : (bounded_coeff_set τ g).Finite ∧
    (bounded_coeff_set τ g).ncard ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) := by
  classical
  set box : Finset ((Option τ → Fin (g + 1)) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g) with height_product_bound_height_invariance_and_dependence
  have hmaps : Set.MapsTo (coeff_eval_map g) (bounded_coeff_set τ g) (box : Set _) := by
    intro H hH
    rw [Finset.mem_coe, height_product_bound_height_invariance_and_dependence, Fintype.mem_piFinset]
    intro m
    have hc := coeff_natAbs_le_pow_height hH.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc' : ((coeff_eval_map g H m).natAbs : ℤ) ≤ 2 ^ g := by exact_mod_cast hc
    rw [Finset.mem_Icc]
    rw [← Int.abs_eq_natAbs] at hc'
    exact abs_le.mp hc'
  have hinj := coeff_eval_injective (τ := τ) g
  have hcard : box.card = (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) := by
    rw [height_product_bound_height_invariance_and_dependence, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Int.card_Icc]
    congr 1
    have : (2 ^ g + 1 - -(2 ^ g : ℤ)) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_finite_image ((box.finite_toSet).subset hmaps.image_subset) hinj, ?_⟩
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (box.finite_toSet)

private def map_to_univariate_polynomial (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem aeval_option_elim_eq_eval (y : τ → K) (f : K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim f y) H = (map_to_univariate_polynomial y H).eval f := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [map_to_univariate_polynomial]
  | add p q hp hq =>
    simp only [map_add, map_to_univariate_polynomial, Polynomial.map_add, Polynomial.eval_add] at *
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_to_univariate_polynomial, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some i => simp [optionEquivLeft_X_some]

private theorem map_to_univariate_nonzero [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : map_to_univariate_polynomial y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) := by
    intro p q hpq
    have hp : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) p) = aeval y (MvPolynomial.map (algebraMap ℤ ℚ) q) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap]
      exact hpq
    exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (hy hp)
  have kernel_nonzero : optionEquivLeft ℤ τ H ≠ 0 := by
    rwa [ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨k, hk⟩ := Polynomial.ext_iff.not.mp kernel_nonzero |> not_forall.mp
  intro h0
  apply hk
  have h1 := congrArg (fun p => Polynomial.coeff p k) h0
  simp only [map_to_univariate_polynomial, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  rw [Polynomial.coeff_zero]
  exact hinj (by simpa using h1)

private theorem univariate_degree_bound_height_bound_roth_theorem (y : τ → K) {g : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : main_estimates_and_descent g H) :
    (map_to_univariate_polynomial y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans <| by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hH.1

private theorem count_scaled (g n : ℕ) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g ≤ 2 ^ (g + 2) ^ (n + 3) := by
  have h1 : 2 ^ (g + 1) + 1 ≤ 2 ^ (g + 2) := by
    have := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)]
    omega
  have hg : g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
  obtain ⟨A, hA⟩ : ∃ A, A = (g + 1) ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (g + 2) ^ (n + 1) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ (by omega)
  have hAB : A ≤ B := hA ▸ hB ▸ Nat.pow_le_pow_left (by omega) _
  have exp_nilpotent_intertiner : (g + 2) * A + g ≤ (g + 2) ^ (n + 3) := by
    have e : (g + 2) ^ (n + 3) = (g + 2) * (g + 2) * B := by
      rw [hB, show n + 3 = 2 + (n + 1) by omega, pow_add]; ring
    rw [e]
    have h2 : (g + 2) * (g + 2) * A ≤ (g + 2) * (g + 2) * B := Nat.mul_le_mul_left _ hAB
    have h3 : (g + 2) * (g + 2) * A = (g + 2) * A + (g + 1) * (g + 2) * A := by ring
    clear hA hB e
    have h4 : g ≤ (g + 1) * (g + 2) * A := le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hA1)
    omega
  rw [← hA]
  calc (2 ^ (g + 1) + 1) ^ A * g ≤ (2 ^ (g + 2)) ^ A * 2 ^ g := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) hg
    _ = 2 ^ ((g + 2) * A + g) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (g + 2) ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

theorem main_result_transcendence_degree_height_bounds_2 : transcendence_degree_height_bounds.finite_solution_bound := by
  intro K τ _ _ _ g y hy
  classical
  obtain ⟨hfin, hcard⟩ := bounded_coeff_set_finite (τ := τ) g
  set S : Finset K := hfin.toFinset.biUnion fun H => (map_to_univariate_polynomial y H).roots.toFinset with hS
  have hsub : {f | bounded_dependence_with_constant g y f} ⊆ (S : Set K) := by
    rintro f ⟨H, h_alg_indep_apply, h_second_component_11, h_def_3⟩
    rw [Finset.mem_coe, hS, Finset.mem_biUnion]
    refine ⟨H, hfin.mem_toFinset.mpr ⟨h_alg_indep_apply, h_second_component_11⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (map_to_univariate_nonzero hy h_alg_indep_apply), Polynomial.IsRoot, ← aeval_option_elim_eq_eval]
    exact h_def_3
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc S.card ≤ ∑ H ∈ hfin.toFinset, (map_to_univariate_polynomial y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ hfin.toFinset, g := by
      apply Finset.sum_le_sum
      intro H hH
      have h_apply_9 := hfin.mem_toFinset.mp hH
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (univariate_degree_bound_height_bound_roth_theorem y h_apply_9.2))
    _ = hfin.toFinset.card * g := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (card τ + 1)) * g := by
      apply Nat.mul_le_mul_right
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
    _ ≤ 2 ^ (g + 2) ^ (card τ + 3) := count_scaled g (card τ)

end bounded_height_framework.transcendence_degree_height_bounds

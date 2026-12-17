module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_height_integral_dependence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b))

theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (g_dominates_identity_bounded_complexity_framework hG _)

theorem iterate_grow_fun_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (iterate_growth_lower_bound_field_extension_transfer hG k b)

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ} (hh : h ≤ h')
    (hx : bounded_dependence_with_constant h y x) : bounded_dependence_with_constant h' y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13⟩ := hx
  exact ⟨H, h_alg_indep_apply, ⟨h_second_component_16.1.trans hh, h_second_component_16.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩, h_remaining_13⟩

theorem coeff_natAbs_bounded_by_2_pow_e {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure h P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ h := by
  classical
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp

theorem rational_approx_numerator_denominator_bound {G : ℕ → ℕ} (hQ : size_bound_class.Quot G) (E : alg_indep_data_algebraic_independence_bounding) {h : ℕ} (hy : E.good_tuple_structure_truncated_gauge_approximation h E.y) (q : ℚ)
    (hq : bounded_dependence_with_constant h E.y (q : E.K)) :
    ∃ n d : ℤ, d ≠ 0 ∧ n.natAbs ≤ 2 ^ G h ∧ d.natAbs ≤ 2 ^ G h ∧ (d : ℚ) * q = n := by
  classical
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hQ E h E.τ E.y (q : E.K) hy hq
    (IntermediateField.algebraMap_mem (gen E.y) q)
  have hinj := algebraicIndependent_iff_injective_aeval.1 E.indep
  have coefficients_realizable_as_mvpolynomials : C q * b.map (Int.castRingHom ℚ) = a.map (Int.castRingHom ℚ) := by
    apply hinj
    simp only [AlgHom.coe_toRingHom, map_mul, aeval_C]
    rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_map_algebraMap, ← hab, mul_comm]
    simp
  obtain ⟨m, hm⟩ : ∃ m, b.coeff m ≠ 0 := by
    by_contra! h0
    exact corollary_Q (by rw [show b = 0 from MvPolynomial.ext _ _ fun m => by simpa using h0 m]; simp)
  have hc := congrArg (fun p : MvPolynomial E.τ ℚ => p.coeff m) coefficients_realizable_as_mvpolynomials
  rw [coeff_C_mul, coeff_map, coeff_map] at hc
  refine ⟨a.coeff m, b.coeff m, hm, coeff_natAbs_bounded_by_2_pow_e ha m, coeff_natAbs_bounded_by_2_pow_e hb m, ?_⟩
  simpa [mul_comm] using hc

theorem integral_over_q_transfer {K ν : Type} [Field K] [CharZero K] (z : ν → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z)) x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range z)) x := by
  have hsub : ∀ a ∈ Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z),
      a ∈ Algebra.adjoin ℚ (Set.range z) := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ha
    | algebraMap q =>
      have hq : (q : K) ∈ (⊥ : IntermediateField ℚ K) := by
        have : gen (Empty.elim : Empty → K) = ⊥ := by simp [gen, Set.range_eq_empty]
        exact this ▸ q.2
      obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp hq
      rw [show algebraMap (gen (Empty.elim : Empty → K)) K q = (q : K) from rfl, ← hs]
      exact Subalgebra.algebraMap_mem _ s
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  let f : Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range z) →+* Algebra.adjoin ℚ (Set.range z) :=
    { toFun := fun a => ⟨a, hsub a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, h_nat_degree_bound, hp⟩ := hx
  refine ⟨p.map f, h_nat_degree_bound.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem alg_indep_scaled_by_rationals {K ν : Type} [Field K] [CharZero K] {y : ν → K} (hy : AlgebraicIndependent ℚ y)
    (D : ν → ℚ) (hD : ∀ k, D k ≠ 0) : AlgebraicIndependent ℚ (fun k => (D k : K) * y k) := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  let s : ν → MvPolynomial ν ℚ := fun k => C (D k) * X k
  let s' : ν → MvPolynomial ν ℚ := fun k => C (D k)⁻¹ * X k
  have hcomp : ∀ f : MvPolynomial ν ℚ, aeval s' (aeval s f) = f := fun f => by
    rw [← AlgHom.comp_apply]
    conv_rhs => rw [← AlgHom.id_apply (R := ℚ) f]
    congr 1
    ext k
    simp [s, s', ← mul_assoc, ← C_mul, hD k]
  have heval : ∀ f : MvPolynomial ν ℚ, aeval (fun k => (D k : K) * y k) f = aeval y (aeval s f) := fun f => by
    rw [← AlgHom.comp_apply]
    congr 1
    ext k
    simp [s, eq_ratCast]
  intro f f' hff'
  rw [heval, heval] at hff'
  rw [← hcomp f, ← hcomp f', hy hff']

theorem alg_indep_integer_combination_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hN : size_bound_class.submodule_power_decomposition G)
    (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) (hw : E.good_tuple_structure_truncated_gauge_approximation g w) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), r ≤ G g ∧ (∀ k i, (ℓ k i).natAbs ≤ 2 ^ (Fintype.card ι * G^[4] g)) ∧
      AlgebraicIndependent ℚ (fun k => ∑ i, (ℓ k i : E.K) * w i) ∧
      ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i)) (w i) := by
  classical
  obtain ⟨h_extra_34, -, -, -, hQ, theta_span_submodule, -⟩ := hL
  let c : Empty → E.K := Empty.elim
  have hcf : ∀ h, Fintype.card E.τ ≤ h → E.good_tuple_structure_truncated_gauge_approximation h c := fun h hh => ⟨hh, by simp, fun j => j.elim⟩
  obtain ⟨r, h_pow_ne_zero_3, hyf, hind, hint⟩ := hN E g Empty ι c w (hcf g hw.1) hw
  set y : Fin r → E.K := fun k => ∑ i, (h_pow_ne_zero_3 k i : E.K) * w i with h_y_def_4
  have h1 : g ≤ G g := g_dominates_identity_bounded_complexity_framework hG g
  have hmem : ∀ k, y k ∈ Submodule.span (gen c) (Set.range w) := fun k =>
    Submodule.sum_mem _ fun i _ => by
      rw [← zsmul_eq_mul]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hwG : E.good_tuple_structure_truncated_gauge_approximation (G g) w := ⟨hw.1.trans h1, hw.2.1.trans h1, fun i => evaluation_divisibility_monotone h1 (hw.2.2 i)⟩
  choose a ha hya using fun k =>
    theta_span_submodule E (G g) Empty ι c w (y k) (hcf _ (hw.1.trans h1)) hwG (hyf.2.2 k) (hmem k)
  have hbot : gen c = ⊥ := by simp [gen, c, Set.range_eq_empty]
  have hq : ∀ k j, ∃ q : ℚ, (q : E.K) = a k j := fun k j => by
    have hkj := (ha k j).1
    rw [hbot] at hkj
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hkj
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  have hnd : ∀ k j, ∃ n d : ℤ, d ≠ 0 ∧ n.natAbs ≤ 2 ^ G^[4] g ∧ d.natAbs ≤ 2 ^ G^[4] g ∧
      (d : ℚ) * q k j = n := by
    intro k j
    have hs : bounded_dependence_with_constant (G^[2] g) E.y ((q k j : ℚ) : E.K) := by rw [hq]; exact (ha k j).2
    have h3 : g ≤ G^[3] g := iterate_growth_lower_bound_field_extension_transfer hG 3 g
    have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G^[3] g) E.y := ⟨hw.1.trans h3, hw.1.trans h3, fun i => (h_extra_34 E _ _ _ hs hs).2.2.2.2.1 i⟩
    exact rational_approx_numerator_denominator_bound hQ E weighted_monomial_function _ (evaluation_divisibility_monotone (iterate_grow_fun_monotone hG (by norm_num) g) hs)
  choose n d hd hn hdb hnd using hnd
  let ℓ : Fin r → ι → ℤ := fun k i => n k i * ∏ j ∈ Finset.univ.erase i, d k j
  let D : Fin r → ℚ := fun k => ∏ j, (d k j : ℚ)
  have hD : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast hd k j
  have hℓ : ∀ k i, (ℓ k i : ℚ) = D k * q k i := fun k i => by
    simp only [ℓ, D, Int.cast_mul, Int.cast_prod]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← hnd k i]
    ring
  have hy' : ∀ k, ∑ i, (ℓ k i : E.K) * w i = (D k : E.K) * y k := fun k => by
    rw [hya k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hq k i, show ((ℓ k i : ℤ) : E.K) = ((ℓ k i : ℚ) : E.K) by push_cast; rfl, hℓ]
    push_cast
    ring
  have hadj : Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i) = Algebra.adjoin ℚ (Set.range y) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_) <;> rintro _ ⟨k, rfl⟩
    · beta_reduce
      rw [hy' k]
      have hD' := (Algebra.adjoin ℚ (Set.range y)).algebraMap_mem (D k)
      rw [eq_ratCast] at hD'
      exact mul_mem hD' (Algebra.subset_adjoin ⟨k, rfl⟩)
    · have : y k = (((D k)⁻¹ : ℚ) : E.K) * ∑ i, (ℓ k i : E.K) * w i := by
        rw [hy' k, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ (hD k), Rat.cast_one, one_mul]
      rw [this]
      have hD' := (Algebra.adjoin ℚ (Set.range fun k => ∑ i, (ℓ k i : E.K) * w i)).algebraMap_mem (D k)⁻¹
      rw [eq_ratCast] at hD'
      exact mul_mem hD' (Algebra.subset_adjoin ⟨k, rfl⟩)
  refine ⟨r, ℓ, by simpa using hyf.2.1, fun k i => ?_, ?_, fun i => ?_⟩
  · have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have hp : (∏ j ∈ Finset.univ.erase i, d k j).natAbs ≤ (2 ^ G^[4] g) ^ (Fintype.card ι - 1) := by
      have h_prod_nat_abs : ∀ (u : Finset ι) (f : ι → ℤ), (∏ j ∈ u, f j).natAbs = ∏ j ∈ u, (f j).natAbs := by
        intro u f
        induction u using Finset.cons_induction with
        | empty => simp
        | cons a u ha ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]
      rw [h_prod_nat_abs]
      refine (Finset.prod_le_pow_card _ _ _ fun j _ => hdb k j).trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    calc (ℓ k i).natAbs = (n k i).natAbs * (∏ j ∈ Finset.univ.erase i, d k j).natAbs := Int.natAbs_mul _ _
      _ ≤ 2 ^ G^[4] g * (2 ^ G^[4] g) ^ (Fintype.card ι - 1) := Nat.mul_le_mul (hn k i) hp
      _ = 2 ^ (Fintype.card ι * G^[4] g) := by
        rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel hc, mul_comm]
  · rw [show (fun k => ∑ i, (ℓ k i : E.K) * w i) = fun k => (D k : E.K) * y k from funext hy']
    exact alg_indep_scaled_by_rationals (hind.restrictScalars (algebraMap ℚ (gen c)).injective) D hD
  · rw [hadj]
    exact integral_over_q_transfer y (w i) (hint i)

end valuation_height_bounds_4.derivation_height_main.bounded_height_integral_dependence

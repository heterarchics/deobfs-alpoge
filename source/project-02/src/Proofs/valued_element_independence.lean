import Proofs.principal_divisor_class
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_additivity_with_unit (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.to_fin_conversion u = m) (hw : P.upper_tail_sup (m + 1) w) :
    u + w ≠ 0 ∧ P.to_fin_conversion (u + w) = m := by
  have key : ¬ P.upper_tail_sup (m + 1) (u + w) := by
    intro h
    have h2 : P.upper_tail_sup (m + 1) (u + w - w) := P.val_sub_valuation_algebraic_properties_3 hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have kernel_nonzero : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨kernel_nonzero, ?_⟩
  have independent_on_Z : P.upper_tail_sup m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.val_mono_valuation_algebraic_properties_3 (by omega) hw)
  have h1 := (P.iff_le_valuation kernel_nonzero).mp independent_on_Z
  have h3 : ¬ (m + 1 ≤ P.to_fin_conversion (u + w)) := fun h => key (Or.inr h)
  omega

private theorem place_vanishes_at_power (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {t : F}
    (ht : P.upper_tail_sup 0 t) (n : ℕ) : P.upper_tail_sup 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.zero_algebraMap hC 1
  | succ n ih => simpa [pow_succ] using P.field_valuation_mul hM ih ht

private theorem valuation_of_polynomial_evaluation_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {x : F}
    (hx : P.upper_tail_sup 0 x) (q : k[X]) : P.upper_tail_sup 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.field_valuation_mul hM (P.zero_algebraMap hC c) (place_vanishes_at_power hM hC P hx n)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem aeval_decompose_constant_and_divX (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem constant_coefficient_vanishes_in_independent_sum (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → valuation_subring_data_reduced_basis_valuation k F) (a : ι → ℕ) (N : valuation_subring_data_reduced_basis_valuation k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).upper_tail_sup (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (add_order_eq_n : ∀ i, (pl i).to_fin_conversion (e i) = a i)
    (pointwise_eq_hyp : ∀ i j, pl j ≠ pl i → (pl i).upper_tail_sup (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  obtain ⟨i, hi, exists_orthogonal_nilpotent_element⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi exists_orthogonal_nilpotent_element
  obtain ⟨witness_hi, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.upper_tail_sup 0 x := P.val_mono_valuation_algebraic_properties_3 (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.upper_tail_sup 0 (aeval x q) := valuation_of_polynomial_evaluation_reduced_basis_valuation hM hA hC P hx0
  have h_prod_bound : ∀ j ∈ Finset.univ.erase i, P.upper_tail_sup (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases intertwining_structured_decomposition_partition_3 : pl j = P
    · have h_e_s_in_j : P.upper_tail_sup 0 (e j) := by
        rw [← intertwining_structured_decomposition_partition_3]; exact Or.inr (by rw [add_order_eq_n j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.upper_tail_sup (N P) (aeval x (p j)) := by
          rw [aeval_decompose_constant_and_divX, hcj, map_zero, zero_add]
          simpa using P.field_valuation_mul hM (hx i) (hreg (p j).divX)
        have h' : P.upper_tail_sup (N P) (aeval x (p j) * e j) := by simpa using P.field_valuation_mul hM hxq h_e_s_in_j
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) h'
      · have hle : a i ≤ a j := exists_orthogonal_nilpotent_element j ⟨intertwining_structured_decomposition_partition_3.trans witness_hi, hcj⟩
        have kernel_nonzero : a j ≠ a i := fun h => hji (hinj i j intertwining_structured_decomposition_partition_3 h)
        have h_upper_tail_2 : P.upper_tail_sup (a j) (e j) := by rw [← intertwining_structured_decomposition_partition_3]; exact Or.inr (add_order_eq_n j).ge
        have h' : P.upper_tail_sup (a j) (aeval x (p j) * e j) := by simpa using P.field_valuation_mul hM (hreg (p j)) h_upper_tail_2
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) h'
    · have h' : P.upper_tail_sup (N P) (aeval x (p j) * e j) := by
        simpa using P.field_valuation_mul hM (hreg (p j)) (pointwise_eq_hyp i j intertwining_structured_decomposition_partition_3)
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) h'
  have hsum := P.valuation_sum_of_each_ge hA (Finset.univ.erase i) (m + 1) _ h_prod_bound
  have h_alpha_coord_eq : P.upper_tail_sup (N P) (x * aeval x (p i).divX) := by
    simpa using P.field_valuation_mul hM (hx i) (hreg (p i).divX)
  have hx1 : P.upper_tail_sup 1 (x * aeval x (p i).divX) := P.val_mono_valuation_algebraic_properties_3 (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) h_alpha_coord_eq
  obtain ⟨zero_character_bounded_denominator, h_valuation_5⟩ := valuation_additivity_with_unit hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← aeval_decompose_constant_and_divX] at zero_character_bounded_denominator h_valuation_5
  have log_height_bound : P.to_fin_conversion (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ zero_character_bounded_denominator (he i), h_valuation_5, add_order_eq_n i, zero_add]
  obtain ⟨kernel_nonzero, -⟩ := valuation_additivity_with_unit hM hA P (mul_ne_zero zero_character_bounded_denominator (he i)) log_height_bound hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact kernel_nonzero (hsplit.trans hp)

private theorem coeff_zero_below_vanishing_bound (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → valuation_subring_data_reduced_basis_valuation k F) (a : ι → ℕ) (N : valuation_subring_data_reduced_basis_valuation k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).upper_tail_sup (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (add_order_eq_n : ∀ i, (pl i).to_fin_conversion (e i) = a i)
    (pointwise_eq_hyp : ∀ i j, pl j ≠ pl i → (pl i).upper_tail_sup (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact constant_coefficient_vanishes_in_independent_sum hM hA hC pl a N e hx ha he add_order_eq_n pointwise_eq_hyp hinj
  | succ n ih =>
    intro p hp i
    have h0 := constant_coefficient_vanishes_in_independent_sum hM hA hC pl a N e hx ha he add_order_eq_n pointwise_eq_hyp hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [aeval_decompose_constant_and_divX, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem linear_independent_from_relation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → valuation_subring_data_reduced_basis_valuation k F) (a : ι → ℕ) (N : valuation_subring_data_reduced_basis_valuation k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).upper_tail_sup (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (add_order_eq_n : ∀ i, (pl i).to_fin_conversion (e i) = a i)
    (pointwise_eq_hyp : ∀ i j, pl j ≠ pl i → (pl i).upper_tail_sup (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using coeff_zero_below_vanishing_bound hM hA hC hx0 pl a N e hx ha he add_order_eq_n pointwise_eq_hyp hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem exists_nonzero_element_matching_valuation (hW : weak_approximation_existence) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P ∈ T) (N : valuation_subring_data_reduced_basis_valuation k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.to_fin_conversion f = P.to_fin_conversion u ∧ ∀ Q ∈ T, Q ≠ P → Q.upper_tail_sup (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.to_fin_conversion u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨kernel_nonzero, add_order_eq_n⟩ := valuation_additivity_with_unit hM hA P hu rfl hfP
  rw [add_sub_cancel] at kernel_nonzero add_order_eq_n
  refine ⟨f, kernel_nonzero, add_order_eq_n, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem eight_hypotheses_imply_valuation_degree_bound : eight_hypotheses_to_valuation_sum_bounded_by_degree := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.to_fin_conversion x
  have hT : ∀ P ∈ T, 0 < P.to_fin_conversion x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.to_fin_conversion st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.to_fin_conversion st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.upper_tail_sup (Q.to_fin_conversion x) st.1 ∧ Q.upper_tail_sup (Q.to_fin_conversion x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, h_s_q_le_eta⟩ :=
      exists_nonzero_element_matching_valuation hW hM hA T P.1 P.2 (fun Q => Q.to_fin_conversion x) (one_ne_zero (α := F))
    obtain ⟨t, height_of_finite_family_nonneg, htP, h_subalgebra_incl⟩ :=
      exists_nonzero_element_matching_valuation hW hM hA T P.1 P.2 (fun Q => Q.to_fin_conversion x) (P.1.valuation_uniformizer_is_nonzero hP)
    refine ⟨(s, t), hs0, ?_, height_of_finite_family_nonneg, ?_, fun Q hQ hQP => ⟨h_s_q_le_eta Q hQ hQP, h_subalgebra_incl Q hQ hQP⟩⟩
    · rw [hsP, P.1.height_one_valuation_one hM]
    · rw [htP, P.1.valuation_uniformizer_val hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.to_fin_conversion x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine linear_independent_from_relation hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.to_fin_conversion x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j intertwining_structured_decomposition_partition_3 ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.to_fin_conversion (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.valuation_nat_pow_scales hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have height_of_finite_family_nonneg : i.1.1.upper_tail_sup 0 (st j.1).2 := i.1.1.val_mono_valuation_algebraic_properties_3 (hT _ i.1.2).le ht
      simpa using i.1.1.field_valuation_mul hM hs (place_vanishes_at_power hM hC i.1.1 height_of_finite_family_nonneg (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at intertwining_structured_decomposition_partition_3 ha
      subst intertwining_structured_decomposition_partition_3
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have triple_sum_card_le : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.to_fin_conversion x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.to_fin_conversion x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← triple_sum_card_le]
  exact_mod_cast hcard

end bounded_height_framework.reduced_basis_valuation

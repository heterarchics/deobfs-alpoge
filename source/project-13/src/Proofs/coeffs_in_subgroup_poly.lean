import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_truncation_valuation
import Proofs.iterated_map_product_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

namespace coeffs_in_valuation_subgroup

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def coeffs_in_subgroup (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem coeffs_in_subgroup_mono (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : coeffs_in_subgroup Φ e q) : coeffs_in_subgroup Φ e' q :=
  fun a => hmono h (hq a)

private theorem const_coeffs_in_subgroup {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    coeffs_in_subgroup Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem variable_coeffs_in_subgroup (hmono : Monotone Φ) (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : coeffs_in_subgroup Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) house_one_le_one_house_function_and_theta_polynomials
  · exact zero_mem _

private theorem coeffs_in_subgroup_add {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffs_in_subgroup Φ e q)
    (hr : coeffs_in_subgroup Φ e r) : coeffs_in_subgroup Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem coeffs_in_subgroup_sub {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffs_in_subgroup Φ e q)
    (hr : coeffs_in_subgroup Φ e r) : coeffs_in_subgroup Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem coeffs_in_subgroup_finset_sum {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, coeffs_in_subgroup Φ e (f b)) : coeffs_in_subgroup Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem coeffs_in_subgroup_mul (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : coeffs_in_subgroup Φ e q) (hr : coeffs_in_subgroup Φ e' r) :
    coeffs_in_subgroup Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem one_coeffs_in_subgroup (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0) : coeffs_in_subgroup Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact const_coeffs_in_subgroup house_one_le_one_house_function_and_theta_polynomials

private theorem valuation_pow_of_degree (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : coeffs_in_subgroup Φ e q) (n : ℕ) : coeffs_in_subgroup Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using one_coeffs_in_subgroup house_one_le_one_house_function_and_theta_polynomials
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffs_in_subgroup_mul hmul ih hq

private theorem valuation_finset_prod_coeffs_in_valuation_subgroup (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, coeffs_in_subgroup Φ (d b) (f b)) :
    coeffs_in_subgroup Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_coeffs_in_subgroup house_one_le_one_house_function_and_theta_polynomials
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffs_in_subgroup_mul hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem valuation_finset_prod_ring (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using house_one_le_one_house_function_and_theta_polynomials
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem valuation_matrix_det_coeffs_in_valuation_subgroup (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := valuation_finset_prod_ring house_one_le_one_house_function_and_theta_polynomials hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem valuation_adjugate_entry_coeffs_in_valuation_subgroup (hmono : Monotone Φ) (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine valuation_matrix_det_coeffs_in_valuation_subgroup house_one_le_one_house_function_and_theta_polynomials hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) house_one_le_one_house_function_and_theta_polynomials
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_mul_const_add_X (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem coeff_zero_aeval_eq_eval_coeffs_in_valuation_subgroup (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_mul_const_add_X, hf, coeff_mul_X']
    simp [mul_comm]

private theorem coeff_single_aeval_eq_pderiv (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have kernel_nonzero : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, kernel_nonzero]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_mul_const_add_X _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [coeff_zero_aeval_eq_eval_coeffs_in_valuation_subgroup, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem valuation_aeval_shifted {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (total_coeff_degree : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    coeffs_in_subgroup Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, coeffs_in_subgroup Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeffs_in_subgroup_add (const_coeffs_in_subgroup (hx l)) (variable_coeffs_in_subgroup hmono house_one_le_one_house_function_and_theta_polynomials c l)
  rw [F.as_sum, map_sum]
  refine coeffs_in_subgroup_finset_sum _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have H_product_rule := valuation_finset_prod_coeffs_in_valuation_subgroup house_one_le_one_house_function_and_theta_polynomials hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => valuation_pow_of_degree house_one_le_one_house_function_and_theta_polynomials hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (total_coeff_degree b hb)
  exact coeffs_in_subgroup_mono hmono (by omega) (coeffs_in_subgroup_mul hmul (const_coeffs_in_subgroup (hF b)) H_product_rule)

end Expansion

private theorem predicate_monotone_real_bound {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (witt_vector_weight_submodule p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def witt_nordhaus_add_subgroup (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (witt_vector_weight_submodule p K n w))
    (house_zero_eq_zero_house_function_and_theta_polynomials : coeff_bound_witt_vector_valuation_filtration_2 p K n w 0 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ (c : ℕ) a b, coeff_bound_witt_vector_valuation_filtration_2 p K n w c a → coeff_bound_witt_vector_valuation_filtration_2 p K n w c b →
      coeff_bound_witt_vector_valuation_filtration_2 p K n w c (a + b) ∧ coeff_bound_witt_vector_valuation_filtration_2 p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | coeff_bound_witt_vector_valuation_filtration_2 p K n w e a}
  add_mem' ha hb := (bound_add_diophantine_approximation_bounds_7 e _ _ ha hb).1
  zero_mem' := predicate_monotone_real_bound hmono (Nat.cast_nonneg e) house_zero_eq_zero_house_function_and_theta_polynomials
  neg_mem' ha := (bound_add_diophantine_approximation_bounds_7 e _ _ ha ha).2

private theorem cubic_quartic_bound_coeffs_in_valuation_subgroup (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end coeffs_in_valuation_subgroup

open coeffs_in_valuation_subgroup in
theorem main_theorem_witt_vector_valuation_filtration_3_4 : coeffs_in_valuation_subgroup := by
  intro h_deformation hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx left_kernel_of_one_minus_eps
  obtain ⟨first_component, h_second_component_3, -, -, hint, h_remainder_2, destructured, -⟩ := h_deformation p K (m + 1) η S w
  have house_zero_eq_zero_house_function_and_theta_polynomials : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := witt_nordhaus_add_subgroup p K (m + 1) w first_component house_zero_eq_zero_house_function_and_theta_polynomials h_remainder_2
  have hmono : Monotone Φ := fun a b hab y hy =>
    predicate_monotone_real_bound first_component (by exact_mod_cast hab) hy
  have house_one_le_one_house_function_and_theta_polynomials : (1 : WittVector p S) ∈ Φ 0 := by
    change coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => destructured a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) h_second_component_3
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have exp_nilpotent_intertiner : ∀ i, coeffs_in_subgroup Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine valuation_aeval_shifted x hmono house_one_le_one_house_function_and_theta_polynomials hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have complex_sign_to_zmod2 : ∀ i, witt_vector_eval_hom p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [coeff_zero_aeval_eq_eval_coeffs_in_valuation_subgroup, eval_map]
    rfl
  have h0 : ∀ l, (substituted_polynomial_map p ρ x l).coeff 0 = 0 ∧
      coeffs_in_subgroup Φ (c * k) (substituted_polynomial_map p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, variable_coeffs_in_subgroup hmono house_one_le_one_house_function_and_theta_polynomials _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [substituted_polynomial_map, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [complex_sign_to_zmod2 i, sub_self]
      · simp only [substituted_polynomial_map, Sum.elim_inr]
        refine coeffs_in_subgroup_sub (exp_nilpotent_intertiner i) (const_coeffs_in_subgroup ?_)
        rw [complex_sign_to_zmod2 i]
        exact exp_nilpotent_intertiner i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (substituted_polynomial_map p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have det_bound_divisibility : M.det = witt_vector_eval_hom p K x (jacobian_matrix_outside_set ρ) := by
    have hd_one_one : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, substituted_polynomial_map, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, substituted_polynomial_map, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have blocks_eq : M.toBlocks₂₂ =
        (witt_vector_eval_hom p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, substituted_polynomial_map, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have kernel_nonzero : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [kernel_nonzero, ↓reduceIte, sub_zero]
      rw [coeff_single_aeval_eq_pderiv, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, hd_one_one, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, blocks_eq, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', left_kernel_witness⟩ := left_kernel_of_one_minus_eps.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ left_kernel_witness (valuation_adjugate_entry_coeffs_in_valuation_subgroup hmono house_one_le_one_house_function_and_theta_polynomials hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have b_mul_m_eq_one : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, det_bound_divisibility, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (substituted_polynomial_map p ρ x) B hmono house_one_le_one_house_function_and_theta_polynomials hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB b_mul_m_eq_one
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (cubic_quartic_bound_coeffs_in_valuation_subgroup c k)) ((hg l).2.1 a)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

namespace witt_vector_coeff_truncation_eval

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_zero_below_index_bound {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : computable_with_exp_bound S fun _ : κ => m + 1} (hP : P ∈ ideal_of_index_lt p m Γ T κ S) {I : grid_index_type fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem index_monotone_witt_vector_coeff_truncation_eval {Γ : ℕ} {κ : Type} {I J : grid_index_type fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem component_index_monotone {κ : Type} [DecidableEq κ] {I J : grid_index_type fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : level_weight p I l ≤ level_weight p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold level_weight; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem norm_ball_product_coeff {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : computable_with_exp_bound S fun _ : κ => m + 1) (J : grid_index_type fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem eval2_coeff_congruence {A S ι : Type} [CommRing A] [CommRing S]
    (c : A →+* WittVector p S)
    (x y : tree_lift_data p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem ev_coeff_commute_truncation {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : tree_lift_data p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (witt_vector_eval_hom p K x f).coeff j := by
  set φ := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have is_unit_preserved_under_ring_map : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (computable_with_exp_bound K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((witt_vector_eval_hom p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (witt_vector_eval_hom p K (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [bounded_height_framework.height_bound_implications.shift_invariance_bounds.witt_vector_eval_hom, coe_eval₂Hom]
  rw [eval₂_comp_left, is_unit_preserved_under_ring_map]
  refine eval2_coeff_congruence _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift,
    WittVector.coeff_mk]
  split
  · rw [hφ, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem ev_nested_composition {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : tree_lift_data p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : witt_mv_polynomial K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => witt_vector_eval_hom p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact ev_coeff_commute_truncation x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end witt_vector_coeff_truncation_eval

open witt_vector_coeff_truncation_eval in
theorem witt_filtration_main_implication : witt_vector_bounded_coefficients → coefficient_membership_from_multiplicity →
    witt_valuation_submodule → growth_submodule_polynomial_bounds → witt_vector_coeff_truncation_eval := by
  intro diophantine_approximation_main_tower_exponent_height_bounds poly_eval_hypothesis h_product_bound_3 hJI sl_condition hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ
      hQ h_homogeneous_in_set hx hu hg
    hI h_const_apply
  obtain ⟨E, hE, hmem⟩ := h_homogeneous_in_set
  set z := lift_witt_vector_element p m x g with hz
  set U := (witt_vector_eval_hom p K z (jacobian_matrix_outside_set ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI sl_condition hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : evaluated_polynomial_coefficient p m x g Q = ev K _ z Q := rfl
  set 𝔐 := eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)) *
    witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with witt_filter_bound
  let W' : Submodule K (computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, level_weight p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by
        rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by
        rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have h_pow_bound_8 : ∀ P ∈ ideal_of_index_lt p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_zero_below_index_bound hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, h_degree_bound_13, -⟩ := sl_condition p K (m + 1) η S w
  have j_eq_j_prime : witt_vector_weight_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤
          witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => h_degree_bound_13 _ _ a b ha hb
  have house_one_le_one_house_function_and_theta_polynomials : eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)) ≤
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have log_height_bound : ∀ M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, ev_nested_composition]
    set A := ev K _ (fun i => WittVector.map C (witt_vector_eval_hom p K x (ρ i)) +
      teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := diophantine_approximation_main_tower_exponent_height_bounds hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => witt_vector_eval_hom p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => witt_vector_eval_hom p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (h_pow_bound_8 _ (Ideal.mul_mem_right _ _ hH))
    intro J left_kernel_of_one_minus_eps hJt
    have h1 := norm_ball_product_coeff (m := m) A (V * ev K _ z B) J
      (eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_vector_eval_hom p K x (ρ i)))
      (witt_vector_weight_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => poly_eval_hypothesis p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => component_index_monotone hI' _) _) hJt))
      (fun I' hI' => j_eq_j_prime (norm_ball_product_coeff (m := m) V (ev K _ z B) I' _ _
        (fun I'' h_index_monotone => hV I'' ((index_monotone_witt_vector_coeff_truncation_eval h_index_monotone).trans ((index_monotone_witt_vector_coeff_truncation_eval hI').trans left_kernel_of_one_minus_eps)))
        (fun I'' h_index_monotone => h_product_bound_3 sl_condition hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((index_monotone_witt_vector_coeff_truncation_eval h_index_monotone).trans ((index_monotone_witt_vector_coeff_truncation_eval hI').trans left_kernel_of_one_minus_eps)))))
    exact h1
  have cubic_diophantine_bound_for_helper_fn : ∀ P ∈ perturbed_point p K (m + 1) (t : ℝ) k
      (fun i => witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact log_height_bound M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have j_squared_eq_neg_one : ev K _ z ((witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (jacobian_matrix_outside_set ρ)).coeff 0) =
      (witt_vector_eval_hom p K z (jacobian_matrix_outside_set ρ)).coeff 0 := ev_coeff_commute_truncation z _ (Nat.zero_le _)
  have hfin : V * U * evaluated_polynomial_coefficient p m x g Q ∈ W' := by
    have := cubic_diophantine_bound_for_helper_fn _ hmem
    rwa [map_mul, map_pow, j_squared_eq_neg_one, ← hU, ← hN, ← mul_assoc] at this
  have h_prod_bound : (V * U - 1) * evaluated_polynomial_coefficient p m x g Q ∈ W' :=
    h_pow_bound_8 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin h_prod_bound
  rw [show V * U * evaluated_polynomial_coefficient p m x g Q - (V * U - 1) * evaluated_polynomial_coefficient p m x g Q =
    evaluated_polynomial_coefficient p m x g Q by ring] at this
  exact this I hI h_const_apply

end bounded_height_framework.witt_vector_valuation_filtration

end

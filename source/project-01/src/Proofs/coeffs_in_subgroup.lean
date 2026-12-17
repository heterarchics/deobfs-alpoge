import Proofs.witt_vector_filtration_18

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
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

private theorem det_of_subfield_matrix (house_one_le_one_house_function_and_theta_polynomials : (1 : A) ∈ Φ 0)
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
  refine det_of_subfield_matrix house_one_le_one_house_function_and_theta_polynomials hmul _ fun a b => ?_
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
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (witt_filter_submodule p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : derivation_in_unit_ball p K n w c a) :
    derivation_in_unit_ball p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def witt_nordhaus_add_subgroup (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (witt_filter_submodule p K n w))
    (house_zero_eq_zero_house_function_and_theta_polynomials : derivation_in_unit_ball p K n w 0 0)
    (height_sum_bound_root_of_unity_height : ∀ (c : ℕ) a b, derivation_in_unit_ball p K n w c a → derivation_in_unit_ball p K n w c b →
      derivation_in_unit_ball p K n w c (a + b) ∧ derivation_in_unit_ball p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | derivation_in_unit_ball p K n w e a}
  add_mem' ha hb := (height_sum_bound_root_of_unity_height e _ _ ha hb).1
  zero_mem' := predicate_monotone_real_bound hmono (Nat.cast_nonneg e) house_zero_eq_zero_house_function_and_theta_polynomials
  neg_mem' ha := (height_sum_bound_root_of_unity_height e _ _ ha ha).2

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
  obtain ⟨first_component_4, h_second_component_6, -, -, hint, h_remainder_3, destructured, -⟩ := h_deformation p K (m + 1) η S w
  have house_zero_eq_zero_house_function_and_theta_polynomials : derivation_in_unit_ball p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := witt_nordhaus_add_subgroup p K (m + 1) w first_component_4 house_zero_eq_zero_house_function_and_theta_polynomials h_remainder_3
  have hmono : Monotone Φ := fun a b hab y hy =>
    predicate_monotone_real_bound first_component_4 (by exact_mod_cast hab) hy
  have house_one_le_one_house_function_and_theta_polynomials : (1 : WittVector p S) ∈ Φ 0 := by
    change derivation_in_unit_ball p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => destructured a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change derivation_in_unit_ball p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) h_second_component_6
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have exp_nilpotent_intertiner : ∀ i, coeffs_in_subgroup Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine valuation_aeval_shifted x hmono house_one_le_one_house_function_and_theta_polynomials hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have complex_sign_to_zmod2 : ∀ i, witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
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
  have det_bound_divisibility : M.det = witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ) := by
    have hd_one_one : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, substituted_polynomial_map, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, substituted_polynomial_map, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have blocks_eq : M.toBlocks₂₂ =
        (witt_eval_hom_witt_vector_polynomial_idioms p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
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

end bounded_height_framework_2.witt_vector_valuation_filtration

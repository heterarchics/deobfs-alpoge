import Proofs.subvariety_filtration

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.algebraic_group_decomposition
open Submodule Module Finset

variable {K : Type} [Field K] [Algebra K ℂ]

def diophantine_approximation_condition_form_preservation_diophantine (K : Type) [Field K] [Algebra K ℂ] (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(span K (insert 1 S) ^ n) ∧ finrank K ↥(span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

theorem submodule_mul_monotone_right (A : Submodule K ℂ) {B C : Submodule K ℂ} (h : B ≤ C) : A * B ≤ A * C :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_mul ha (h hb)

theorem ultrafilter_prod {U B Y : Submodule K ℂ} (h : U * Y ≤ B * Y) (n : ℕ) : U ^ n * Y ≤ B ^ n * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
    refine (submodule_mul_monotone_right _ h).trans ?_
    rw [mul_left_comm]
    exact submodule_mul_monotone_right _ ih

theorem mem_filtration_prod {ι : Type} (A : Submodule K ℂ) (s : Finset ι) {f : ι → ℂ} {d : ι → ℕ} (h : ∀ i ∈ s, f i ∈ A ^ d i) :
    ∏ i ∈ s, f i ∈ A ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, pow_zero]; exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, pow_add]
    exact mul_mem_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem property_C_monotone {U W : Submodule K ℂ} {b : ℂ} (index_three : b ≠ 0) (h : ∀ x ∈ U, b * x ∈ W) (hW : Module.Finite K W) {n : ℕ}
    (hn : finrank K W ≤ n) : Module.Finite K U ∧ finrank K U ≤ n := by
  have inj : Function.Injective ((LinearMap.mulLeft K b).restrict (p := U) (q := W) h) := fun x y e =>
    Subtype.ext (mul_left_cancel₀ index_three (congrArg Subtype.val e))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans hn⟩

theorem one_mem' (S : Set ℂ) : (1 : ℂ) ∈ span K (insert 1 S) := subset_span (Set.mem_insert _ _)

theorem sub_pow_mono (S : Set ℂ) {a b : ℕ} (h : a ≤ b) : span K (insert 1 S) ^ a ≤ span K (insert 1 S) ^ b :=
  pow_le_pow_right' (Submodule.one_le.2 (one_mem' S)) h

theorem span_insert_one_pow_subset {S S' : Set ℂ} (h : S' ⊆ S) (n : ℕ) : span K (insert 1 S') ^ n ≤ span K (insert 1 S) ^ n :=
  pow_le_pow_left' (span_mono (Set.insert_subset_insert h)) n

theorem product_of_powers_of_two_bound {S : Set ℂ} {c r : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) {ι : Type} [Fintype ι] (y : ι → ℂ) (e n : ℕ) :
    Module.Finite K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ∧
      finrank K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ≤
        c * Fintype.card ι * (e + 1) ^ r * (n + 1) ^ r := by
  obtain ⟨h1, h2⟩ := h ((e + 1) * n)
  generalize span K (insert 1 S) ^ ((e + 1) * n) = A at h1 h2 ⊢
  let φ : (ι → A) →ₗ[K] ℂ := ∑ i, LinearMap.mulRight K (y i) ∘ₗ A.subtype ∘ₗ LinearMap.proj i
  have le : A * span K (Set.range y) ≤ LinearMap.range φ := Submodule.mul_le.2 fun a ha b hb => by
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hb
    exact ⟨fun i => t i • ⟨a, ha⟩, by simp [φ, LinearMap.sum_apply, Finset.mul_sum]⟩
  refine property_C_monotone one_ne_zero (fun x hx => by rw [one_mul]; exact le hx) inferInstance
    ((LinearMap.finrank_range_le φ).trans ?_)
  rw [Module.finrank_pi_fintype, sum_const, smul_eq_mul, card_univ, mul_assoc (c * _), ← mul_pow, mul_comm c, mul_assoc]
  exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)))

def monomial_two_var (T : Finset ℂ) (a : T → ℕ) : ℂ := ∏ y : T, (y : ℂ) ^ a y

open Classical in
theorem monomial_prod_mul (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : monomial_two_var T (Pi.single y k + a) = (y : ℂ) ^ k * monomial_two_var T a := by
  simp only [monomial_two_var, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [prod_eq_single y (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

open Classical in
theorem bind_add_distributive (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : ∑ z, (Pi.single y k + a : T → ℕ) z = k + ∑ z, a z := by
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true]

theorem span_insert_one_pow_le_monomial_set (T : Finset ℂ) (n : ℕ) :
    span K (insert 1 (T : Set ℂ)) ^ n ≤ span K {x | ∃ a, ∑ y, a y ≤ n ∧ x = monomial_two_var T a} := by
  classical
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.2 (subset_span ⟨0, by simp, by simp [monomial_two_var]⟩)
  | succ n ih =>
    rw [pow_succ']
    refine (submodule_mul_monotone_right _ ih).trans ?_
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨y, rfl | hy, _, ⟨a, ha, rfl⟩, rfl⟩
    · exact ⟨a, by omega, one_mul _⟩
    · exact ⟨Pi.single ⟨y, hy⟩ 1 + a, by rw [bind_add_distributive]; omega, by rw [monomial_prod_mul, pow_one]⟩

theorem aeval_monomial_in_V (T : Finset ℂ) {k : ℕ} {a : T → ℕ} (h : ∀ y, a y < k) :
    monomial_two_var T a ∈ span K (Set.range fun a : T → Fin k => monomial_two_var T fun y => a y) := subset_span ⟨fun y => ⟨a y, h y⟩, rfl⟩

theorem of_card_le_r (T : Finset ℂ) {r : ℕ} (h : T.card ≤ r) : diophantine_approximation_condition_form_preservation_diophantine K T 1 r := fun n => by
  classical
  refine property_C_monotone one_ne_zero (W := span K (Set.range fun a : T → Fin (n + 1) => monomial_two_var T fun y => a y)) (fun x hx => ?_)
    (Module.Finite.iff_fg.2 (fg_span (Set.finite_range _))) ((finrank_range_le_card _).trans ?_)
  · rw [one_mul]
    refine span_le.2 ?_ (span_insert_one_pow_le_monomial_set T n hx)
    rintro _ ⟨a, ha, rfl⟩
    exact aeval_monomial_in_V T fun y => Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha)
  · simpa using Nat.pow_le_pow_right (Nat.succ_pos n) h

theorem sub_2 {S S' : Set ℂ} {c r : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (hS : S' ⊆ S) : diophantine_approximation_condition_form_preservation_diophantine K S' c r := fun n =>
  property_C_monotone one_ne_zero (fun x hx => by rw [one_mul]; exact span_insert_one_pow_subset hS n hx) (h n).1 (h n).2

theorem insert_root {S : Set ℂ} {c r e : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) {y : ℂ} {P : Polynomial ℂ} (P0 : P ≠ 0) (poly_q : P.natDegree ≤ e)
    (lie_adjoint_and_bilinear_forms : P.eval y = 0) (gaussian_sum_period_domain : ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) : diophantine_approximation_condition_form_preservation_diophantine K (insert y S) (c * (e + 1) ^ (r + 1)) r := by
  intro n
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun i : Fin P.natDegree => y ^ (i : ℕ)) with hY
  have hy : ∀ i < P.natDegree, y ^ i ∈ Y := fun i hi => subset_span ⟨⟨i, hi⟩, rfl⟩
  have d0 : 0 < P.natDegree := Polynomial.natDegree_pos_of_eval₂_root P0 (RingHom.id ℂ) lie_adjoint_and_bilinear_forms fun _ h => h
  have least_value_vanishing : ∀ k, P.coeff k ∈ A ^ (e + 1) := fun k => sub_pow_mono S (Nat.le_succ e) (gaussian_sum_period_domain k)
  have l1 : span K {P.leadingCoeff} * span K (insert 1 (insert y S)) * Y ≤ A ^ (e + 1) * Y := by
    rw [span_mul_span, hY, span_mul_span, span_le, ← hY]
    rintro _ ⟨_, ⟨_, rfl, z, hz, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    rw [Set.insert_comm] at hz
    rcases hz with rfl | hz
    · show _ * z * z ^ (i : ℕ) ∈ _
      rw [mul_assoc, ← pow_succ']
      rcases (Nat.succ_le_of_lt i.2).lt_or_eq with hi | hi
      · exact mul_mem_mul (least_value_vanishing _) (hy _ hi)
      · rw [Polynomial.eval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at lie_adjoint_and_bilinear_forms
        rw [show (i : ℕ) + 1 = P.natDegree from hi, Polynomial.leadingCoeff, ← lie_adjoint_and_bilinear_forms]
        exact neg_mem (sum_mem fun k hk => mul_mem_mul (least_value_vanishing _) (hy _ (Finset.mem_range.1 hk)))
    · exact mul_mem_mul (by rw [pow_succ]; exact mul_mem_mul (gaussian_sum_period_domain _) (subset_span hz)) (hy _ i.2)
  have choice_q_H_pi_bound := ultrafilter_prod l1 n
  rw [← pow_mul] at choice_q_H_pi_bound
  obtain ⟨f1, f2⟩ := product_of_powers_of_two_bound h (fun i : Fin P.natDegree => y ^ (i : ℕ)) e n
  refine property_C_monotone (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.2 P0)) (fun x hx => choice_q_H_pi_bound ?_) f1 (f2.trans ?_)
  · rw [← mul_one (_ * x), mul_pow]
    exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) n) hx) (pow_zero y ▸ hy 0 d0)
  · rw [Fintype.card_fin, pow_succ', ← mul_assoc]
    gcongr
    omega

theorem integrality_transfer_through_injective_map {S : Set ℂ} {c r e : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (T : Finset ℂ) (hT : ∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧
    P.natDegree ≤ e ∧ P.eval y = 0 ∧ ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) :
    diophantine_approximation_condition_form_preservation_diophantine K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert y T hy ih =>
    obtain ⟨P, P0, poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := hT y (mem_insert_self _ _)
    rw [coe_insert, Set.union_insert, card_insert_of_notMem hy, pow_succ _ T.card, ← mul_assoc]
    exact insert_root (ih fun z hz => hT z (mem_insert_of_mem hz)) P0 poly_q lie_adjoint_and_bilinear_forms fun k => span_insert_one_pow_subset Set.subset_union_left e (gaussian_sum_period_domain k)

theorem union_fourth_power {S : Set ℂ} {c r e : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (T : Finset ℂ)
    (hT : ∀ y ∈ T, y ^ 4 ∈ span K (insert 1 S) ^ e * span K (T : Set ℂ)) :
    diophantine_approximation_condition_form_preservation_diophantine K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r := fun n => by
  classical
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun a : T → Fin 4 => monomial_two_var T fun y => a y) with hY
  have low : ∀ k (a : T → ℕ), (∀ y, a y < 4) → monomial_two_var T a ∈ A ^ k * Y := fun k a ha =>
    one_mul (monomial_two_var T a) ▸ mul_mem_mul (one_pow (M := ℂ) k ▸ pow_mem_pow _ (one_mem' S) k) (aeval_monomial_in_V T ha)
  have l1 : ∀ k (a : T → ℕ), ∑ y, a y ≤ k → monomial_two_var T a ∈ A ^ (e * k) * Y := fun k => by
    induction k with
    | zero => exact fun a ha => low _ a fun y =>
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha).trans_lt (by norm_num)
    | succ k ih =>
      intro a ha
      by_cases h4 : ∀ y, a y < 4
      · exact low _ a h4
      push Not at h4
      obtain ⟨y, hy⟩ := h4
      obtain ⟨a', rfl⟩ : ∃ a' : T → ℕ, a = Pi.single y 4 + a' := ⟨a - Pi.single y 4, funext fun z => by
        by_cases hz : z = y
        · subst hz; simp; omega
        · simp [hz]⟩
      have l : span K (T : Set ℂ) * span K {monomial_two_var T a'} ≤ A ^ (e * k) * Y := by
        rw [span_mul_span, span_le]
        rintro _ ⟨z, hz, _, rfl, rfl⟩
        have := ih (Pi.single ⟨z, hz⟩ 1 + a') (by rw [bind_add_distributive] at ha ⊢; omega)
        rwa [monomial_prod_mul, pow_one] at this
      rw [monomial_prod_mul, mul_add, mul_one, add_comm, pow_add, mul_assoc]
      refine submodule_mul_monotone_right _ l ?_
      rw [← mul_assoc]
      exact mul_mem_mul (hT y y.2) (mem_span_singleton_self _)
  have choice_q_H_pi_bound : span K (insert 1 (S ∪ T)) ≤ A * span K (insert 1 (T : Set ℂ)) := span_le.2 (by
    rintro z (rfl | hz | hz)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (one_mem' (K := K) T)
    · simpa only [mul_one, SetLike.mem_coe, hA] using mul_mem_mul (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)) (one_mem' (K := K) T)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)))
  obtain ⟨f1, f2⟩ := product_of_powers_of_two_bound h (fun a : T → Fin 4 => monomial_two_var T fun y => a y) e n
  refine property_C_monotone one_ne_zero (fun x hx => ?_) f1 (by simpa using f2)
  have m_divisible_by_three : span K (insert 1 (T : Set ℂ)) ^ n ≤ A ^ (e * n) * Y := (span_insert_one_pow_le_monomial_set T n).trans (span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩; exact l1 n a ha))
  rw [one_mul, add_mul, one_mul, add_comm, pow_add, mul_assoc]
  refine submodule_mul_monotone_right _ m_divisible_by_three ?_
  rw [← mul_pow]
  exact pow_le_pow_left' choice_q_H_pi_bound n hx

theorem rel_zero_explicit_form {S : Set ℂ} {c r e L : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (hL : L = c * ((r + 1) * e + 1) ^ r) {σ : Type} [Fintype σ]
    (y : σ → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) (ν : (Fin (r + 1) → Fin (L + 1)) → σ → ℕ)
    (inj : Function.Injective ν) (submatrix_2 : ∀ a, ∑ i, ν a i ≤ (r + 1) * L) : ∃ g : _ → K,
      ∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b) ≠ 0 ∧
      MvPolynomial.aeval y (∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b)) = 0 := by
  classical
  obtain ⟨f1, f2⟩ := h ((r + 1) * e * L)
  have mem : ∀ a, ∏ i, y i ^ ν a i ∈ span K (insert 1 S) ^ ((r + 1) * e * L) := fun a => by
    have := mem_filtration_prod _ univ fun i _ => pow_mem_pow _ (hy i) (ν a i)
    rw [← pow_mul] at this
    exact sub_pow_mono S ((Nat.mul_le_mul_left e (submatrix_2 a)).trans (le_of_eq (by ring))) this
  have dep : ¬LinearIndependent K fun a => (⟨_, mem a⟩ : ↥(span K (insert 1 S) ^ ((r + 1) * e * L))) := fun li => by
    have h1 := li.fintype_card_le_finrank.trans f2
    have h2 : c * ((r + 1) * e * L + 1) ^ r ≤ c * ((r + 1) * e + 1) ^ r * (L + 1) ^ r := by
      rw [mul_assoc c, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((r + 1) * e)]) _)
    rw [← hL] at h2
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at h1
    rw [pow_succ'] at h1
    exact absurd (Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)) (by omega)
  obtain ⟨g, g1, a, g2⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨g, fun h0 => g2 ?_, ?_⟩
  · have := congrArg (fun P : MvPolynomial σ K => P.coeff (Finsupp.equivFunOnFinite.symm (ν a))) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
    rw [sum_eq_single a (fun b _ hb => if_neg fun e => hb (inj (Finsupp.equivFunOnFinite.symm.injective e))) (by simp),
      if_pos rfl] at this
    simpa using this
  · have := congrArg Subtype.val g1
    rw [Submodule.coe_sum] at this
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun b _ => ?_) this
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Algebra.smul_def]
    rfl

theorem box_monotonicity {r L : ℕ} (a : Fin (r + 1) → Fin (L + 1)) : ∑ i, (a i : ℕ) ≤ (r + 1) * L :=
  (sum_le_card_nsmul _ _ L fun i _ => Nat.lt_succ_iff.1 (a i).2).trans (by simp)

theorem rel {S : Set ℂ} {c r e : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (y : Fin (r + 1) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧ P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨g, g1, g2⟩ := rel_zero_explicit_form h rfl y hy (fun a i => a i) (fun a b e => funext fun i => Fin.ext (congrFun e i)) box_monotonicity
  refine ⟨_, g1, MvPolynomial.totalDegree_finsetSum_le fun b _ =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans (le_of_eq ?_) (box_monotonicity b)), g2⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]; rfl

theorem auxiliary_polynomial_vanishing_homogeneous {S : Set ℂ} {c r e : ℕ} (h : diophantine_approximation_condition_form_preservation_diophantine K S c r) (y : Fin (r + 2) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 2)) K, P ≠ 0 ∧ P.IsHomogeneous ((r + 1) * (c * ((r + 1) * e + 1) ^ r)) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = c * ((r + 1) * e + 1) ^ r := ⟨_, rfl⟩
  let ν : (Fin (r + 1) → Fin (L + 1)) → Fin (r + 2) → ℕ := fun a => Fin.cons ((r + 1) * L - ∑ i, (a i : ℕ)) fun i => a i
  have submatrix_2 : ∀ a, ∑ i, ν a i = (r + 1) * L := fun a => by
    rw [Fin.sum_univ_succ]; exact Nat.sub_add_cancel (box_monotonicity a)
  obtain ⟨g, g1, g2⟩ := rel_zero_explicit_form h hL y hy ν (fun a b e => funext fun i => Fin.ext (congrFun e i.succ)) fun a => (submatrix_2 a).le
  refine ⟨_, g1, hL ▸ MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => MvPolynomial.isHomogeneous_monomial _ ?_, g2⟩
  rw [Finsupp.degree_eq_sum]; exact submatrix_2 b

theorem to_onnf_abbrev : U.algebraic_group_decomposition := fun K _ _ _ _ => ⟨fun T h => of_card_le_r (K := K) T h, fun h => ⟨fun _ hS => sub_2 (K := K) h hS,
  fun T hT => integrality_transfer_through_injective_map (K := K) h T hT, fun T hT => union_fourth_power (K := K) h T hT, fun y hy => rel (K := K) h y hy⟩⟩

end approximation_growth_bounds.U.algebraic_group_decomposition

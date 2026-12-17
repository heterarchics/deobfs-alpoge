import Proofs.witt_filtration_bounds
import Auxiliary.witt_vector_teichmuller
import Auxiliary.geometric_series_inequalities

section

noncomputable section
open scoped ENNReal

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.partition_series_bounds

variable (p : ℕ) [Fact p.Prime]

open Classical in
def weighted_indicator_function {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b else 0

theorem partition_function_as_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    weighted_ennreal_sum p x A = ∑' b, weighted_indicator_function p x A b := rfl

theorem weight_vector_nonzero_partition_series_bounds {s m : ℕ} (v : Fin s × Fin m) : degree_weight_witt_verschiebung_filtration p v ≠ 0 := by
  simp [degree_weight_witt_verschiebung_filtration, (Fact.out : p.Prime).ne_zero]

theorem bounded_weight_finsupp_finite_partition_series_bounds {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (weight_vector_nonzero_partition_series_bounds p v) b).trans hb

theorem generating_function_identity {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * fiber_card {b | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ A b} =
        weighted_ennreal_sum p x A * (1 - x)⁻¹ := by
  simp only [fiber_card, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, partition_function_as_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [weighted_indicator_function, if_pos hA, ← geometric_series_tail]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [weighted_indicator_function, Set.indicator_apply, hA]

end bounded_height_framework.height_bound_implications.bounded_pole_structure.partition_series_bounds

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_zero_downward {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : valuation_weight_filtration.witt_verschiebung_teichmuller.Z m w) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def verschiebung_zero_subgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w}
  add_mem' hx hy := (valuation_weight_filtration.matroid_isomorphism.witt_vector_add_coeff_below hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def verschiebung_valuation [CharP S p] : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F x := verschiebung_zero_subgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := verschiebung_zero_downward (by omega) (valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul ha hb)

theorem verschiebung_valuation_monotone [CharP S p] : Monotone (verschiebung_valuation p S).F :=
  fun _ _ hxy _ hw => verschiebung_zero_downward (by omega) hw

theorem coeff_add_verschiebung_zero {n : ℕ} (x y : WittVector p S) (hy : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [if_then_pick, if_neg (not_not.2 hl)]
  have hs := valuation_weight_filtration.matroid_isomorphism.witt_vector_add_coeff_below h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [if_then_pick, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, if_then_pick, if_then_pick, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem sum_coeff_verschiebung_zero {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (f i)) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := valuation_weight_filtration.matroid_isomorphism.witt_vector_add_coeff_below (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_mul_verschiebung_zero [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem eval2_coeff_zero_truncation_invariant {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact valuation_weight_filtration.matroid_isomorphism.truncate_above_truncate_id j (a i)
  exact valuation_weight_filtration.witt_truncate_eq_iff.1 h 0 (Nat.zero_le j)

theorem truncation_remainder_coefficient (a : WittVector p S) (j : ℕ) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (a - valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j a) ∧ (a - valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have pred_trace : valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [if_then_pick]
    simp [valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [pred_trace]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [if_then_pick, if_neg (by omega)]
  · rw [if_then_pick, if_pos (by omega)]

end bounded_height_framework.height_bound_implications.bounded_pole_structure

open MvPolynomial bounded_height_framework.height_bound_implications.bounded_pole_structure in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_for_prime_coefficient_recursion : ∀ (p : ℕ) [Fact p.Prime],
    bounded_height_framework.height_bound_implications.bounded_pole_structure.implies_coefficient_recursion p := by
  intro p _
  unfold bounded_height_framework.height_bound_implications.bounded_pole_structure.implies_coefficient_recursion bounded_height_framework.height_bound_implications.bounded_pole_structure.coeff_derivative_frobenius_identity
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => valuation_weight_filtration.matroid_isomorphism.sqrt_eight_lambda_eta j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have morphism_evaluation_at_points : ∀ i, valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (h i) := fun i => (truncation_remainder_coefficient (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (verschiebung_valuation p S) 0
      (j + 1) P.totalDegree t h P verschiebung_valuation_monotone
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      verschiebung_zero_downward (by simp) (morphism_evaluation_at_points i)⟩) le_rfl).2
  have h_sum_eq_2 : t + h = a := by funext i; simp [hh]
  rw [h_sum_eq_2] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have eval_eq_one : valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 2) R := verschiebung_zero_downward (by simp; omega) hT'
  have log_height_bound : ∀ i ∈ (Finset.univ : Finset σ), valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => verschiebung_zero_downward (by simp) (valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (morphism_evaluation_at_points i))
  have hsum := sum_coeff_verschiebung_zero Finset.univ _ (j + 1) log_height_bound
  have hY := valuation_weight_filtration.matroid_isomorphism.witt_vector_add_coeff_below hsum.1 (verschiebung_zero_downward (by omega) eval_eq_one)
  have nonvanishing_product_lambda_action_and_filtration : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [nonvanishing_product_lambda_action_and_filtration, coeff_add_verschiebung_zero _ _ hY.1, hY.2, hsum.2, eval_eq_one (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_verschiebung_zero _ _ (morphism_evaluation_at_points i), ht, eval2_coeff_zero_truncation_invariant, (truncation_remainder_coefficient (a i) j).2]

end

end

section

noncomputable section

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure

open MvPolynomial valuation_weight_filtration

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def linearized_difference_witt_verschiebung_filtration (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem linearized_difference_apply (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    linearized_difference_witt_verschiebung_filtration c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def filtration_membership_with_derivatives (c : Λ →+* W) (Ψ : step_function_structure_entropy_decomposition_determinant W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    linearized_difference_witt_verschiebung_filtration c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : step_function_structure_entropy_decomposition_determinant W} {κ δ : ℕ} {a h : σ → W}

theorem filtration_membership_with_derivatives.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : filtration_membership_with_derivatives c Ψ κ δ a h d P)
    (hQ : filtration_membership_with_derivatives c Ψ κ δ a h d Q) : filtration_membership_with_derivatives c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem filtration_membership_with_derivatives.zero_2 (d : ℕ) : filtration_membership_with_derivatives c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem filtration_membership_with_derivatives.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : filtration_membership_with_derivatives c Ψ κ δ a h d P) : filtration_membership_with_derivatives c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem height_zero_bound_for_constants (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    filtration_membership_with_derivatives c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [linearized_difference_apply]

theorem filtration_membership_with_derivatives.height_bound_mul_variable (hΨ : Monotone Ψ.F) (homogeneous_degree : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : filtration_membership_with_derivatives c Ψ κ δ a h d Q) (i : σ) :
    filtration_membership_with_derivatives c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (homogeneous_degree i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (homogeneous_degree k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have lin_diff_eq : linearized_difference_witt_verschiebung_filtration c a h (X i * Q) =
        (a i + h i) * linearized_difference_witt_verschiebung_filtration c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [linearized_difference_apply, linearized_difference_apply, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [lin_diff_eq]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem filtration_membership_with_derivatives.height_bound_mul_variable_power (hΨ : Monotone Ψ.F)
    (homogeneous_degree : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : filtration_membership_with_derivatives c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    filtration_membership_with_derivatives c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.height_bound_mul_variable hΨ homogeneous_degree i

theorem boundedness_monomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (homogeneous_degree : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    filtration_membership_with_derivatives c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact height_zero_bound_for_constants hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.height_bound_mul_variable_power hΨ homogeneous_degree x b

theorem multivariate_polynomial_filtration_bound_conclusion : eval2_filtration_properties := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc homogeneous_degree hg
  have hP : filtration_membership_with_derivatives c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (filtration_membership_with_derivatives c Ψ κ δ a h g) (fun _ _ => filtration_membership_with_derivatives.add)
      (filtration_membership_with_derivatives.zero_2 g) fun m hm => ?_
    exact (boundedness_monomial hΨ hc homogeneous_degree m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [linearized_difference_apply] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end bounded_height_framework.height_bound_implications.bounded_pole_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open scoped ENNReal

theorem euler_product_factorization (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ degree_weight_witt_verschiebung_filtration p v)⁻¹ := by
  rw [← valuation_weight_filtration.fintype_prod_pow_sum_eq_inv_one_minus]
  unfold weighted_ennreal_sum
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem euler_factor_nonzero_finite (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [euler_product_factorization]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : degree_weight_witt_verschiebung_filtration p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def half_pow_inv_N (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem half_pow_inv_N_pow_N {N : ℕ} (hN : N ≠ 0) : half_pow_inv_N N ^ N = 2⁻¹ := by
  unfold half_pow_inv_N
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem half_pow_inv_N_pos (N : ℕ) : 0 < half_pow_inv_N N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem half_pow_inv_N_lt_one {N : ℕ} (hN : N ≠ 0) : half_pow_inv_N N < 1 := by
  by_contra h
  have h1 : 1 ≤ half_pow_inv_N N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [half_pow_inv_N_pow_N hN] at h1
  exact absurd h1 (by norm_num)

end bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_for_all_primes : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.bounded_pole_structure.existence_nontrivial_filtration_element p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := bounded_height_framework.height_bound_implications.bounded_pole_structure.half_pow_inv_N_lt_one hN
  exact ⟨_, bounded_height_framework.height_bound_implications.bounded_pole_structure.half_pow_inv_N_pos _, hx, bounded_height_framework.height_bound_implications.bounded_pole_structure.half_pow_inv_N_pow_N hN,
    bounded_height_framework.height_bound_implications.bounded_pole_structure.euler_factor_nonzero_finite p hx⟩

end

end

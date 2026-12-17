import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

section Norms
variable {E : Type} [Field E] [NumberField E]

private theorem cone_norm_one (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) : w.norm 1 = 1 := by
  have h := ((hP E).1 w 1 1).1
  rw [one_mul] at h
  have kernel_nonzero : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (((hP E).1 w 1 1).2.2.2.1.mp h0)
  have h2 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ kernel_nonzero h2

private def cone_norm_monoid_hom (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) : E →*₀ ℝ where
  toFun := w.norm
  map_zero' := ((hP E).1 w 0 0).2.2.2.1.mpr rfl
  map_one' := cone_norm_one hP w
  map_mul' x y := ((hP E).1 w x y).1

private theorem cone_norm_pow (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) (x : E) (k : ℕ) : w.norm (x ^ k) = w.norm x ^ k :=
  map_pow (cone_norm_monoid_hom hP w) x k

private theorem cone_norm_neg (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) (x : E) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← ((hP E).1 w (-1) (-1)).1, neg_one_mul, neg_neg, cone_norm_one hP w]
  have h0 : 0 ≤ w.norm (-1) := ((hP E).1 w (-1) 1).2.2.1
  have hm : w.norm (-1) = 1 := by
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exact h
    · linarith
  rw [neg_eq_neg_one_mul, ((hP E).1 w (-1) x).1, hm, one_mul]

private theorem cone_norm_natCast_bound (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) (k : ℕ) :
    w.norm (k : E) ≤ w.bound 2 ^ k := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction k with
  | zero =>
    rw [Nat.cast_zero, pow_zero, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact zero_le_one
  | succ k ih =>
    push_cast
    calc w.norm ((k : E) + 1) ≤ w.bound 2 * max (w.norm (k : E)) (w.norm 1) := ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * w.bound 2 ^ k :=
        mul_le_mul_of_nonneg_left (max_le ih (by rw [cone_norm_one hP w]; exact one_le_pow₀ hb))
          (by linarith)
      _ = w.bound 2 ^ (k + 1) := by ring

private theorem cone_norm_intCast_bound (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) (m : ℤ) :
    w.norm (m : E) ≤ w.bound 2 ^ m.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.cast_natCast, Int.natAbs_natCast]
    exact cone_norm_natCast_bound hP w k
  · rw [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, cone_norm_neg hP w]
    exact cone_norm_natCast_bound hP w k

private theorem cone_norm_finset_sum_bound (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) {ι : Type} (S : Finset ι) (f : ι → E)
    (k : ι → ℕ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ S, w.norm (f i) ≤ w.bound 2 ^ k i * M) :
    w.norm (∑ i ∈ S, f i) ≤ w.bound 2 ^ (∑ i ∈ S, (k i + 1)) * M := by
  classical
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact mul_nonneg (pow_nonneg (by linarith) _) hM
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w.norm (f a + ∑ i ∈ S, f i) ≤ w.bound 2 * max (w.norm (f a)) (w.norm (∑ i ∈ S, f i)) :=
          ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ (k a + ∑ i ∈ S, (k i + 1)) * M) := by
          refine mul_le_mul_of_nonneg_left (max_le (h1.trans ?_) (h2.trans ?_)) (by linarith)
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_right _ _)) hM
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_left _ _)) hM
      _ = w.bound 2 ^ (k a + 1 + ∑ i ∈ S, (k i + 1)) * M := by ring

private theorem cone_norm_aeval_mvPolynomial_bound (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (h_deg_le : bounded_height_number_field_structure g P) (t : σ → E) {M : ℝ} (hM : 1 ≤ M) (ht : ∀ l, w.norm (t l) ≤ M) :
    w.norm (aeval t P) ≤ w.bound 2 ^ 2 ^ (g + 1) * M ^ g := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have omega1_relation : 0 ≤ M := by linarith
  have quadratic_form_real_part_nonnegativity : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  rw [aeval_def, eval₂_eq]
  have log_height_bound : ∀ a ∈ P.support, w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) ≤
      w.bound 2 ^ (P.coeff a).natAbs * M ^ g := by
    intro a ha
    have hmul : w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) =
        w.norm (algebraMap ℤ E (P.coeff a)) * ∏ i ∈ a.support, w.norm (t i) ^ a i := by
      change cone_norm_monoid_hom hP w _ = cone_norm_monoid_hom hP w _ * ∏ i ∈ a.support, cone_norm_monoid_hom hP w (t i) ^ a i
      rw [map_mul, map_prod]
      simp only [map_pow]
    rw [hmul]
    have hc : w.norm (algebraMap ℤ E (P.coeff a)) ≤ w.bound 2 ^ (P.coeff a).natAbs := by
      rw [eq_intCast]
      exact cone_norm_intCast_bound hP w _
    have H_product_rule : ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ M ^ g := by
      calc ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ ∏ i ∈ a.support, M ^ a i :=
            Finset.prod_le_prod₀ (fun i _ => pow_nonneg (quadratic_form_real_part_nonnegativity _) _) (fun i _ => pow_le_pow_left₀ (quadratic_form_real_part_nonnegativity _) (ht i) _)
        _ = M ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ g := pow_le_pow_right₀ hM ((le_totalDegree ha).trans h_deg_le.1)
    exact mul_le_mul hc H_product_rule (Finset.prod_nonneg fun i _ => pow_nonneg (quadratic_form_real_part_nonnegativity _) _)
      (pow_nonneg (by linarith) _)
  refine (cone_norm_finset_sum_bound hP w _ _ _ (pow_nonneg omega1_relation g) log_height_bound).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb ?_) (pow_nonneg omega1_relation g)
  calc ∑ a ∈ P.support, ((P.coeff a).natAbs + 1) ≤ ∑ a ∈ P.support, 2 * (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a ha => by
          have := Int.natAbs_pos.mpr (mem_support_iff.mp ha)
          omega
    _ = 2 * ∑ a ∈ P.support, (P.coeff a).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 ^ g := Nat.mul_le_mul_left 2 h_deg_le.2
    _ = 2 ^ (g + 1) := by ring

private theorem cone_norm_leadingCoeff_bound (hP : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation E) {σ : Type} {s : ℕ}
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : bounded_univariate_poly_of_mv s Q) (t : σ → E) (ξ : E) {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ l, w.norm (t l) ≤ M) (hξ : 1 ≤ w.norm ξ) (h0 : Q.eval₂ (aeval t).toRingHom ξ = 0) :
    w.norm (aeval t Q.leadingCoeff) * w.norm ξ ≤ w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have corollary_Q : 0 ≤ w.bound 2 := by linarith
  have omega1_relation : 0 ≤ M := by linarith
  have quadratic_form_real_part_nonnegativity : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  have hmul : ∀ x y : E, w.norm (x * y) = w.norm x * w.norm y := fun x y => ((hP E).1 w x y).1
  set A : ℝ := w.bound 2 ^ 2 ^ (s + 1) * M ^ s with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := mul_nonneg (pow_nonneg corollary_Q _) (pow_nonneg omega1_relation _)
  have hA : ∀ i, w.norm (aeval t (Q.coeff i)) ≤ A := fun i => cone_norm_aeval_mvPolynomial_bound hP w (hQ.2 i) t hM ht
  have hR : w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s = w.bound 2 ^ s * A := by rw [ha_def_2, pow_add]; ring
  rw [hR]
  by_cases hd : Q.natDegree = 0
  · have hlc : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
    have k_nonneg : aeval t (Q.coeff 0) = 0 := h0
    rw [hlc, k_nonneg, ((hP E).1 w 0 0).2.2.2.1.mpr rfl, zero_mul]
    exact mul_nonneg (pow_nonneg corollary_Q _) h_poly_coeff_nonneg
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [Polynomial.eval₂_eq_sum_range, hD, Finset.sum_range_succ] at h0
  have hlc : Q.leadingCoeff = Q.coeff (D + 1) := by rw [Polynomial.leadingCoeff, hD]
  have k_nonneg : ∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i + aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = 0 :=
    h0
  have heq : aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = -∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i := by
    linear_combination k_nonneg
  have hsum := cone_norm_finset_sum_bound hP w (Finset.range (D + 1)) (fun i => aeval t (Q.coeff i) * ξ ^ i) (fun _ => 0)
    (M := A * w.norm ξ ^ D) (mul_nonneg h_poly_coeff_nonneg (pow_nonneg (quadratic_form_real_part_nonnegativity _) _)) (fun i hi => by
      rw [pow_zero, one_mul, hmul, cone_norm_pow hP w]
      exact mul_le_mul (hA i) (pow_le_pow_right₀ hξ (by have := Finset.mem_range.mp hi; omega))
        (pow_nonneg (quadratic_form_real_part_nonnegativity _) _) h_poly_coeff_nonneg)
  simp only [zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hDs : D + 1 ≤ s := by have := hQ.1; omega
  have key : w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D ≤ w.bound 2 ^ s * A * w.norm ξ ^ D := by
    calc w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D
        = w.norm (aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1)) := by rw [hmul, cone_norm_pow hP w, pow_succ]; ring
      _ = w.norm (∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i) := by rw [heq, cone_norm_neg hP w]
      _ ≤ w.bound 2 ^ (D + 1) * (A * w.norm ξ ^ D) := hsum
      _ ≤ w.bound 2 ^ s * (A * w.norm ξ ^ D) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hDs) (mul_nonneg h_poly_coeff_nonneg (pow_nonneg (quadratic_form_real_part_nonnegativity _) _))
      _ = w.bound 2 ^ s * A * w.norm ξ ^ D := by ring
  have hpos : 0 < w.norm ξ ^ D := pow_pos (by linarith) D
  rw [hlc]
  exact le_of_mul_le_mul_right key hpos

end Norms

private theorem option_equiv_eval_const {E σ : Type} [Field E] (P : MvPolynomial (Option σ) ℤ) (t : σ → E) (ξ : E) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval t).toRingHom ξ = aeval (fun o => o.elim ξ t) P := by
  have h : ((Polynomial.eval₂RingHom (aeval t).toRingHom ξ).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim ξ t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private theorem optionEquivLeft_preserves_degree_bound {σ : Type} {s : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : bounded_height_number_field_structure s P) : bounded_univariate_poly_of_mv s (optionEquivLeft ℤ σ P) :=
  (bounded_poly_closure_properties_holds σ Empty s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P h

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Empty g g' H H).1 h hb, homogeneous_form_eval_diophantine_approximation_main_2⟩

private theorem algebraic_independence_degree2 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) (l : τ) :
    bounded_dependence_with_constant 2 y (y l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact absurd (MvPolynomial.X_injective h) (by simp)
  · have hX : ∀ i : Option τ, bounded_height_number_field_structure 1 (MvPolynomial.X i : MvPolynomial (Option τ) ℤ) :=
      (bounded_poly_closure_properties_holds (Option τ) Empty 1 1 0 0).2.2.1
    have hneg := (bounded_poly_closure_properties_holds (Option τ) Empty 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
    rw [sub_eq_add_neg]
    exact (bounded_poly_closure_properties_holds (Option τ) Empty 1 1 (MvPolynomial.X none) _).2.2.2.2.2.1 (hX _) hneg
  · simp

private theorem aeval_tau_nonzero {n : ℕ} (Y : transcendence_cone_data n) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) :
    aeval Y.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval Y.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := Y.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem iterate_lower_bound_cone_fundamental_theory {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ k b, b + 2 * k ≤ G^[k] b
  | 0, b => by simp
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    have h1 := iterate_lower_bound_cone_fundamental_theory hG k (G b)
    have h2 : b + 2 ≤ G b := (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
    omega

private theorem iterate_monotone_cone_fundamental_theory_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) ((Nat.le_add_right _ _).trans (iterate_lower_bound_cone_fundamental_theory hG k b))

private theorem val_zero_cone_fundamental_theory {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) : z.val 0 = 0 := by
  simp only [ring_hom_data.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem cone_lift_preserves_weight_bound_main : cone_lift_preserves_weight_bound := by
  intro hP G G' hL hC hV s n Y E _ _ z hns hgen
  have hG := hL.1
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remainder_13, -⟩ := hC s n hns
  set g := G s with hg
  have hG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (iterate_monotone_cone_fundamental_theory_2 hG hi s).trans (hL.2 s)
  have hsg : s + 2 ≤ g := iterate_lower_bound_cone_fundamental_theory hG 1 s
  have h_thousand_le : G g ≤ G' s := hG' 2 (by norm_num)
  have h_ratio_well_def : Y.good_hypothesis z (G g) := fun f hf => hgen f (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h_thousand_le hf)
  obtain ⟨-, -, weighted_monomial_function⟩ := hV g n Y E z (by omega) h_ratio_well_def
  set t : Fin n → E := z.val ∘ Y.τ with ht
  have hτ : ∀ l, bounded_dependence_with_constant g Y.τ (Y.τ l) := fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (by omega) (algebraic_independence_degree2 Y.τ l)
  have h_def_eq : aeval t H ≠ 0 := by
    intro h
    exact aeval_tau_nonzero Y h_alg_indep_apply (((weighted_monomial_function (Fin n) Y.τ hτ).1 H).2 h_second_component_24 h)
  set b : valuation_subring_data_reduced_basis_valuation E → ℝ := fun w : valuation_subring_data_reduced_basis_valuation E => w.bound 2 with hb
  set M : valuation_subring_data_reduced_basis_valuation E → ℝ := fun w : valuation_subring_data_reduced_basis_valuation E => ⨆ i, w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i) with matrix_def_proof
  have hb1 : ∀ w : valuation_subring_data_reduced_basis_valuation E, 1 ≤ b w := fun w => ((hP E).2.1 w 2 2).1
  have hM1 : ∀ w : valuation_subring_data_reduced_basis_valuation E, 1 ≤ M w := by
    intro w
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove 0
    simpa [cone_norm_one hP w] using this
  have h_tm_bound : ∀ (w : valuation_subring_data_reduced_basis_valuation E) l, w.norm (t l) ≤ M w := by
    intro w l
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove l.succ
    simpa using this
  have height_bound : ∀ w : valuation_subring_data_reduced_basis_valuation E, w.norm (aeval t H) ≤ b w ^ 2 ^ (g + 1) * M w ^ g :=
    fun w => cone_norm_aeval_mvPolynomial_bound hP w h_second_component_24 t (hM1 w) (h_tm_bound w)
  have h_h_pos : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 < w.norm (aeval t H) := fun w =>
    lt_of_le_of_ne ((hP E).1 w _ 0).2.2.1 (fun h => h_def_eq (((hP E).1 w _ 0).2.2.2.1.mp h.symm))
  set k₁ : ℕ := s + 2 ^ (s + 1) + 2 ^ (g + 1) with hk₁
  set k₂ : ℕ := s + g with hk₂
  let c : valuation_subring_data_reduced_basis_valuation E → ℝ := fun w : valuation_subring_data_reduced_basis_valuation E => k₁ * log (b w) + k₂ * log (M w) - log (w.norm (aeval t H))
  have h_logb_mul_log : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 ≤ log (b w) := fun w => log_nonneg (hb1 w)
  have h_log_nonneg_4 : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 ≤ log (M w) := fun w => log_nonneg (hM1 w)
  have bm_def : ∀ w : valuation_subring_data_reduced_basis_valuation E, log (b w ^ k₁ * M w ^ k₂) = k₁ * log (b w) + k₂ * log (M w) := fun w => by
    rw [log_mul (by have := hb1 w; positivity) (by have := hM1 w; positivity), log_pow, log_pow]
  have l_maps_to_zero : ∀ w : valuation_subring_data_reduced_basis_valuation E, w.norm (aeval t H) ≤ b w ^ k₁ * M w ^ k₂ := by
    intro w
    refine (height_bound w).trans (mul_le_mul (pow_le_pow_right₀ (hb1 w) le_add_self)
      (pow_le_pow_right₀ (hM1 w) le_add_self) (by have := hM1 w; positivity) (by have := hb1 w; positivity))
  have hc0 : ∀ w : valuation_subring_data_reduced_basis_valuation E, 0 ≤ c w := by
    intro w
    have := log_le_log (h_h_pos w) (l_maps_to_zero w)
    rw [bm_def] at this
    simp only [c]
    linarith
  have degree_bound_eq_2 : ∀ (w : valuation_subring_data_reduced_basis_valuation E) x, bounded_dependence_with_constant s Y.τ x → log (w.norm (z.val x)) ≤ c w := by
    intro w x hx
    obtain ⟨P, hP0, hPb, hPx⟩ := hx
    have hw' : ∀ i, bounded_dependence_with_constant g Y.τ ((fun o : Option (Fin n) => o.elim x Y.τ) i) := by
      rintro (_ | l)
      · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (by omega) ⟨P, hP0, hPb, hPx⟩
      · exact hτ l
    have complex_sign_to_zmod2 := ((weighted_monomial_function (Option (Fin n)) _ hw').1 P).1
    rw [hPx, val_zero_cone_fundamental_theory] at complex_sign_to_zmod2
    have option_elim_eq : (fun o : Option (Fin n) => o.elim (z.val x) t) =
        z.val ∘ (fun o : Option (Fin n) => o.elim x Y.τ) := by
      funext o
      cases o <;> rfl
    have h0 : (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval t).toRingHom (z.val x) = 0 := by
      rw [option_equiv_eval_const, option_elim_eq, ← complex_sign_to_zmod2]
    have hQb := optionEquivLeft_preserves_degree_bound hPb
    have h_log_height_nonneg_2 : optionEquivLeft ℤ (Fin n) P ≠ 0 := fun h =>
      hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
    obtain ⟨c', c_norm_bound, kernel_ball_eq⟩ := h_remainder_13 _ (Polynomial.leadingCoeff_ne_zero.mpr h_log_height_nonneg_2) (hQb.2 _)
    by_cases hξ : w.norm (z.val x) ≤ 1
    · exact (log_nonpos ((hP E).1 w _ 0).2.2.1 hξ).trans (hc0 w)
    · replace hξ := not_le.mp hξ
      have bounded_integral_power_and_root := cone_norm_leadingCoeff_bound hP w _ hQb t (z.val x) (hM1 w) (h_tm_bound w) hξ.le h0
      have hc' := cone_norm_aeval_mvPolynomial_bound hP w c_norm_bound t (hM1 w) (h_tm_bound w)
      have corollary_Q : 0 ≤ b w := zero_le_one.trans (hb1 w)
      have omega1_relation : 0 ≤ M w := zero_le_one.trans (hM1 w)
      have h_norm_bound : w.norm (aeval t H) * w.norm (z.val x) ≤ b w ^ k₁ * M w ^ k₂ := by
        rw [kernel_ball_eq, map_mul, ((hP E).1 w _ _).1]
        calc _ = (w.norm (aeval t (optionEquivLeft ℤ (Fin n) P).leadingCoeff) * w.norm (z.val x)) *
              w.norm (aeval t c') := by ring
          _ ≤ (b w ^ (s + 2 ^ (s + 1)) * M w ^ s) * (b w ^ 2 ^ (g + 1) * M w ^ g) :=
            mul_le_mul bounded_integral_power_and_root hc' ((hP E).1 w _ 0).2.2.1 (by positivity)
          _ = b w ^ k₁ * M w ^ k₂ := by rw [hk₁, hk₂]; ring
      have nonvanishing_log_representation := log_le_log (mul_pos (h_h_pos w) (by linarith)) h_norm_bound
      rw [log_mul (h_h_pos w).ne' (by linarith), bm_def] at nonvanishing_log_representation
      simp only [c]
      linarith
  have support_finite_5 : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (b w)).Finite := by
    by_contra hinf
    have h1 : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.bound 2) = 0 := finsum_of_infinite_support hinf
    have h2 := (hP E).2.2.2.1 2
    rw [h1] at h2
    have hd : 0 < finrank ℚ E := Module.finrank_pos
    have hl : 0 < log (((2 : ℕ+) : ℕ) : ℝ) := by simpa using Real.log_pos one_lt_two
    have : (0 : ℝ) < 2 * finrank ℚ E * log (((2 : ℕ+) : ℕ) : ℝ) := by positivity
    linarith
  have h_support_finite : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (M w)).Finite := by
    have hsub : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (M w)) ⊆
        ⋃ l : Fin n, {w : valuation_subring_data_reduced_basis_valuation E | t l ≠ 0 ∧ w.norm (t l) ≠ 1} := by
      intro w hw
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hw
      have hle : M w ≤ 1 := by
        simp only [matrix_def_proof]
        apply ciSup_le
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · simp [cone_norm_one hP w]
        · simp only [Fin.cons_succ]
          by_cases h0 : t l = 0
          · rw [h0, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
            exact zero_le_one
          · exact (by by_contra h1; exact hnot l ⟨h0, h1⟩ : w.norm (t l) = 1).le
      simp [le_antisymm hle (hM1 w)]
    refine (Set.finite_iUnion fun l => ?_).subset hsub
    by_cases h0 : t l = 0
    · simp [h0]
    · exact ((hP E).2.2.1 (t l) h0).1.subset (fun w hw => hw.2)
  have h_support_finite_4 : (Function.support fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (aeval t H))).Finite :=
    ((hP E).2.2.1 _ h_def_eq).1.subset (fun w hw h => hw (by simp [h]))
  refine ⟨c, ?_, ?_, fun w => ⟨hc0 w, fun x hx => degree_bound_eq_2 w x hx⟩⟩
  · refine ((support_finite_5.union h_support_finite).union h_support_finite_4).subset ?_
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    apply hw
    simp only [c, hnot.1.1, hnot.1.2, hnot.2, mul_zero, add_zero, sub_zero]
  · have h_sum_eq : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (b w) = 2 * finrank ℚ E * log 2 := by
      simpa using (hP E).2.2.2.1 2
    have h_log_height_sum : Y.log_height_with_one z = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (M w) := by
      have hx : (Fin.cons 1 t : Fin (n + 1) → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      exact (hP E).2.2.2.2 (Fin (n + 1)) _ hx
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ Y.log_height_with_one z := h_log_height_sum ▸ finsum_nonneg h_log_nonneg_4
    have hsum : ∑ᶠ w, c w = k₁ * (2 * finrank ℚ E * log 2) + k₂ * Y.log_height_with_one z := by
      simp only [c]
      rw [finsum_sub_distrib ((support_finite_5.subset (Function.support_mul_subset_right _ _)).union
          (h_support_finite.subset (Function.support_mul_subset_right _ _)) |>.subset (Function.support_add _ _)) h_support_finite_4,
        finsum_add_distrib (support_finite_5.subset (Function.support_mul_subset_right _ _))
          (h_support_finite.subset (Function.support_mul_subset_right _ _)),
        ← mul_finsum, ← mul_finsum, h_sum_eq, ← h_log_height_sum, ((hP E).2.2.1 _ h_def_eq).2, sub_zero]
    have h_bound_116 : 2 * k₁ ≤ G' s := by
      have hA : s < 2 ^ s := Nat.lt_two_pow_self
      have hB : 2 ^ s ≤ 2 ^ g := Nat.pow_le_pow_right two_pos (by omega)
      have pow_k_eq_16 : 2 ^ (g + 4) = 16 * 2 ^ g := by ring
      have h1 : 2 * k₁ ≤ 2 ^ (g + 4) := by rw [hk₁, pow_k_eq_16]; omega
      have h3 : g + 4 ≤ G^[2] g := iterate_lower_bound_cone_fundamental_theory hG 2 g
      have h4 : 2 ^ (g + 4) ≤ G (g + 4) :=
        ((Nat.pow_le_pow_left (by omega) (g + 4)).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
      have h5 : G (g + 4) ≤ G^[4] s := by
        rw [Function.iterate_succ_apply']
        exact hG.1 h3
      exact h1.trans (h4.trans (h5.trans (hG' 4 (by norm_num))))
    have k2_le_gs : k₂ ≤ G' s := by
      have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : s + g ≤ (g + 2) ^ 2 := by nlinarith
      exact h2.trans (h1.trans ((hG.2 g).trans h_thousand_le))
    have h_log_two_nonneg : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hd : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have e1 : (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ G' s * finrank ℚ E := by
      calc (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ k₁ * (2 * finrank ℚ E * 1) := by gcongr
        _ = ((2 * k₁ : ℕ) : ℝ) * finrank ℚ E := by push_cast; ring
        _ ≤ G' s * finrank ℚ E := by gcongr
    have e2 : (k₂ : ℝ) * Y.log_height_with_one z ≤ G' s * Y.log_height_with_one z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k2_le_gs) height_bound_with_discriminant_height_and_lattice_definitions
    rw [hsum]
    linarith

end bounded_height_framework.height_bound_conjectures_2.Cone

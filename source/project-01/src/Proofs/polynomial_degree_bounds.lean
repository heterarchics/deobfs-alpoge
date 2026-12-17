import Proofs.schanuel_height_growth
import Proofs.mv_polynomial_l1_norm
import Proofs.bounded_coeff_finiteness

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.bounded_coefficient_finiteness (split split_preserves_bounded_coeff split_totalDegree_le map_total_degree_leq_original_frobenius_iterate_valuation)
open Fintype (card)

namespace irreducible_factor_evaluation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

private theorem one_has_property {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem degree_add_height_degree_bounds_2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) :
    bounded_height_number_field_conditions (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem coeff_bound_mul_coefficient_bound_shift {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (f : σ → τ) :
    bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem order_bound_sum {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (g + t.card) (∑ i ∈ t, f i) :=
  ((bounded_poly_closure_properties_holds σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem monomial_algebraic_independence_bounding_3 {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    bounded_height_number_field_conditions D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem finsupp_single_le_sum_gaussian_theta_transformations {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem option_elim_sum_eq {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem multivariate_polynomial_support_card_bound {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((finsupp_single_le_sum_gaussian_theta_transformations α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem spec_eq_map_split {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem spec_inl_X {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem spec_inr_X {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem eval_eqn_at_point {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    ring_hom_from_pq (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : ring_hom_from_pq (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [ring_hom_from_pq, spec_inl_X]
    | inr i => simp [ring_hom_from_pq, spec_inr_X]
  rw [h]
  rfl

theorem poly_eval_commutes_with_spec {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => eval_eqn_at_point e T q

theorem minimal_poly_linear_combination {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (h_eval_monic_zero : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, h_eval_monic_zero⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint h_eval_monic_zero, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem coeff_vanishes_if_poly_vanishes {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (exists_orthogonal_nilpotent_element : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (h_poly_eval_zero_5 : poly_eval_via_split_hom (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : ring_hom_from_pq (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := exists_orthogonal_nilpotent_element _ (by rwa [← poly_eval_commutes_with_spec]) (Polynomial.degree_map_le.trans_lt hw)
  rw [eval_eqn_at_point, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev witt_eval2_map_commute (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def eval_variable_type (W₀ : Polynomial (MvPolynomial (Fin s) F)) : witt_eval2_map_commute W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def auxiliary_mvpoly_construction {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ witt_eval2_map_commute W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ witt_eval2_map_commute W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (auxiliary_mvpoly_construction W₀ k) * Polynomial.X ^ (k : ℕ)

theorem spec_eval_coeff {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (eval_variable_type W₀)) (auxiliary_mvpoly_construction (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (eval_variable_type W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ witt_eval2_map_commute W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [spec_inr_X]
  have hr' : ∀ p, spec (Sum.elim c (eval_variable_type W₀)) (rename (Sum.inr : Fin s → (γ ⊕ witt_eval2_map_commute W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [auxiliary_mvpoly_construction, map_sum, map_mul, spec_inl_X, hr', map_monomial, Sum.elim_inr, eval_variable_type, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem lift_is_monic {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem lift_map_recovers_original {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_min_model : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (eval_variable_type W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, spec_eval_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact h_min_model.as_sum.symm

theorem lift_preserves_degree {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_min_model : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← lift_map_recovers_original c h_min_model]
  exact ((lift_is_monic W₀).degree_map _).symm

theorem lift_coeff_bounded {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : bounded_height_number_field_conditions (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have ideal_restriction_norm_bound : ∀ k, bounded_height_number_field_conditions (1 + D + N) (auxiliary_mvpoly_construction (γ := γ) W₀ k) := by
    intro k
    refine poly_degree_monotone_algebraic_independence_bounding (by have := hN k; simp only [Finset.card_attach]; omega)
      (order_bound_sum _ _ fun α _ => coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (height_rename_height_degree_bounds_2 (monomial_algebraic_independence_bounding_3 α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding le_rfl ?_) ?_
  · split_ifs
    · exact one_has_property _
    · exact coeff_bound_zero_coefficient_bound_shift _
  · simpa using order_bound_sum (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then auxiliary_mvpoly_construction (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact ideal_restriction_norm_bound k
        · exact coeff_bound_zero_coefficient_bound_shift _

theorem option_equiv_total_degree_bound_degree_bounds_and_spec_evaluation {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [option_elim_sum_eq]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem divisor_totalDegree_le_dividend {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem g_lower_bound_cubic {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem count_scaled {a g s m : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have h_g_le_x : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul h_g_le_x h_g_le_x
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_r_bound_le_qy : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have h_growth_axioms : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [h_ratio_quantity_eq]; exact hG.2 g
  have house_pow_le_pow_house : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := house_pow_le_pow_house.symm
      _ ≤ G g := h_growth_axioms
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ h_r_bound_le_qy
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have phi_preserves_sum_condition : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := phi_preserves_sum_condition
      _ = X ^ (2 * a + 3) := house_pow_le_pow_house.symm
      _ ≤ G g := h_growth_axioms

private theorem admissible_D_bound {a g : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have h_linear_map : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (g_lower_bound_cubic hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (h_linear_map g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (h_linear_map g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (h_linear_map (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (g_lower_bound_cubic hG (G (G g)))
  have logHeight_nat_bound : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have g_cubed_bound : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast logHeight_nat_bound
  have h_g_lower : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left h_g_lower h_poly_coeff_nonneg
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have phi_preserves_sum_condition : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH h_poly_coeff_nonneg
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right g_cubed_bound (by linarith)

end irreducible_factor_evaluation

open irreducible_factor_evaluation in
theorem growth_implies_field_extension_schanuel_height_main_2 : growth_implies_field_extension_schanuel_height_main_3 := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ h_int_structure hB hH hc hT bounded_integral_power_and_root _
  classical
  set P₀ := W.map (spec c) with hP₀
  have p_monic : P₀.Monic := h_int_structure.map _
  have h_poly_eval_zero_6 : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← poly_eval_commutes_with_spec]; exact bounded_integral_power_and_root
  obtain ⟨W₀, maximal_chain, hdvd, h_maximal_chain, exists_orthogonal_nilpotent_element⟩ := minimal_poly_linear_combination hT p_monic h_poly_eval_zero_6
  have p0_degree_le_g : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd p_monic.ne_zero).trans p0_degree_le_g
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact p_monic.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have v_dvd_p : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (option_equiv_total_degree_bound_degree_bounds_and_spec_evaluation P₀ p0_degree_le_g (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, spec_eq_map_split]
    exact (map_total_degree_leq_original_frobenius_iterate_valuation _ _).trans ((split_totalDegree_le _).trans (hB.2 j).1)
  have h_coeff_option_elim : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, h_coeff_option_elim]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((divisor_totalDegree_le_dividend v_dvd_p hP0).trans hPdeg)
    rw [option_elim_sum_eq] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => multivariate_polynomial_support_card_bound _ (hD k)
  obtain ⟨h_factorization_13, hsize⟩ := count_scaled hG hs hm
  have height_sum_bound_5 : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_coeff_bound_21 : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, spec_eq_map_split, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, split_preserves_bounded_coeff (hB.2 _) _,
      one_has_property g, by simp, by simp⟩).trans ?_
    have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have h_result_6 := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg h_coeff_bound_21 v_dvd_p
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [h_coeff_option_elim, maximal_chain.coeff_natDegree]; simp⟩
  refine ⟨witt_eval2_map_commute W₀, inferInstance, eval_variable_type W₀, lift W₀, lift_is_monic W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw h_poly_eval_zero_5 k => ?_, fun δ' d' w hw h_poly_eval_zero_5 k => ?_⟩
  · calc card (witt_eval2_map_commute W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := h_factorization_13
  · rw [Polynomial.natDegree_eq_of_degree_eq (lift_preserves_degree c maximal_chain)]
    omega
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (lift_coeff_bounded W₀ hD hN j)
  · rw [eval_variable_type, ← h_coeff_option_elim]
    exact (h_result_6 _).trans (admissible_D_bound hG hH)
  · rw [poly_eval_commutes_with_spec, lift_map_recovers_original c maximal_chain]; exact h_maximal_chain
  · exact coeff_vanishes_if_poly_vanishes exists_orthogonal_nilpotent_element _ w (hw.trans_eq (lift_preserves_degree c maximal_chain)) h_poly_eval_zero_5 k
  · refine coeff_vanishes_if_poly_vanishes exists_orthogonal_nilpotent_element _ w (hw.trans_eq ?_) h_poly_eval_zero_5 k
    rw [(lift_is_monic W₀).degree_map, lift_preserves_degree c maximal_chain]

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main

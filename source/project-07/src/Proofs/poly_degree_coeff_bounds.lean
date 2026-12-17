module
public import Proofs.diophantine_height_bounds
public import Proofs.mv_poly_eval_succ

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.dual_extension_main_theorem

namespace coefficient_degree_bounds

theorem eval2_shift_substitution {Ω : Type} [CommRing Ω] {m : ℕ} (c : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (u : Fin m → Ω) (t : Ω) :
    (eval_succ_poly c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) P := by
  have h : (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (eval_succ_ring_hom c) =
      (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [ring_hom_eq_eval, eval_maps_X_zero]
      · simp [ring_hom_eq_eval, eval_maps_X_succ, mul_comm]
  exact RingHom.congr_fun h P

theorem bounded_degree_coeff_iff {σ : Type} (g : ℕ) (h : ℝ) (P : MvPolynomial σ ℤ) :
    basis_structure g h P ↔ P.totalDegree ≤ g ∧ (mv_polynomial_coefficient_sum_abs P : ℝ) ≤ Real.exp h := by
  unfold basis_structure mv_polynomial_coefficient_sum_abs
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem aeval_coefficient_bound_coefficient_degree_bounds {σ τ : Type} (w : σ → MvPolynomial τ ℤ) {B d : ℕ} (hB : 1 ≤ B)
    (hw : ∀ k, mv_polynomial_coefficient_sum_abs (w k) ≤ B) (P : MvPolynomial σ ℤ) (hP : P.totalDegree ≤ d) :
    mv_polynomial_coefficient_sum_abs (aeval w P) ≤ mv_polynomial_coefficient_sum_abs P * B ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  rw [mv_polynomial_coefficient_sum_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (by rw [C_apply, mv_polynomial_l1_norm_monomial]) ?_)
  refine (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_
  calc ∏ k ∈ a.support, mv_polynomial_coefficient_sum_abs (w k ^ a k) ≤ ∏ k ∈ a.support, B ^ a k :=
        Finset.prod_le_prod fun k _ => (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B ^ (a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)

theorem fin_succ_coeff_degree_bound {s : ℕ} (f : MvPolynomial (Fin (s + 1)) ℤ) (k : ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      mv_polynomial_coefficient_sum_abs ((finSuccEquiv ℤ s f).coeff k) ≤ mv_polynomial_coefficient_sum_abs f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold mv_polynomial_coefficient_sum_abs
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem shifted_poly_degree_coeff_bound {m g : ℕ} (c : Fin m → ℕ) (hc : ∀ i, c i ≤ g) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.totalDegree ≤ g) : (eval_succ_poly c P).natDegree ≤ g ∧ ∀ j, ((eval_succ_poly c P).coeff j).totalDegree ≤ g ∧
      mv_polynomial_coefficient_sum_abs ((eval_succ_poly c P).coeff j) ≤ mv_polynomial_coefficient_sum_abs P * (g + 1) ^ g := by
  have total_coeff_degree := (aeval_total_degree_bound_polynomial_evaluation_and_degree_bounds _ (linear_form_total_degree_bound c) P).trans hP
  have hw : ∀ j, mv_polynomial_coefficient_sum_abs (Fin.cases (X 0) (fun i => X i.succ + C (c i : ℤ) * X 0) j :
      MvPolynomial (Fin (m + 1)) ℤ) ≤ g + 1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [variable_is_weight_one]
      omega
    · simp only [Fin.cases_succ]
      refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
      rw [variable_is_weight_one, C_mul_X_eq_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(fin_succ_coeff_degree_bound _ j).1.trans total_coeff_degree, (fin_succ_coeff_degree_bound _ j).2.trans
    (aeval_coefficient_bound_coefficient_degree_bounds _ (by omega) hw P hP)⟩⟩
  rw [eval_succ_poly, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans total_coeff_degree

theorem matrix_det_degree_coeff_bound {σ : Type} {n D : ℕ} {A : ℝ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ (mv_polynomial_coefficient_sum_abs (M i j) : ℝ) ≤ A) :
    M.det.totalDegree ≤ n * D ∧ (mv_polynomial_coefficient_sum_abs M.det : ℝ) ≤ n.factorial * A ^ n := by
  have hs : ∀ (v : ℤˣ) (x : MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ mv_polynomial_coefficient_sum_abs (v • x) = mv_polynomial_coefficient_sum_abs x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [mv_polynomial_l1_norm_neg, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n * D := by simp
  · have h1 : (mv_polynomial_coefficient_sum_abs (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i) : ℝ) ≤
        ∑ p : Equiv.Perm (Fin n), ((∏ i, mv_polynomial_coefficient_sum_abs (M (p i) i) : ℕ) : ℝ) := by
      exact_mod_cast (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact max_coeff_prod_le_prod_polynomial_l1_norm_height _ _)
    refine h1.trans ?_
    calc ∑ p : Equiv.Perm (Fin n), ((∏ i, mv_polynomial_coefficient_sum_abs (M (p i) i) : ℕ) : ℝ) ≤ ∑ _p : Equiv.Perm (Fin n), A ^ n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (mv_polynomial_coefficient_sum_abs (M (p i) i) : ℝ) ≤ ∏ _i : Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A ^ n := by simp
      _ = n.factorial * A ^ n := by simp [Fintype.card_perm]

theorem sylvester_entry_decomposition {R : Type} [CommRing R] (f q : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    ∃ k, Polynomial.sylvester f q m n i j = f.coeff k ∨ Polynomial.sylvester f q m n i j = q.coeff k ∨
      Polynomial.sylvester f q m n i j = 0 := by
  unfold Polynomial.sylvester
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact ⟨_, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · simp only [Fin.addCases_right]
    split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩

theorem inf_step_bound {G G' : ℕ → ℕ} (hL : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (g : ℕ) : (g + 1) ^ g ≤ G' g ∧ 2 * g * g ≤ G' g ∧
    2 * g ≤ G' g ∧ (2 * g).factorial * ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[2] g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have a1 : g + 1 ≤ G^[3] g := hG.c_plus_8_le_C h0 h1
  have a2 : 2 * g ≤ G^[3] g := hG.entropy_subadditive h2 h0
  have a3 : g * g ≤ G^[3] g := hG.entropy_subadditive h0 h0
  have exponential_size_bound : (g + 1) ^ g ≤ G^[4] g := hG.two_pow_q_le_C a1 (hG.up h0 (by norm_num))
  have product_le_exponential : g * g + 1 ≤ G^[4] g := hG.c_plus_8_le_C a3 (hG.up h1 (by norm_num))
  have card_le_two_pow_threshold : 2 * g * g ≤ G^[4] g := hG.entropy_subadditive a2 (hG.up h0 (by norm_num))
  have complex_expression_le_bound : (2 * g).factorial ≤ G^[4] g := hG.factorial_le_iterate_succ_iterate_growth_coefficient a2
  have c1 : (g * g + 1) ^ g ≤ G^[5] g := hG.two_pow_q_le_C product_le_exponential (hG.up h0 (by norm_num))
  have d1 : (g + 1) * (g * g + 1) ^ g ≤ G^[6] g := hG.entropy_subadditive (hG.up a1 (by norm_num)) c1
  have e1 : (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g ≤ G^[7] g := hG.entropy_subadditive d1 (hG.up exponential_size_bound (by norm_num))
  have f1 : ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G^[8] g := hG.two_pow_q_le_C e1 (hG.up a2 (by norm_num))
  have g1 := hG.entropy_subadditive (hG.up complex_expression_le_bound (by norm_num)) f1
  exact ⟨hL.le exponential_size_bound (by norm_num), hL.le card_le_two_pow_threshold (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩

theorem weighted_sum_degree_coeff_bound {m g : ℕ} {h : ℝ} (φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ) (hφ : ∀ k, basis_structure g h (φ k))
    {l : ℕ} (hl : l ≤ g * g) : (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k).totalDegree ≤ g ∧
      (mv_polynomial_coefficient_sum_abs (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤ g * (g * g + 1) ^ g * Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((bounded_degree_coeff_iff _ _ _).1 (hφ k)).1
  · have hk : ∀ k : Fin g, mv_polynomial_coefficient_sum_abs (C ((l : ℤ) ^ (k : ℕ)) * φ k) ≤ (g * g + 1) ^ g * mv_polynomial_coefficient_sum_abs (φ k) := fun k => by
      refine (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, mv_polynomial_l1_norm_monomial, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum : (mv_polynomial_coefficient_sum_abs (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤
        ∑ k : Fin g, (((g * g + 1) ^ g * mv_polynomial_coefficient_sum_abs (φ k) : ℕ) : ℝ) := by
      exact_mod_cast (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k : Fin g, (((g * g + 1) ^ g * mv_polynomial_coefficient_sum_abs (φ k) : ℕ) : ℝ) ≤ ∑ _k : Fin g, ((g * g + 1) ^ g * Real.exp h : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((bounded_degree_coeff_iff _ _ _).1 (hφ k)).2 (by positivity)
      _ = g * (g * g + 1) ^ g * Real.exp h := by simp [mul_assoc]

end coefficient_degree_bounds

open coefficient_degree_bounds in
theorem lift_implies_growth_bound : ∀ (G G' : ℕ → ℕ), bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → coefficient_degree_bounds G' := by
  intro G G' hG g m h I hm hh hI kernel_nonzero
  classical
  obtain ⟨f₀, h_f0_nonzero, hf₀⟩ := kernel_nonzero
  have total_coeff_degree : ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((bounded_degree_coeff_iff _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := exists_nonzero_leading_coeff_polynomial_evaluation_and_degree_bounds f₀ hf₀
  have hcg : ∀ i, c i ≤ g := fun i => (hc i).trans (total_coeff_degree f₀ h_f0_nonzero)
  obtain ⟨L1, L2, pade_approximation_main, analytic_coordinate_subalgebra⟩ := inf_step_bound hG g
  set K : ℕ := (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have exp_nilpotent_intertiner : 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := eval_succ_poly c f₀ with hF
  have hFs := shifted_poly_degree_coeff_bound c hcg f₀ (total_coeff_degree f₀ h_f0_nonzero)
  have hFc : ∀ j, (F.coeff j).totalDegree ≤ g ∧ (mv_polynomial_coefficient_sum_abs (F.coeff j) : ℝ) ≤ (g + 1) ^ g * Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1 : (mv_polynomial_coefficient_sum_abs (F.coeff j) : ℝ) ≤ (mv_polynomial_coefficient_sum_abs f₀ : ℝ) * (g + 1) ^ g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((bounded_degree_coeff_iff _ _ _).1 (hI f₀ h_f0_nonzero)).2
    nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
  let H : (Fin g → MvPolynomial (Fin (m + 1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => eval_succ_poly c (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k)
  have hHs : ∀ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g * g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (mv_polynomial_coefficient_sum_abs ((H φ l).coeff j) : ℝ) ≤ K * Real.exp h := by
    intro φ hφ l hl
    obtain ⟨h_q_plus_one_bound, card_lower_bound_2⟩ := weighted_sum_degree_coeff_bound φ (fun k => hI _ (hφ k)) hl
    have hs := shifted_poly_degree_coeff_bound c hcg _ h_q_plus_one_bound
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1 : (mv_polynomial_coefficient_sum_abs ((H φ l).coeff j) : ℝ) ≤ (mv_polynomial_coefficient_sum_abs (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) * (g + 1) ^ g := by
      exact_mod_cast (hs.2 j).2
    have h2 : (g : ℝ) * (g * g + 1) ^ g * Real.exp h * (g + 1) ^ g ≤ K * Real.exp h := by
      rw [hK]
      push_cast
      have : (g : ℝ) ≤ g + 1 := by linarith
      have hp : (0 : ℝ) ≤ (g * g + 1) ^ g * (g + 1) ^ g * Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right card_lower_bound_2 (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g * g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun sym_implies hu => ?_⟩⟩
  ·
    rw [bounded_degree_coeff_iff]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((g + 1) ^ g : ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [bounded_degree_coeff_iff]
    have hA : (0 : ℝ) ≤ K * Real.exp h := by positivity
    have forall_ij := matrix_det_degree_coeff_bound (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K * Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := sylvester_entry_decomposition F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1 : (1 : ℝ) ≤ (g + 1) * (g * g + 1) ^ g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [mv_polynomial_l1_norm_zero] using hA⟩
    have hn : F.natDegree ≤ g := hFs.1
    refine ⟨forall_ij.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have contrapositive_vanishing_witt_vector : (1 : ℝ) ≤ K * Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) exp_nilpotent_intertiner
    calc (mv_polynomial_coefficient_sum_abs (Polynomial.resultant F (H φ l) F.natDegree g) : ℝ)
        ≤ (F.natDegree + g).factorial * (K * Real.exp h) ^ (F.natDegree + g) := forall_ij.2
      _ ≤ (2 * g).factorial * (K * Real.exp h) ^ (2 * g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ contrapositive_vanishing_witt_vector (by omega))
            (by positivity) (by positivity)
      _ = ((2 * g).factorial * K ^ (2 * g) : ℕ) * Real.exp (2 * g * h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g) * Real.exp (G' g * h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have : (((2 * g).factorial * K ^ (2 * g) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast analytic_coordinate_subalgebra
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have : ((2 * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast pade_approximation_main
            push_cast at this
            nlinarith
      _ = Real.exp (G' g * (1 + h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0 : F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, eval2_shift_substitution]
      exact ht f₀ h_f0_nonzero
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd : F.natDegree ≠ 0 := by
      intro h0
      have hc0 : F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have : F.eval₂ (aeval u).toRingHom t = (a : Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have h_def_eq : (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [eval2_shift_substitution, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      h_def_eq, Polynomial.eval_C, Polynomial.resultant_map_map] at homogeneous_form_eval_diophantine_approximation_main_2
    simpa using homogeneous_form_eval_diophantine_approximation_main_2.symm
  ·
    by_contra hno
    have hψ : ∀ t : Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun kernel_nonzero => h' ⟨f, hf, kernel_nonzero⟩⟩
    choose ψ h_sum_eq_13 psi_zero_eq using hψ
    set module_ext_result := (aeval u : MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with h_lift_vanishing
    have hlc : module_ext_result F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [module_ext_result] using ha
    have map_nat_degree_eq : (F.map module_ext_result).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have h_map_ne_zero_3 : F.map module_ext_result ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) module_ext_result F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map module_ext_result).roots.toFinset with hS
    have pure_shimura_hypothesis : S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (map_nat_degree_eq ▸ hFs.1))
    let φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ := fun k =>
      if hk : (k : ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have h_phi_prop : ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [h_sum_eq_13 _, h_f0_nonzero]
    have v_le_bound_expr : ∀ t ∈ S, ∃ k : Fin g, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le pure_shimura_hypothesis⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact psi_zero_eq t
    let V : Ω → Polynomial Ω := fun t => ∑ k : Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k)) * Polynomial.X ^ (k : ℕ)
    have hV : ∀ (t : Ω) (l : ℕ), (H φ l).eval₂ module_ext_result t = (V t).eval (l : Ω) := by
      intro t l
      simp only [H, V, module_ext_result]
      rw [eval2_shift_substitution, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have h_cover_3 : ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := v_le_bound_expr t ht
      apply hk
      have := congrArg (fun p => Polynomial.coeff p (k : ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have h_total_degree_le : ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (h_cover_3 t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B : Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB : B.card ≤ g * g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_total_degree_le t ht))
        _ = S.card * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ pure_shimura_hypothesis
    let Λ : Finset Ω := (Finset.range (g * g + 1)).image fun l : ℕ => (l : Ω)
    have hΛ : Λ.card = g * g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, h_nonzero_4, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_nonzero_4
    have hl' : l ≤ g * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, h_phi_prop, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map module_ext_result) ((H φ l).map module_ext_result) (F.map module_ext_result).natDegree g = 0 := by
      rw [map_nat_degree_eq, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ h_phi_prop l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 h_map_ne_zero_3) h1
    · obtain ⟨t, ht, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at house_zero_eq_zero_house_function_and_theta_polynomials
      have htS : t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h_cover_3 t htS)).2 house_zero_eq_zero_house_function_and_theta_polynomials)⟩)

end valuation_height_bounds_4.diophantine_counting_height_bounds

import Proofs.transcendence_degree_bounds_2
import Proofs.size_tower_growth_bounds
import Proofs.fermat_size_monotone
import Proofs.transcendence_basis_derivations_5
import Proofs.poly_coefficient_norm_2
import Proofs.degree_bound_growth_iterate
import Proofs.mv_poly_l1_norm

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds (mv_polynomial_l1_norm_neg mv_polynomial_l1_norm_add_le mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_mul_le max_coeff_prod_le_prod_polynomial_l1_norm_height
  mv_polynomial_l1_norm_monomial)
open Fintype (card)

namespace size_growth_decomposition_conditions

theorem size_eq_at_two {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    bounded_dependence_with_constant (size L) y x ↔ field_extension_data 2 L y x := Iff.rfl

theorem multivariate_poly_bound_transfer {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : bounded_height_number_field_structure g P) :
    MainHypothesis 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem size_bound_implies {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : bounded_dependence_with_constant g y x) : field_extension_data 2 L y x :=
  size_eq_at_two.1 (evaluation_divisibility_monotone hg h)

theorem size_add_le_max (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem size_upper_bound_from_gap {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [height_transfer_and_size_bounds.size_succ_eq_sq]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem bracketing_existence_bound (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, L_le_size_L g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, size_upper_bound_from_gap fun k hk => Nat.find_min ex hk⟩

theorem size_add_upper_bound {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ function_growth_bounds a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [size_add_le_max, function_growth_bounds]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem implies_with_bound {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : field_extension_data 2 (L + c) y x) :
    bounded_dependence_with_constant (function_growth_bounds a g) y x :=
  evaluation_divisibility_monotone (size_add_upper_bound hL hc) (size_eq_at_two.2 h)

theorem total_cost_closed_form_a_plus_3 (a : ℕ) : threshold_power (a + 3) 1 = 1000 * (a + 4) := by
  unfold threshold_power
  ring

theorem poly_plus_four_le_pow (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem nat_le_two_pow_algebraic_independence_bounding {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (poly_plus_four_le_pow a))

theorem of_X_is_one {ι : Type} (i : ι) : mv_polynomial_l1_norm_polynomial_l1_norm_height (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, mv_polynomial_l1_norm_monomial]
  rfl

theorem rename_preserves_total_degree_degree_and_derivative_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem bounded_weight_smul {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (u • P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, mv_polynomial_l1_norm_neg, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem det_content_degree_bound_height_bound_roth_theorem {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mv_polynomial_l1_norm_polynomial_l1_norm_height (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mv_polynomial_l1_norm_polynomial_l1_norm_height (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(bounded_weight_smul _ _).1]
          exact (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(bounded_weight_smul _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem field_element_tuple_entry_property_size_growth_decomposition_conditions {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : field_extension_data 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (floor_exp_lower_bound L))
  · rw [sub_eq_add_neg]
    refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
    rw [mv_polynomial_l1_norm_neg, of_X_is_one, of_X_is_one]
    exact (Nat.pow_le_pow_right (by norm_num) (floor_exp_lower_bound L)).trans' (by norm_num)

theorem approximation_inverse_step {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : field_extension_data 2 L y v) :
    field_extension_data 2 (L + 1) y v⁻¹ := by
  refine size_eq_at_two.1 (evaluation_divisibility_monotone ?_ (has_nat_size.coefficient_norm_option_reindexing.cone_inv_membership y (size L) v (size_eq_at_two.2 h)))
  rw [height_transfer_and_size_bounds.size_succ_eq_sq]
  exact Nat.mul_le_mul_right _ (floor_exp_lower_bound L)

theorem algebraic_element_approximation (hS : germ_transcendence_height) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (h_a_le_l : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, field_extension_data 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : MainHypothesis 2 (size L) A) (hB : MainHypothesis 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    field_extension_data 2 (L + 2 * threshold_power a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs h_a_le_l le_rfl hι hw
  have hu := law.1 A hA
  have frame_derivative_formula := approximation_inverse_step (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, field_extension_data 2 (L + threshold_power a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact height_transfer_and_size_bounds.monotone_in_L (by norm_num) (by omega) hu
    · exact frame_derivative_formula
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have existence_of_lattice_with_height_bound := hS a 2 (L + threshold_power a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have aeval_homogeneous_scaling_span_integrality_transcendence : MainHypothesis 2 (size (L + threshold_power a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact floor_exp_lower_bound _
    · refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
      rw [of_X_is_one, of_X_is_one]
      exact Nat.one_le_two_pow
  have h := existence_of_lattice_with_height_bound.1 _ aeval_homogeneous_scaling_span_integrality_transcendence
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact height_transfer_and_size_bounds.monotone_in_L (by norm_num) (by omega) h

end size_growth_decomposition_conditions

open size_growth_decomposition_conditions in
theorem main_module_assembly_transcendence_degree_height_bounds : transcendence_degree_height_bounds.size_growth_decomposition_conditions := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨h_zero_smul, hg, l_pos⟩ := bracketing_existence_bound g
    have g_in_closure : g ≤ size (h_zero_smul + (a + 3)) := hg.trans (size_monotone_inductive_step_arithmetic (by omega))
    have h := algebraic_element_approximation hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_zero_smul + (a + 3))
      (nat_le_two_pow_algebraic_independence_bounding hι) (fun l => size_bound_implies g_in_closure (hw l)) (multivariate_poly_bound_transfer g_in_closure hA)
      (multivariate_poly_bound_transfer g_in_closure hB) hB0 hx
    rw [total_cost_closed_form_a_plus_3, show h_zero_smul + (a + 3) + 2 * (1000 * (a + 4)) + 1 = h_zero_smul + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact implies_with_bound l_pos (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨h_zero_smul, hg, l_pos⟩ := bracketing_existence_bound g
    have g_in_closure : g ≤ size (h_zero_smul + (a + 3)) := hg.trans (size_monotone_inductive_step_arithmetic (by omega))
    have hc := transcendence_basis_derivations.char_poly_eval_bound hz hy
    have law := hS (a + 3) 2 (h_zero_smul + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (nat_le_two_pow_algebraic_independence_bounding (by nlinarith)) (fun l => size_bound_implies g_in_closure (hyg l))
    have h := law.2 x (size_bound_implies g_in_closure hx) hy halg
    rw [total_cost_closed_form_a_plus_3, show h_zero_smul + (a + 3) + 1000 * (a + 4) = h_zero_smul + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact implies_with_bound l_pos (by omega) h
  ·
    intro g M hM
    obtain ⟨h_zero_smul, hg, l_pos⟩ := bracketing_existence_bound g
    have g_in_closure : g ≤ size (h_zero_smul + (a + 3)) := hg.trans (size_monotone_inductive_step_arithmetic (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := det_content_degree_bound_height_bound_roth_theorem P fun i j => by simp only [P, Matrix.of_apply, of_X_is_one, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (h_zero_smul + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (L_le_size_L n) (L_le_size_L n)
        _ = size (n + 1) := (height_transfer_and_size_bounds.size_succ_eq_sq n).symm
        _ ≤ size (h_zero_smul + (a + 3)) := size_monotone_inductive_step_arithmetic (by omega)
    have aeval_homogeneous_scaling_span_integrality_transcendence : MainHypothesis 2 (size (h_zero_smul + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((L_le_size_L n).trans (size_monotone_inductive_step_arithmetic (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (h_zero_smul + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact nat_le_two_pow_algebraic_independence_bounding ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (h_zero_smul + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => size_bound_implies g_in_closure (hM p.1 p.2))
    have h := law.1 _ aeval_homogeneous_scaling_span_integrality_transcendence
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, total_cost_closed_form_a_plus_3, show h_zero_smul + (a + 3) + 1000 * (a + 4) = h_zero_smul + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact implies_with_bound l_pos (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨h_zero_smul, hg, l_pos⟩ := bracketing_existence_bound g
    have g_in_closure : g ≤ size (h_zero_smul + (a + 3)) := hg.trans (size_monotone_inductive_step_arithmetic (by omega))
    obtain ⟨Q, hQ, h_log_height_nonneg_2, h_q_plus_one_bound⟩ := height_transfer_and_size_bounds.iterated_partial_deriv_nonvanishing hz.1 (le_refl 2) (size_bound_implies g_in_closure hx)
    set S := size (h_zero_smul + (a + 3) + 1) with h_s_def_3
    have hS2 : 2 ≤ S := floor_exp_lower_bound _
    have hnS : n ≤ S := (by omega : n ≤ h_zero_smul + (a + 3) + 1).trans (L_le_size_L _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using height_transfer_and_size_bounds.iterated_derivative o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have h_u_leq_abs_a : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := height_transfer_and_size_bounds.derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations D (fun o : Option (Fin n) => o.elim x z) Q
    rw [h_log_height_nonneg_2, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [h_u_leq_abs_a, huB]
      linear_combination -hchain
    have hw : ∀ j, field_extension_data 2 (h_zero_smul + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact size_bound_implies (g_in_closure.trans (size_monotone_inductive_step_arithmetic (by omega))) hx
      · exact field_element_tuple_entry_property_size_growth_decomposition_conditions z i
      · exact size_bound_implies (g_in_closure.trans (size_monotone_inductive_step_arithmetic (by omega))) (hDz i)
    have hBs : MainHypothesis 2 (size (h_zero_smul + (a + 3) + 1 + 1)) B := by
      refine height_transfer_and_size_bounds.rename_injective_height_transfer_and_size_bounds ⟨(hR none).1.trans (size_monotone_inductive_step_arithmetic (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using height_transfer_and_size_bounds.power_inequality (L := h_zero_smul + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : MainHypothesis 2 (size (h_zero_smul + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, height_transfer_and_size_bounds.size_succ_eq_sq (h_zero_smul + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [mv_polynomial_l1_norm_neg]
        refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
        calc ∑ i, mv_polynomial_l1_norm_polynomial_l1_norm_height (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (mv_polynomial_l1_norm_mul_le _ _).trans (by
                rw [of_X_is_one, mul_one, rename_preserves_total_degree_degree_and_derivative_bounds Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (h_zero_smul + (a + 3) + 1 + 1) := height_transfer_and_size_bounds.power_inequality (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact nat_le_two_pow_algebraic_independence_bounding (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact h_q_plus_one_bound
    have h := algebraic_element_approximation hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_zero_smul + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [total_cost_closed_form_a_plus_3, show h_zero_smul + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = h_zero_smul + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact implies_with_bound l_pos (by omega) h

end bounded_height_framework.transcendence_degree_height_bounds

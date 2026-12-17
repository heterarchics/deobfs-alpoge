import Proofs.analytic_diophantine_approx
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds
import Proofs.poly_coeff_sum_bounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem good_growth_bound.infl_le_one_step (h : good_growth_bound ζ F) (R : ℕ) : R ≤ F R := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (h.to_onnf_abbrev.le R)
theorem good_growth_bound.le (h : good_growth_bound ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.infl_le_one_step k R
theorem good_growth_bound.mono (h : good_growth_bound ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.infl_le_one_step l R
theorem good_growth_bound.tower_one_lower_bound (h : good_growth_bound ζ F) (b : growth_param_conditions R) (k : ℕ) : growth_param_conditions (F^[k] R) := le_trans b (h.le k R)
theorem good_growth_bound.iterate_le_g_r (h : good_growth_bound ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.to_onnf_abbrev.mono.iterate k l
theorem iterate_compose (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem good_growth_bound.infl_bound_via_A (h : good_growth_bound ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (gl_scaling_invariance.up p l).trans ((h.to_onnf_abbrev.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem good_growth_bound.infl_bound_via (h : good_growth_bound ζ F) (b : growth_param_conditions R) {x : ℕ} (p : x ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.infl_bound_via_A (j := 1) (p.trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (h.tower_one_lower_bound b k) l))
theorem good_growth_bound.f_i_nonzero (h : good_growth_bound ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.to_onnf_abbrev.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem good_growth_bound.infl_s_le_iterate (h : good_growth_bound ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.f_i_nonzero k R)

abbrev digit_weighted_with_piecewise_gamma (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev int_weight_to_lie : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def representable_by_polynomial : Prop := ∃ P, approximation_growth_bounds.efficient_domain_existence.spectral_gap_data d L P ∧ Q = int_weight_to_lie ζ P
theorem eval_monomial_sum_elim (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : int_weight_to_lie ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem degree_add_sum_elim (u : τ →₀ ℕ) (w : κ →₀ ℕ) : digit_weighted_with_piecewise_gamma (u.sumElim w) = digit_weighted_with_piecewise_gamma u + digit_weighted_with_piecewise_gamma w := Finsupp.sum_sumElim _ _ _
theorem exists_sum_elim_decomposition (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem sum_elim_injective_analytic_diophantine_approximation {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem bounded_degree_leq {P : MvPolynomial κ ℤ} (h : approximation_growth_bounds.efficient_domain_existence.spectral_gap_data d L P) (a : d ≤ R) (b : L ≤ R) : spectral_gap_data R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem representable_by_polynomial.over_implies (h : representable_by_polynomial ζ d L Q) (a : d ≤ R) (b : L ≤ R) : is_algebraic_relation ζ R Q := h.imp fun _ h => ⟨bounded_degree_leq h.1 a b, h.2⟩
theorem is_algebraic_relation.mono (h : is_algebraic_relation ζ R Q) (l : R ≤ R') : is_algebraic_relation ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem is_algebraic_relation.zeta_eval_triple [Fintype κ] (h : is_algebraic_relation ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : representable_by_polynomial ζ R (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (tower_exp_and_integral_bounds.matrix_mul_span_mem (tower_exp_and_integral_bounds.support_card_le_bound (by simpa using n) (h.1.1.trans l)) (l.trans (tower_exp_and_integral_bounds.power_ge_self _)))⟩, h.2⟩
theorem is_algebraic_relation.implies_iterate3 [Fintype κ] (h : is_algebraic_relation ζ R Q) (o : good_growth_bound ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    representable_by_polynomial ζ R (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] (F^[k + 1] R')) Q :=
  h.zeta_eval_triple (R' := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates (F^[k + 1] R')) (l.trans (tower_exp_and_integral_bounds.power_ge_self _)) (by nlinarith [tower_exp_and_integral_bounds.sq_le_pow_three (F^[k + 1] R'), o.infl_s_le_iterate k R'])
namespace representable_by_polynomial
theorem mono (h : representable_by_polynomial ζ d L Q) (a : d ≤ d') (b : L ≤ L') : representable_by_polynomial ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem integrable_zero_2 : representable_by_polynomial ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .integrable_zero_2 _ _, (map_zero _).symm⟩
theorem one_2 : representable_by_polynomial ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .one_2, (map_one _).symm⟩
theorem X (i : κ) : representable_by_polynomial ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : representable_by_polynomial ζ d L Q) (h' : representable_by_polynomial ζ d L' Q') : representable_by_polynomial ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem sub_2 (h : representable_by_polynomial ζ d L Q) (h' : representable_by_polynomial ζ d L' Q') : representable_by_polynomial ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.sub_2 h', (map_sub _ _ _).symm⟩
theorem mul (h : representable_by_polynomial ζ d L Q) (h' : representable_by_polynomial ζ d' L' Q') : representable_by_polynomial ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem neg_2 (h : representable_by_polynomial ζ d L Q) : representable_by_polynomial ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.neg_2, (map_neg _ _).symm⟩
theorem pow (h : representable_by_polynomial ζ d L Q) (n : ℕ) : representable_by_polynomial ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : representable_by_polynomial ζ d L Q) (c : ℤ) : representable_by_polynomial ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : representable_by_polynomial ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (one_2 (ζ := ζ) (κ := κ)).smul c
theorem lift_compat_map_eq (c : ℕ) : representable_by_polynomial ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem height_sum_le_bounded_arithmetic_instances_3 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, representable_by_polynomial ζ d (L i) (p i)) : representable_by_polynomial ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .height_sum_le_bounded_arithmetic_instances_3 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem height_prod_le {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, representable_by_polynomial ζ (d i) (L i) (p i)) :
    representable_by_polynomial ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .height_prod_le S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, representable_by_polynomial ζ d L (M i j)) :
    representable_by_polynomial ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem monomial_two_var (w : κ →₀ ℕ) : representable_by_polynomial ζ (digit_weighted_with_piecewise_gamma w) 1 (monomial w 1) :=
  ⟨_, (approximation_growth_bounds.efficient_domain_existence.spectral_gap_data.monomial_2 (Finsupp.sumElim 0 w)).mono (by rw [← digit_weighted_with_piecewise_gamma, degree_add_sum_elim]; simp) le_rfl, by rw [eval_monomial_sum_elim]; simp⟩
theorem linear_combination_of_evaluations (h : representable_by_polynomial ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + digit_weighted_with_piecewise_gamma w ≤ d → ∃ e, k + e ≤ d' ∧ representable_by_polynomial ζ e L' (ψ (monomial w 1))) : representable_by_polynomial ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (height_sum_le_bounded_arithmetic_instances_3 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := exists_sum_elim_decomposition m
  obtain ⟨e, l, z⟩ := g w (digit_weighted_with_piecewise_gamma u) ((degree_add_sum_elim u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : representable_by_polynomial ζ (digit_weighted_with_piecewise_gamma u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (approximation_growth_bounds.efficient_domain_existence.spectral_gap_data.monomial_2 (u.sumElim 0)).mono (by rw [← digit_weighted_with_piecewise_gamma, degree_add_sum_elim]; simp) le_rfl, by rw [eval_monomial_sum_elim]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [eval_monomial_sum_elim, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : representable_by_polynomial ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, representable_by_polynomial ζ d' L' (g i)) :
    representable_by_polynomial ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.linear_combination_of_evaluations (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨digit_weighted_with_piecewise_gamma w * d', by nlinarith, by
  have := height_prod_le w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show representable_by_polynomial ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : representable_by_polynomial ζ d L Q) (e : κ → τ) : representable_by_polynomial ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem over_partial_derivative (h : representable_by_polynomial ζ d L Q) (i : κ) : representable_by_polynomial ζ d (L * d) (pderiv i Q) := h.linear_combination_of_evaluations (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨digit_weighted_with_piecewise_gamma w, l, by
  have := ((lift_compat_map_eq (w i)).mul (monomial_two_var (ζ := ζ) (w - .single i 1))).mono (d' := digit_weighted_with_piecewise_gamma w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show representable_by_polynomial ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem compose_single {Q : MvPolynomial (Option κ) ℂ} (h : representable_by_polynomial ζ d L Q) (i : ℕ) : representable_by_polynomial ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.linear_combination_of_evaluations (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨digit_weighted_with_piecewise_gamma w, l, by
    show representable_by_polynomial ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(monomial_two_var _).mono (by rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, integrable_zero_2]⟩
  rwa [mul_one] at this
theorem eval_norm_bound_p_adic_polynomial_bound_closure (h : representable_by_polynomial ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end representable_by_polynomial

theorem is_algebraic_relation.coeff_existence_over_K (h : is_algebraic_relation ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → digit_weighted_with_piecewise_gamma w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, spectral_gap_data R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @exists_sum_elim_decomposition κ (Fin s)
  have q : (int_weight_to_lie ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), eval_monomial_sum_elim, coeff_monomial]
  have l : ∀ m ∈ P.support, digit_weighted_with_piecewise_gamma (u m) + digit_weighted_with_piecewise_gamma (v m) ≤ R := fun m q => by rw [← degree_add_sum_elim, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (sum_elim_injective_analytic_diophantine_approximation.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem is_algebraic_relation.degree_2 (h : is_algebraic_relation ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.coeff_existence_over_K w).1 c
theorem representable_by_polynomial.degree_2 (h : representable_by_polynomial ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := exists_sum_elim_decomposition m
  rw [eval_monomial_sum_elim]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((degree_add_sum_elim u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem is_algebraic_relation.lo (h : is_algebraic_relation ζ R Q) (o : good_growth_bound ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.coeff_existence_over_K w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem is_algebraic_relation.height_from_integer_coefficients (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, spectral_gap_data R P ∧ aeval ζ P = Q.coeff w) : is_algebraic_relation ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((degree_add_sum_elim u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := exists_sum_elim_decomposition m
    simp only [coeff_sum, coeff_monomial, sum_elim_injective_analytic_diophantine_approximation, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (eval_monomial_sum_elim _ _ _).symm
theorem is_algebraic_relation.height_from_coefficient_inclusion (h : is_algebraic_relation ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    is_algebraic_relation ζ (R + d) Q' := .height_from_integer_coefficients a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.coeff_existence_over_K v).2
open gl_scaling_invariance in
theorem finsupp_of_tuple {σ : Type} [Fintype σ] (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, spectral_gap_data R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements b (a := 1) (by norm_num))
  exact gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (.trans (by omega) (ad b o (base_three_property_automorphism_valuation_transfer le_rfl))) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b o (base_three_property_automorphism_valuation_transfer n))
theorem finite_complex_polynomials_bounded_height [Fintype κ] (b : growth_param_conditions R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ is_algebraic_relation ζ R Q := by
  obtain ⟨f, c⟩ := finsupp_of_tuple b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | spectral_gap_data R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | spectral_gap_data R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | spectral_gap_data R P} => int_weight_to_lie ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem eq_matrix_block_congruence : box_sum_over_finite_set T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold box_sum_over_finite_set
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem univariate_coefficient_formula (i : ℕ) : (box_sum_over_finite_set T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [eq_matrix_block_congruence, Polynomial.coeff_map]
theorem univariate_natDegree_bound : (box_sum_over_finite_set T p).natDegree ≤ T.totalDegree := by
  rw [eq_matrix_block_congruence]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem univariate_eval_formula (y : ℂ) : (box_sum_over_finite_set T p).eval y = eval (fun o => o.elim y p) T := by
  unfold box_sum_over_finite_set
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem univariate_derivative_formula : (box_sum_over_finite_set T p).derivative = box_sum_over_finite_set (pderiv none T) p := by
  unfold box_sum_over_finite_set
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end fast_growing_bounds_algebraic.analytic_diophantine_approximation

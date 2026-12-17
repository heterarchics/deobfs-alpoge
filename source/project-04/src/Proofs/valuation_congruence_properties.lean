import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.polynomial_height_bounds_3
set_option autoImplicit false
open E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open MvPolynomial (aeval optionEquivLeft)
open hilbert_function_degree_bounds.B.Z (mv_poly_approximation_monotone height_of_coeff_via_option_equiv optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence)
noncomputable section

namespace bounded_ackermann_dependence_framework.lie_algebra_integral_bounds
variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : algebraic_closure_Q_ideal_saturation_main_theorems} {p : Polynomial Ω} {p' : Polynomial algebraic_closure_Q_ideal_saturation_main_theorems}
def valuation_lt_one_of_close_to_c (O : ValuationSubring Ω) (u : Ω) (c : algebraic_closure_Q_ideal_saturation_main_theorems) : Prop := O.valuation (u - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) < 1
omit [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] in
theorem joint_filter (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] in
theorem mem_and_inv_mem_implies_reduction_nonzero (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] in
theorem swap_sum_components (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : valuation_lt_one_of_close_to_c O u c) (h' : valuation_lt_one_of_close_to_c O u' c') : valuation_lt_one_of_close_to_c O (u + u') (c + c') := by
  unfold valuation_lt_one_of_close_to_c; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : algebraic_closure_Q_ideal_saturation_main_theorems) : valuation_lt_one_of_close_to_c O (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) c := by simp [valuation_lt_one_of_close_to_c]
theorem perm_cond_apply (h : ∀ i, valuation_lt_one_of_close_to_c O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => joint_filter (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem eval_map_algebraMap_commutes_congruence_valuation_properties (c : algebraic_closure_Q_ideal_saturation_main_theorems) : (p'.map (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω)).eval (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) = algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (card_le_pow_self : ∀ c, algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c ∈ O)
include card_le_pow_self
theorem valuation_of_eval_bounded_by_one (c : algebraic_closure_Q_ideal_saturation_main_theorems) : O.valuation (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (card_le_pow_self c)
theorem aeval_valuation_one_preserved (h : c ≠ 0) : O.valuation (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) = 1 := (valuation_of_eval_bounded_by_one card_le_pow_self c).antisymm (not_lt.1 fun l => by
  have := joint_filter l (valuation_of_eval_bounded_by_one card_le_pow_self c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : valuation_lt_one_of_close_to_c O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (valuation_of_eval_bounded_by_one card_le_pow_self c)
  rwa [sub_add_cancel] at this
theorem one_2 (h : valuation_lt_one_of_close_to_c O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (aeval_valuation_one_preserved card_le_pow_self n).symm)).trans (aeval_valuation_one_preserved card_le_pow_self n)
theorem mul (h : valuation_lt_one_of_close_to_c O u c) (h' : valuation_lt_one_of_close_to_c O u' c') : valuation_lt_one_of_close_to_c O (u * u') (c * c') := by
  unfold valuation_lt_one_of_close_to_c
  rw [show u * u' - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω (c * c') = (u - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) * u' + (u' - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c') * algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (joint_filter h (le card_le_pow_self h')) (joint_filter h' (valuation_of_eval_bounded_by_one card_le_pow_self c))
theorem inv_2 (h : valuation_lt_one_of_close_to_c O u c) (n : c ≠ 0) : valuation_lt_one_of_close_to_c O u⁻¹ c⁻¹ := by
  have e := one_2 card_le_pow_self h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω)).2 n
  unfold valuation_lt_one_of_close_to_c
  rw [show u⁻¹ - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c⁻¹ = (u - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) * -(u⁻¹ * algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact joint_filter h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact valuation_of_eval_bounded_by_one card_le_pow_self _)
theorem to_mv_poly_unit {R κ : Type} [CommRing R] {_ : Algebra R algebraic_closure_Q_ideal_saturation_main_theorems} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω (algebraMap R algebraic_closure_Q_ideal_saturation_main_theorems a))
    {w : κ → Ω} {ξ : κ → algebraic_closure_Q_ideal_saturation_main_theorems} (h : ∀ l, valuation_lt_one_of_close_to_c O (w l) (ξ l)) (P : MvPolynomial κ R) : valuation_lt_one_of_close_to_c O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul card_le_pow_self hp (h i)
theorem congruent_aeval_int_mvPolynomial {κ : Type} {_ : Algebra ℤ algebraic_closure_Q_ideal_saturation_main_theorems} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → algebraic_closure_Q_ideal_saturation_main_theorems} (h : ∀ l, valuation_lt_one_of_close_to_c O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    valuation_lt_one_of_close_to_c O (aeval w P) (aeval ξ P) := to_mv_poly_unit card_le_pow_self (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem chain_module_at_index (h : ∀ i, valuation_lt_one_of_close_to_c O (p.coeff i) (p'.coeff i)) (c : algebraic_closure_Q_ideal_saturation_main_theorems) : valuation_lt_one_of_close_to_c O (p.eval (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c)) (p'.eval c) := by
  have := perm_cond_apply h (valuation_of_eval_bounded_by_one card_le_pow_self c)
  rwa [eval_map_algebraMap_commutes_congruence_valuation_properties] at this
theorem complex_e_root (h : ∀ i, valuation_lt_one_of_close_to_c O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, valuation_lt_one_of_close_to_c O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := perm_cond_apply h l
  have b := swap_sum_components (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (valuation_of_eval_bounded_by_one card_le_pow_self c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [eval_map_algebraMap_commutes_congruence_valuation_properties, aeval_valuation_one_preserved card_le_pow_self hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, valuation_lt_one_of_close_to_c O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ valuation_lt_one_of_close_to_c O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := chain_module_at_index card_le_pow_self h c
  have b := swap_sum_components (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (valuation_of_eval_bounded_by_one card_le_pow_self c') (valuation_of_eval_bounded_by_one card_le_pow_self c))
  rw [valuation_lt_one_of_close_to_c, e, map_zero, sub_zero] at a
  rw [one_2 card_le_pow_self (chain_module_at_index card_le_pow_self h c') hc] at b
  exact a.not_ge b
end

theorem val : valuation_ring_axiom := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, valuation_lt_one_of_close_to_c M.O u c → M.compatibility_condition_extension_data_boundedness u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (to_mv_poly_unit M.card_le_pow_self (fun _ => rfl) h P), fun P => k (congruent_aeval_int_mvPolynomial M.card_le_pow_self h P)⟩,
    fun u h n => k (inv_2 M.card_le_pow_self h n), fun p p' c h n e => (lift M.card_le_pow_self (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [valuation_lt_one_of_close_to_c])).1, fun _ => rfl⟩
  rw [← optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => mv_poly_approximation_monotone (height_of_coeff_via_option_equiv hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => one_2 M.card_le_pow_self (congruent_aeval_int_mvPolynomial M.card_le_pow_self M.pt _) (ne j n)
  have v := mem_and_inv_mem_implies_reduction_nonzero (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := complex_e_root (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] algebraic_closure_Q_ideal_saturation_main_theorems)) M.card_le_pow_self (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact congruent_aeval_int_mvPolynomial M.card_le_pow_self M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [valuation_lt_one_of_close_to_c, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end bounded_ackermann_dependence_framework.lie_algebra_integral_bounds

import Proofs.inductive_nonsingular_independence
import Proofs.bounded_predicate_tower
import Proofs.bounded_coeff_degree_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.valuation_integrality_bounds
open MvPolynomial Finset tower_exp_and_integral_bounds
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties poly_q gaussian_sum_period_domain)
open almost_complex_lattice_automorphic.Z.geometric_nullstellensatz_condition (AuxiliaryDataStructure det_delta_matrix)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem valuation_of_sum_bounded_valuation_integrality_bounds_2 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem integral_in_valuation_subring {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using valuation_of_sum_bounded_valuation_integrality_bounds_2 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem factorization_exponent_stability_result {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have index_three := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) index_three)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left index_three (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using index_three
  have p := pow_pos (one_pos.trans_le z) d
  have := valuation_of_sum_bounded_valuation_integrality_bounds_2 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg index_three p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) index_three
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem implies_X : auxiliary_condition_e := fun k σ _ R Q v s y ω tower_one_lower_bound n al monomial_to_poly dq embed_to_r_vector s0 u hy eq => by
  have e := Real.one_le_exp s0
  have matrix_right_inverse : ∀ c : k, vanishing_ideal_cone_geometry R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := factorization_exponent_stability_result e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => integral_in_valuation_subring e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (integral_in_valuation_subring e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((embed_to_r_vector i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := factorization_exponent_stability_result e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ nat_poly_bound_growth_bound_predicates R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (valuation_of_sum_bounded_valuation_integrality_bounds_2 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (support_card_le_bound n (embed_to_r_vector i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (matrix_right_inverse _ ((embed_to_r_vector i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [monomial_to_poly.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (iterated_map_bound_bounded_k (k := 2) tower_one_lower_bound)))
  have := factorial_le_tower_exp R
  have : 3 * R + 3 ≤ nat_poly_bound_growth_bound_predicates R := by nlinarith [sq_le_pow_three R]
  exact le_trans (by omega) (matrix_mul_span_mem (a := 3) (x := nat_poly_bound_growth_bound_predicates R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def spectral_gap_data (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := integer_matrix_properties f N (2 ^ N)
theorem spectral_gap_data.up (h : integer_matrix_properties f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : spectral_gap_data L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem spectral_gap_data.mul (h : spectral_gap_data N f) (h' : spectral_gap_data M g) : spectral_gap_data (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem spectral_gap_data.add (h : spectral_gap_data N f) (h' : spectral_gap_data N g) : spectral_gap_data (N + 1) (f + g) := spectral_gap_data.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem spectral_gap_data.neg_2 (h : spectral_gap_data N f) : spectral_gap_data N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem spectral_gap_data.project_all (h : spectral_gap_data N f) (r : σ → τ) : spectral_gap_data N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem spectral_gap_data.shift_deriv (two_pow_le_ack_three : gaussian_sum_period_domain) (h : spectral_gap_data N f) (i : σ) : spectral_gap_data (N + N) (pderiv i f) :=
  spectral_gap_data.up (N := N) (M := N + N) (by rw [pow_add]; exact (two_pow_le_ack_three σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem has_poly_coeff_bound_one : spectral_gap_data N (1 : MvPolynomial σ ℤ) := spectral_gap_data.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem has_poly_coeff_bound_zero : spectral_gap_data N (0 : MvPolynomial σ ℤ) := spectral_gap_data.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def period_domain_seminorm_axiom_bundle (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, spectral_gap_data N a ∧ spectral_gap_data N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem spectral_gap_data.apply_group_element_at_index (h : spectral_gap_data N f) : period_domain_seminorm_axiom_bundle e N (aeval e f) := ⟨f, 1, h, has_poly_coeff_bound_one, by simp, by simp⟩
theorem zero_is_bounded_ratio : period_domain_seminorm_axiom_bundle e N 0 := by simpa using (has_poly_coeff_bound_zero (N := N)).apply_group_element_at_index (e := e)
theorem one_is_bounded_ratio : period_domain_seminorm_axiom_bundle e N 1 := by simpa using (has_poly_coeff_bound_one (N := N)).apply_group_element_at_index (e := e)
theorem period_domain_seminorm_axiom_bundle.up (h : period_domain_seminorm_axiom_bundle e N q) (l : N ≤ M) : period_domain_seminorm_axiom_bundle e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, spectral_gap_data.up x l l, spectral_gap_data.up y l l, z⟩
theorem period_domain_seminorm_axiom_bundle.mul (h : period_domain_seminorm_axiom_bundle e N p) (h' : period_domain_seminorm_axiom_bundle e M q) : period_domain_seminorm_axiom_bundle e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem period_domain_seminorm_axiom_bundle.add (h : period_domain_seminorm_axiom_bundle e N p) (h' : period_domain_seminorm_axiom_bundle e M q) : period_domain_seminorm_axiom_bundle e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), spectral_gap_data.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem period_domain_seminorm_axiom_bundle.neg_2 (h : period_domain_seminorm_axiom_bundle e N q) : period_domain_seminorm_axiom_bundle e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.neg_2, y, z, by rw [map_neg, neg_mul, w]⟩
theorem period_domain_seminorm_axiom_bundle.action_preserves_membership (h : period_domain_seminorm_axiom_bundle e N q) : period_domain_seminorm_axiom_bundle e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem integrality_sum (t : Finset τ) {x : τ → K} (h : ∀ i, period_domain_seminorm_axiom_bundle e N (x i)) : period_domain_seminorm_axiom_bundle e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact zero_is_bounded_ratio
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem integrality_product (t : Finset τ) {x : τ → K} (h : ∀ i, period_domain_seminorm_axiom_bundle e N (x i)) : period_domain_seminorm_axiom_bundle e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact one_is_bounded_ratio
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem integrality_matrix_determinant {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, period_domain_seminorm_axiom_bundle e N (A i j)) : period_domain_seminorm_axiom_bundle e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (integrality_sum (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := integrality_product univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.neg_2
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem error_bound_for_injective_evaluation (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem period_domain_seminorm_axiom_bundle.shift_deriv (two_pow_le_ack_three : gaussian_sum_period_domain) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, period_domain_seminorm_axiom_bundle e (N + N) (d (e j))) (h : period_domain_seminorm_axiom_bundle e N q) : period_domain_seminorm_axiom_bundle e (13 * N ^ 2) (d q) := by
  have k : ∀ a, spectral_gap_data N a → period_domain_seminorm_axiom_bundle e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [error_bound_for_injective_evaluation]
    exact (integrality_sum univ fun j => (x.shift_deriv two_pow_le_ack_three j).apply_group_element_at_index.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).neg_2).mul y.apply_group_element_at_index.action_preserves_membership).up (by nlinarith)
theorem list_prod_in_group (p1 : poly_q) (two_pow_le_ack_three : gaussian_sum_period_domain) : derivation_lattice_bound := fun K κ _ _ _ s R δ e I tower_one_lower_bound n st eq m l => by
  classical
  have lead_is_unit_of_unipotent_times_block_diagonal : 65536 ≤ R := tower_one_lower_bound
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have norm_at_infty : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, period_domain_seminorm_axiom_bundle e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := error_bound_for_injective_evaluation (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [pm_identity, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((spectral_gap_data.shift_deriv two_pow_le_ack_three q_bracket_bound (some a)).project_all fun o => o.elim j I).neg_2, (spectral_gap_data.shift_deriv two_pow_le_ack_three q_bracket_bound none).project_all fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, AuxiliaryDataStructure δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ nat_poly_bound_growth_bound_predicates^[3 * m + 1] R ∧ ∀ q ∈ T, period_domain_seminorm_axiom_bundle e (nat_poly_bound_growth_bound_predicates^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, period_domain_seminorm_axiom_bundle e (nat_poly_bound_growth_bound_predicates R) (e j) := fun j => by
        simpa using (spectral_gap_data.up (f := X j) (N := 1) (M := 0) (L := nat_poly_bound_growth_bound_predicates R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (power_ge_self R))
          (Nat.zero_le _)).apply_group_element_at_index (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [AuxiliaryDataStructure, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ nat_poly_bound_growth_bound_predicates R by nlinarith [sq_le_pow_three R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).action_preserves_membership]
    | succ m ih =>
      obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := ih
      have l := R_le_iterated_F (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize nat_poly_bound_growth_bound_predicates^[3 * m + 1] R = N at t2 sum_bounded_by_next_growth l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ nat_poly_bound_growth_bound_predicates N := (Fintype.card_piFinset_const T s).trans_le (two_pow_q_leq_C (by omega) (by omega))
      have standard_derivative_on_ratfunc : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, period_domain_seminorm_axiom_bundle e (N.factorial * (N * (13 * N ^ 2) + 1)) (det_delta_matrix δ x) := fun x h =>
        (integrality_matrix_determinant fun a b => (sum_bounded_by_next_growth _ (Fintype.mem_piFinset.1 h b)).shift_deriv (δ a) two_pow_le_ack_three (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (norm_at_infty.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (norm_at_infty.trans l))))
      have two : ∀ a b, a ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates N) → b ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates N) → a + b ≤ nat_poly_bound_growth_bound_predicates^[3] N := fun a b x y =>
        show a + b ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates N)) by nlinarith [sq_le_pow_three (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates N))]
      have extract_witness_from_existential_bounded_field_degree_framework : N.factorial * (N * (13 * N ^ 2) + 1) ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates N) := matrix_mul_span_mem (factorial_le_tower_exp N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (two_pow_q_leq_C (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => det_delta_matrix δ x / det_delta_matrix δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (R_le_iterated_F 2 N)) ((card_image₂_le _ _ _).trans (matrix_mul_span_mem c c))), fun q h => ?_⟩
      · rw [AuxiliaryDataStructure, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (sum_bounded_by_next_growth q h).up (R_le_iterated_F 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((standard_derivative_on_ratfunc x a).mul (standard_derivative_on_ratfunc x' b).action_preserves_membership).up (two _ _ extract_witness_from_existential_bounded_field_degree_framework extract_witness_from_existential_bounded_field_degree_framework)
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := key m
  have top : nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' nat_poly_bound_growth_bound_predicates]
    refine (iterate_finrank_span_bound_by_ackermann _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((iterated_ack5_le_ack6 (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (sq_le_pow_three R)
  generalize nat_poly_bound_growth_bound_predicates^[3 * m + 1] R = N at t2 sum_bounded_by_next_growth top
  have embed_to_r_vector : ∀ a : MvPolynomial κ ℤ, spectral_gap_data N a → analytic_path_structure (A 1 R) a := fun a h =>
    mv_poly_height_bound_mono ⟨(p1 κ a N _ h).1.trans (power_ge_self N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact denominator_monotone (alpha_k_is_integer (K := ℤ) this Nat.one_le_two_pow) (two_pow_q_leq_C (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((power_ge_self N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := sum_bounded_by_next_growth q h; ⟨a, b, embed_to_r_vector a x, embed_to_r_vector b y, z⟩⟩
end fast_growing_bounds_algebraic.Z.valuation_integrality_bounds

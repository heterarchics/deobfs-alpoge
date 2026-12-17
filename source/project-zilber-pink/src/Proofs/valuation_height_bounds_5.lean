import Proofs.diophantine_approximation_11
import Proofs.divisor_class_nonvanishing
import Proofs.nonvanishing_polynomial_approx
import Proofs.polynomial_growth_valuation_injectivity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (valuation_ring_contraction)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (ht p_adic_condition)
open automorphic_transfer_framework.R (transcendental_witness)
open NumberField almost_complex_lattice_automorphic.H.countability_and_automorphisms Height Module

abbrev matrix_mv_polynomial_entries (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem lift_mul_invariance {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem orbit_embedding {k : vector_field_and_frame_conditions} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence] at this
  simpa using this
def asymptotic_height_bound (k : vector_field_and_frame_conditions) (x : k) (A : ℕ) : transcendental_witness := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def height_bound_condition_valuation_equivalence_asymptotics (η : ℝ) (x : ℂ) : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : vector_field_and_frame_conditions} [NumberField k]
theorem cyclotomic_field_degree_at_least_one : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem wt_monotone {P Q : transcendental_witness} {t t' : ℝ} (h : p_adic_condition k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : p_adic_condition k Q t' := fun S hS =>
  (h S fun v boolean_component_weight => (hS v boolean_component_weight).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem weight_empty_zero (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {Q : transcendental_witness} (h : ∀ O, ¬ Q O) : p_adic_condition k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem weight_principal_divisor (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {N : ℕ} (h : 0 < N) : p_adic_condition k (fun O => O.valuation (N : ℂ) < 1) N :=
  wt_monotone ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem tower_one_lower_bound (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {k' : vector_field_and_frame_conditions} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (mem_A_zero_iff : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : p_adic_condition k (asymptotic_height_bound k' x A) (e * H / A) :=
  wt_monotone (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 mem_A_zero_iff)) (fun _ => id) (by
    have := (div_le_iff₀' cyclotomic_field_degree_at_least_one).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def main_conjunction_structure (W : transcendental_witness → Prop) (n : ℕ) (b : ℝ) (𝒬 : transcendental_witness) : Prop :=
  ∃ ℱ : Finset transcendental_witness, ℱ.card ≤ n ∧ p_adic_condition k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace main_conjunction_structure
variable {W W' : transcendental_witness → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : transcendental_witness}
theorem one_2 (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (h : W 𝒬) : main_conjunction_structure k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, weight_empty_zero wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : main_conjunction_structure k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : main_conjunction_structure k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, wt_monotone y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem add_union_x (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {ι : Type} [Fintype ι] (R : ι → transcendental_witness) (index_three : 0 ≤ b) (h : ∀ O, matrix_mv_polynomial_entries O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → main_conjunction_structure k W n b (R i)) : main_conjunction_structure k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show main_conjunction_structure k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, wt_monotone (weight_empty_zero wt (not_exists.1 e)) (fun _ a => a.1) index_three, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    wt_monotone ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem inst_or (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {R : transcendental_witness} (o : p_adic_condition k R b) (o' : main_conjunction_structure k W n b' fun O => 𝒬 O ∧ ¬ R O) : main_conjunction_structure k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, wt_monotone ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end main_conjunction_structure

theorem real_to_complex (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (x : k) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.minimal_height_height_bounds_and_theta_series_approximation ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ cyclotomic_field_degree_at_least_one.ne', logHeight₁_eq_logHeight]⟩).1
theorem conjugate_height_bound (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : height_bound_condition_valuation_equivalence_asymptotics (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], real_to_complex h0, real_to_complex h0] at this
  exact (div_le_iff₀' cyclotomic_field_degree_at_least_one).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) cyclotomic_field_degree_at_least_one.le))
theorem ht_nonneg_valuation_height_diophantine_approximation {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) cyclotomic_field_degree_at_least_one.le
theorem weight_entry_bound {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' cyclotomic_field_degree_at_least_one).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem bound_add_diophantine_approximation_bounds_7 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (cyclotomic_field_degree_at_least_one (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem divX_eval2_identity {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [bound_add_diophantine_approximation_bounds_7 d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def pure_shimura_bounds_composite_structure (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (bound_add_diophantine_approximation_bounds_7 d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem every_mv_polynomial_is_bounded {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ pure_shimura_bounds_composite_structure κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem monic_root_height_bound {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => every_mv_polynomial_is_bounded (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (cyclotomic_field_degree_at_least_one.trans_le d).le
  have germ_at_zero := mul_nonneg G.cast_nonneg H0
  have := divX_eval2_identity (H := (G + 1) * H) (by linarith) b n (fun i => eval_ring_hom_transcendence_valuation_bounds_3 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (m₀ m c : ℕ)
def compatible_subring_structure (B : ℕ) (η : ℝ) (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (s : transcendental_witness) : Prop :=
  ∃ (I : index_data_structure C m) (x : _) (k' : vector_field_and_frame_conditions) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ shift_le_x I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ automorphic_transfer_framework.R.prime_set_valuation_condition I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem compatible_subring_structure.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : compatible_subring_structure C ζ m₀ m c B η k y s) (eta_pos : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    compatible_subring_structure C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans (Nat.mul_le_mul_right _ e), ackermann_bound_by_A.trans (by gcongr),
    fun P p => (iterate_ack_four_le_ack_six P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ bound_iterated k_leq_R_bound card_le_two_pow_T => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ bound_iterated k_leq_R_bound card_le_two_pow_T
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem algebraic_independence_under_automorphism (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) {y} {k : vector_field_and_frame_conditions} [NumberField k] {ξ} (h : automorphic_transfer_framework.conjugate_root_condition C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    height_bound_condition_valuation_equivalence_asymptotics (ht ξ) (σ (proportional_entries_from (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = proportional_entries_from (C.θ 3) c₀ y c from h.2 _) ▸ conjugate_height_bound h0 ξ _ σ

end almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data

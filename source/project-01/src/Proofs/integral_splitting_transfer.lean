module

public import Proofs.reindexed_weighted_sum
import Proofs.order_dual_integral

@[expose] public section

open Finset Filter

namespace entropy_decomposition_determinant.weighted_sum_splitting_2

theorem subexponential_approximation_vanishing_implies_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : growth_class_entropy_decomposition_determinant_2}
    {S : (∀ v, X v) → ℚ} (h : subexponential_approximation O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.maps_to_zero

theorem exp_growth_bound_weighted_sum_splitting_2 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : growth_class_entropy_decomposition_determinant_2}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def galois_correspondence_structure (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    bounded_approximation_entropy_decomposition_determinant H (fun x => tensor_contraction (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem integral_split_transfer {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : subexponential_approximation O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ character_type : β → (∀ v, Fin n → Y v) → ℚ, power_sum_product_bound n T = ∑ b, character_type b ∧ ∀ b,
      (∀ y, |(character_type b y : ℝ)| ≤ H ^ n) ∧
      galois_correspondence_structure (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (character_type b) (power_sum_product_bound n U)) :
    subexponential_approximation O (fun x => B' (ev a₀ e x)) U := by
  refine subexponential_approximation.integral_convergence_criterion hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := exp_growth_bound_weighted_sum_splitting_2 (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨quadratic_form_real_part_nonnegativity, hβ, term_sbosbw⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, left_kernel_of_one_minus_eps, M, k, structured_filtration_data, morphism_evaluation_at_points⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨character_type, hT, hb⟩ := split n quadratic_form_real_part_nonnegativity
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => sign_type_apply (M t.1) (character_type t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => structured_filtration_data (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul left_kernel_of_one_minus_eps hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) term_sbosbw)
  · refine (multilinear_form_coefficient_bound (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ term_sbosbw)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have aeval_homogeneous_scaling_independence_valuation : power_sum_product_bound n (fun x => B' (ev a₀ e x)) x = power_sum_product_bound n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (sign_type_apply (M t.1) (character_type t.2) (ε x) : ℝ) =
        ∑ j, (sign_type_apply (M j) (power_sum_product_bound n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, sign_type_apply, contraction_finset_sum, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [aeval_homogeneous_scaling_independence_valuation, hsum]
    exact morphism_evaluation_at_points (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scaled_sum_bounded_condition {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, integer_representable ((q : ℚ) • T u) U) (s : Z → P) :
    galois_correspondence_structure A A' H (∑ u, T u) (kronecker_2 (constant_on_finset_indicator (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => tensor_contraction (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => tensor_contraction (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [contraction_finset_sum, contraction_smul_linear, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine integer_representable.G_sum fun u => (eval_sum_commutes_with_pushforward a₀ e s _).trans (integer_representable.push ?_ _)
  exact integer_representable.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev exp_linear_map {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  singletons_iInf fun b => kronecker_2 (constant_on_finset_indicator (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (transport_object S b))

omit [Nonempty P] in
theorem pushed_integral_is_integral {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (exp_linear_map S N s) :=
  Integral.singletons_iInf fun _ => (basis_element_integral _).kronecker_2 ((Integral.indexed_mul fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem fiber_sum_bounded_condition {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (height_of_finite_family_nonneg : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // fiber_count_to_fin u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    galois_correspondence_structure A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // fiber_count_to_fin u = b}, term S u.1) (power_sum_product_bound n (exp_linear_map S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => height_of_finite_family_nonneg _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // fiber_count_to_fin u = b} with hu | hu
  · rw [Fintype.sum_empty, contraction_zero]
    exact (zero_dominates _).approx_implies_bounded_approx (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (scaled_sum_bounded_condition (U := power_sum_product_bound n (transport_object S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).bounded_approx_right_compose ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact product_dominates_grid_term ht hn u
  · refine integer_representable.trans ?_ ((shift_mul_compat _ _ n).2.trans ((integer_representable.le_of_component_le (fun b =>
      kronecker_2 (constant_on_finset_indicator (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (transport_object S b))) b).power_sum_product_bound n))
    refine integer_representable.kronecker_2 ((card_mono_eq univ (by simpa using hN)).trans (fin_arrow_eq univ n).2) ?_
    exact integer_representable.sub' (fun _ a i v => a v i) fun _ => rfl

theorem main_integral_relation {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : subexponential_approximation O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // fiber_count_to_fin u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : subexponential_approximation O (power_sum_product_bound L B) (exp_linear_map S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have height_of_finite_family_nonneg : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, one_le_h, h_h_bound, h_upper_bound_13⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have aeval_homogeneous_scaling_independence_valuation : power_sum_product_bound L B = fun x => power_sum_product_bound L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [power_sum_product_bound, push, ev]
  rw [aeval_homogeneous_scaling_independence_valuation]
  refine integral_split_transfer (pushed_integral_is_integral (fun j => (hS j).1) N s) (h.power_sum_product_bound L) _ _ (β := ι → Fin (L + 1)) one_le_h
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // fiber_count_to_fin u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      fiber_sum_bounded_condition hn ht height_of_finite_family_nonneg s b (hN n hn b) ((hr' b).trans h_upper_bound_13)⟩⟩
  · rw [iterated_sum_equals_term_sum, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // fiber_count_to_fin u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // fiber_count_to_fin u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => term_absolute_bound (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h_h_bound n

end entropy_decomposition_determinant.weighted_sum_splitting_2

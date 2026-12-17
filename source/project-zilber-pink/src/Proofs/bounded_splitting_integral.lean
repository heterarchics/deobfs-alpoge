module

public import Proofs.weighted_sum_fiber_splitting
import Proofs.integral_approximation

@[expose] public section

open Finset Filter

namespace entropy_decomposition_determinant.weighted_sum_splitting

theorem vanishing_of_zero_pairing {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : growth_class_entropy_decomposition_determinant_3}
    {S : (∀ v, X v) → ℚ} (h : sign_type_approximation_property O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.e_vanishes_above_R

theorem exp_growth_bound_weighted_sum_splitting_3 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  obtain ⟨h1, hk, hl⟩ := by simpa only [max_le_iff] using hn
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hk
    exact (mul_comm (n : ℝ) _ ▸ hk).trans (summation_exp_bounds.subadditive_exp_bound _)
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    exact summation_exp_bounds.x_le_exp_x_over_40 hη hl

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
    {O : growth_class_entropy_decomposition_determinant_3}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)]
      [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def galois_correspondence_structure (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ)
    (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    bounded_approximation_entropy_decomposition_determinant H (fun x => factor_sum_product (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem splitting_main_theorem {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ}
    (hU : Integral U)
    (h : sign_type_approximation_property O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ}
        (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ full_partition_conditions : β → (∀ v, Fin n → Y v) → ℚ, nat_poly_bound_growth_bound_predicates n T = ∑ b, full_partition_conditions b ∧ ∀ b,
        (∀ y, |(full_partition_conditions b y : ℝ)| ≤ H ^ n) ∧ galois_correspondence_structure (fun p => Fin n → A p) (fun v => Fin n → A' v)
        (H ^ n) (full_partition_conditions b) (nat_poly_bound_growth_bound_predicates n U)) :
    sign_type_approximation_property O (fun x => B' (ev a₀ e x)) U := by
  refine sign_type_approximation_property.approx_implies_limit hU fun η hη => ?_
  have hP : 1 ≤ ∏ v, ((Fintype.card (Y v) : ℝ) + 1) :=
    Finset.one_le_prod₀ fun v _ => le_add_of_nonneg_left (by positivity)
  obtain ⟨n₁, hn₁⟩ := exp_growth_bound_weighted_sum_splitting_3 (Fintype.card β) _ (one_le_mul_of_one_le_of_one_le hP hH) hη
  refine growth_class_entropy_decomposition_determinant_3.lift_chain_structure.mono (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.tower_le_prod (h (η / 2) (by positivity)) (O.filter_contains_threshold n₁)) ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨quadratic_form_real_part_nonnegativity, hβ, h_alg_indep_apply⟩ := hn₁ n hn
  obtain ⟨J, left_kernel_of_one_minus_eps, M, hh, expression_valuation_geometric_conditions_7, hM⟩ := hB θ
  obtain ⟨full_partition_conditions, hsum, h_t_upper⟩ := split n (by exact_mod_cast quadratic_form_real_part_nonnegativity)
  let ε := ev (fun v (_ : Fin n) => a₀ v) fun p (a : Fin n → A p) i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun i x => tensor_scaling (M i.1) (full_partition_conditions i.2) (ε x),
      fun i => 1 / 2 ^ hh i.1, fun x => expression_valuation_geometric_conditions_7 (ε x), ?_, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) :=
          mul_le_mul left_kernel_of_one_minus_eps hβ (by positivity) (by positivity)
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · have := (h_t_upper i.2).2 (fun v a y => ((M i.1 v a y : ℤ))) (fun v _ => a₀ v)
      (fun p a i => e p (a i))
    simp only [SignType.intCast_cast] at this
    exact this.mono
        ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hP) n).trans h_alg_indep_apply)
  · refine (absolute_bound (a := fun _ => 1) (fun v a y => ?_) (h_t_upper i.2).1 (ε x)).trans ?_
    · rcases M i.1 v a y with _ | _ | _ <;> simp
    refine le_trans ?_ h_alg_indep_apply
    simp only [one_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, mul_pow, ← Finset.prod_pow]
    gcongr with v
    linarith
  · have h1 : nat_poly_bound_growth_bound_predicates n (fun x => B' (ev a₀ e x)) x = nat_poly_bound_growth_bound_predicates n B' (ε x) :=
      Finset.prod_congr rfl fun i _ => congrArg B' (funext fun v => by cases v <;> rfl)
    have hS : ∑ i : Fin J × β, 1 / 2 ^ hh i.1 * (tensor_scaling (M i.1) (full_partition_conditions i.2) (ε x) : ℝ) =
        ∑ j, (tensor_scaling (M j) (nat_poly_bound_growth_bound_predicates n T) (ε x) : ℝ) / 2 ^ hh j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [tensor_scaling, hsum, contraction_finset_sum, Finset.sum_apply]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hS]
    exact hM (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bounded_split_of_scaled_integral_sum {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q)
        {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, integer_factorizable ((q : ℚ) • T u) U) (s : Z → P) :
    galois_correspondence_structure A A' H (∑ u, T u) (proj_second_component (of_finset_x (A := κ) univ) (push (Sum.elim id s) U)) := by
  intro C a₀ e
  refine ⟨q, hq, hH, ?_⟩
  have key : ((q : ℚ) • fun x => factor_sum_product (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => factor_sum_product (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp [contraction_finset_sum, smul_right_entropy_decomposition_determinant, Finset.sum_apply, Finset.mul_sum]
  rw [key]
  exact integer_factorizable.height_sum_le_bounded_arithmetic_instances_3 fun u => (eval_push_sum_compat a₀ e s _).trans ((integer_factorizable.trans ⟨C, fun _ => rfl⟩ (h u)).push _)

abbrev diophantine_union {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  singletons_iInf fun b => proj_second_component (of_finset_x (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (extract_fin_option S b))

omit [Nonempty P] in
theorem integral_of_pushed_family {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (diophantine_union S N s) :=
  Integral.singletons_iInf fun _ => (basis_element_integral _).proj_second_component ((Integral.indexed_mul fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem bounded_split_of_cardinality_bound {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (height_of_finite_family_nonneg : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ}
        (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // fiber_index u = b} ≤ N b ^ n)
        {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    galois_correspondence_structure A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // fiber_index u = b}, term S u.1)
        (nat_poly_bound_growth_bound_predicates n (diophantine_union S N s)) := by
  have zero_character_bounded_denominator : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs :=
    Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun m _ => height_of_finite_family_nonneg _)
  have one_le_h : (1 : ℝ) ≤ H ^ n := one_le_pow₀ (le_trans (by exact_mod_cast zero_character_bounded_denominator) hH)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // fiber_index u = b} with hκ | hκ
  · intro C a₀ e
    refine ⟨1, one_pos, by simpa using one_le_h, ?_⟩
    rw [Finset.sum_of_isEmpty, zero_right_entropy_decomposition_determinant]
    simp only [Pi.zero_apply, Nat.cast_one, one_smul]
    exact (funext fun _ => rfl : (fun _ => (0 : ℚ)) = 0) ▸ zero_dominates _
  have h_sc_reaches : 0 < N b :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0, hn.ne'] using Fintype.card_pos.trans_le hN
  haveI : Nonempty (Fin (N b)) := ⟨⟨0, h_sc_reaches⟩⟩
  intro C a₀ e
  refine (bounded_split_of_scaled_integral_sum (U := nat_poly_bound_growth_bound_predicates n (extract_fin_option S b)) (q := (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs ^ n)
      (pow_pos zero_character_bounded_denominator n) (by push_cast; exact pow_le_pow_left₀ (by positivity) hH n)
      (fun u => by obtain ⟨u, rfl⟩ := u; exact scaled_term_divisibility ht hn u) (s b) C a₀ e).target_weakening
    ((((card_mono_eq univ (by simpa using hN)).trans (fin_arrow_eq _ n).2).proj_second_component
        (integer_factorizable.sub' (fun _ (x : ∀ v, Fin n → _) i v => x v i) fun _ => rfl)).trans
        ((shift_mul_compat _ _ n).2.trans
        ((integer_factorizable.le_of_component_le
        (fun b => proj_second_component (of_finset_x (A := Fin (N b)) univ)
        (push (Sum.elim id (s b)) (extract_fin_option S b))) b).nat_poly_bound_growth_bound_predicates n)))

theorem pairing_via_pushed_family {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : sign_type_approximation_property O (push Sum.inl B) (∑ j, S j)) (L : ℕ)
        {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // fiber_index u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : sign_type_approximation_property O (nat_poly_bound_growth_bound_predicates L B) (diophantine_union S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : Σ j, ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) =>
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (((Fintype.card ι : ℝ) * max r 0) ^ L) (max (r' : ℝ) 1)
  have one_le_h : 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have key := splitting_main_theorem (integral_of_pushed_family (fun j => (hS j).1) N s) (h.nat_poly_bound_growth_bound_predicates L) (fun _ _ => x₀)
    (fun p (a : Fin L → X p) i => Function.update x₀ p (a i)) (β := ι → Fin (L + 1)) one_le_h fun n hn =>
    ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // fiber_index u = b}, term S u.1, ?_, fun b =>
        ⟨fun z => ?_, bounded_split_of_cardinality_bound hn ht (fun j h0 => hy j (by simp [ht, h0])) s b (hN n hn b)
        ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩⟩
  · convert key using 1
    funext x
    simp [nat_poly_bound_growth_bound_predicates, push, ev]
  · rw [iterated_sum_equals_term_sum]
    exact (Fintype.sum_fiberwise fiber_index (term S)).symm
  · dsimp only
    rw [Finset.sum_apply, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun u _ => term_absolute_value_bound
        (fun j y => (hr ⟨j, y⟩).trans (le_max_left r 0)) u.1 z).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n)
        (by positivity)).trans ?_
    · exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
    rw [← mul_pow, ← mul_pow]
    gcongr
    exact le_max_left _ _

end entropy_decomposition_determinant.weighted_sum_splitting

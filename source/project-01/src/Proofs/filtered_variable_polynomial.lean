module
public import Proofs.height_bound_conjecture_2
public import Proofs.log_height_sum_bound
public import Proofs.polynomial_l1_norm_height
public import Proofs.derivation_chain_rule_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_system System
open Fintype (card)

namespace filtered_polynomial_evaluation

variable {S : System} (lead : S.B → S.σ)

def sum_map_id_inl : S.independent_pair_structure lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def specialized_aeval : S.σ ⊕ S.ν → MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem filtered_variable_derivative_identity (m : S.independent_pair_structure lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (specialized_aeval lead o) = if o = sum_map_id_inl lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [specialized_aeval, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [sum_map_id_inl, eq_comm, Subtype.ext_iff]
    · simp only [specialized_aeval, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [sum_map_id_inl, this]
      · simp [sum_map_id_inl]
  · simp only [specialized_aeval, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [sum_map_id_inl, eq_comm]

variable {lead}

theorem aeval_filtered_variable_recovery {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.is_normalized_x lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ sum_map_id_inl lead) (specialized_aeval lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [specialized_aeval, h, sum_map_id_inl]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [specialized_aeval, h, h1]
  · simp [specialized_aeval, sum_map_id_inl]

theorem aeval_composition_with_filtered_map {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.is_normalized_x lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ sum_map_id_inl lead) (aeval (specialized_aeval lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ sum_map_id_inl lead) (specialized_aeval lead o)) = x from funext (aeval_filtered_variable_recovery hn)]

theorem derivative_aeval_compatibility {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.is_normalized_x lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.independent_pair_structure lead ⊕ S.ν) :
    aeval (x ∘ sum_map_id_inl lead) (pderiv m (aeval (specialized_aeval lead) P)) = aeval x (pderiv (sum_map_id_inl lead m) P) := by
  have h : pderiv m (aeval (specialized_aeval lead) P) =
      ∑ o, aeval (specialized_aeval lead) (pderiv o P) * pderiv m (specialized_aeval lead o) := by
    convert bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.derivation_chain_rule_algebraic_height_bounds_5_3 _ _ (pderiv m) (specialized_aeval lead) P <;> congr
  rw [h]
  simp only [filtered_variable_derivative_identity, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (sum_map_id_inl lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aeval_composition_with_filtered_map hn _

theorem vanishing_on_excluded_indices {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.valid_induction_hypothesis x v)
    (s : S.independent_pair_structure lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_invariance_under_inclusion {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (sum_map_id_inl lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, sum_map_id_inl, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem weighted_sum_derivative_identity {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.valid_induction_hypothesis x v)
    (s : S.independent_pair_structure lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (sum_map_id_inl lead m) * aeval (x ∘ sum_map_id_inl lead) (pderiv m (specialized_aeval lead o)) = v s.1 o := by
  simp only [filtered_variable_derivative_identity, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_invariance_under_inclusion lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [vanishing_on_excluded_indices hyp s ht]]
  simp

variable (lead) in
def rho_polynomial_image (i : S.ν) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ := aeval (specialized_aeval lead) (S.ρ i)

theorem reindexed_system_satisfies {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.valid_induction_hypothesis x v)
    (hn : S.is_normalized_x lead x) :
    trivial_square_zero_spec (rho_polynomial_image lead) (x ∘ sum_map_id_inl lead) fun s m => v s.1 (sum_map_id_inl lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [rho_polynomial_image, aeval_composition_with_filtered_map hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ sum_map_id_inl lead) (pderiv (.inr j) (rho_polynomial_image lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, rho_polynomial_image, derivative_aeval_compatibility hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [sum_map_id_inl, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [rho_polynomial_image, derivative_aeval_compatibility hn]
    rw [sum_invariance_under_inclusion lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [vanishing_on_excluded_indices hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev extended_variable_index : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def rational_function_evaluation_filtered_polynomial_evaluation {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : extended_variable_index S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def rational_function_polynomial {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : extended_variable_index S) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else specialized_aeval lead k.1 + C ((k.2.2 : ℕ) : ℤ) * specialized_aeval lead k.2.1

variable (lead) in
open Classical in
def denominator_poly_filtered_polynomial_evaluation {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : extended_variable_index S) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else specialized_aeval lead k.2.1

def derivative_quotient_term {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.independent_pair_structure lead)
    (k : extended_variable_index S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem denominator_nonzero_and_product {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.is_normalized_x lead x) (k : extended_variable_index S) :
    aeval (x ∘ sum_map_id_inl lead) (denominator_poly_filtered_polynomial_evaluation lead x k) ≠ 0 ∧
      aeval (x ∘ sum_map_id_inl lead) (denominator_poly_filtered_polynomial_evaluation lead x k) * rational_function_evaluation_filtered_polynomial_evaluation x k = aeval (x ∘ sum_map_id_inl lead) (rational_function_polynomial lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [denominator_poly_filtered_polynomial_evaluation, rational_function_polynomial, rational_function_evaluation_filtered_polynomial_evaluation, h]
  · simp only [denominator_poly_filtered_polynomial_evaluation, rational_function_polynomial, rational_function_evaluation_filtered_polynomial_evaluation, h, ↓reduceIte, map_add, map_mul, aeval_C, aeval_filtered_variable_recovery hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem derivative_sum_identity_filtered_polynomial_evaluation {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.valid_induction_hypothesis x v)
    (hn : S.is_normalized_x lead x) (s : S.independent_pair_structure lead) (k : extended_variable_index S) :
    aeval (x ∘ sum_map_id_inl lead) (denominator_poly_filtered_polynomial_evaluation lead x k) * derivative_quotient_term x v s k =
      ∑ m, v s.1 (sum_map_id_inl lead m) * (aeval (x ∘ sum_map_id_inl lead) (pderiv m (rational_function_polynomial lead x k)) -
        aeval (x ∘ sum_map_id_inl lead) (pderiv m (denominator_poly_filtered_polynomial_evaluation lead x k)) * rational_function_evaluation_filtered_polynomial_evaluation x k) := by
  by_cases h : x k.2.1 = 0
  · simp [denominator_poly_filtered_polynomial_evaluation, rational_function_polynomial, derivative_quotient_term, h]
  · have hA := weighted_sum_derivative_identity hyp s k.1
    have hB := weighted_sum_derivative_identity hyp s k.2.1
    simp only [denominator_poly_filtered_polynomial_evaluation, rational_function_polynomial, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aeval_filtered_variable_recovery hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (sum_map_id_inl lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ sum_map_id_inl lead) (pderiv m (specialized_aeval lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have phi_preserves_sum_condition : ∑ m, v s.1 (sum_map_id_inl lead m) * (aeval (x ∘ sum_map_id_inl lead) (pderiv m (specialized_aeval lead k.2.1)) *
        rational_function_evaluation_filtered_polynomial_evaluation x k) = v s.1 k.2.1 * rational_function_evaluation_filtered_polynomial_evaluation x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, phi_preserves_sum_condition]
    simp only [derivative_quotient_term, rational_function_evaluation_filtered_polynomial_evaluation]
    field_simp
    ring

variable (lead) in
def frame_to_index_map (k : S.Frame) (t : S.independent_pair_structure lead) : extended_variable_index S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem sum_map_id_inl_injective : Function.Injective (sum_map_id_inl lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem poly_degree_monotone_algebraic_independence_bounding {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : bounded_height_number_field_conditions a P) (hab : a ≤ b) :
    bounded_height_number_field_conditions b P :=
  (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold ι 2 a b P 0 le_rfl).1 h hab

theorem height_C_polynomial_l1_norm_height {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : bounded_height_number_field_conditions 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (monomial 0 c) ≤ 2 ^ 1
  rw [bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_monomial]
  omega

theorem coeff_bound_variable_coefficient_bound_shift {ι : Type} (i : ι) : bounded_height_number_field_conditions 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (monomial _ 1) ≤ 2 ^ 1
  rw [bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_monomial]
  omega

variable (lead) in
theorem degree_bound_filtered_polynomial_evaluation (o : S.σ ⊕ S.ν) : bounded_height_number_field_conditions 1 (specialized_aeval lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [specialized_aeval, dite_eq_left_of_eq_true (eq_true h)]
      exact coeff_bound_variable_coefficient_bound_shift _
    · simp only [specialized_aeval, dite_eq_right_of_eq_false (eq_false h)]
      exact height_C_polynomial_l1_norm_height (c := 1) (by norm_num)
  · exact coeff_bound_variable_coefficient_bound_shift _

theorem general_degree_bound {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : elimination_height_bounds.choice_admissibility β n P) (hι : card ι ≤ n) : bounded_height_number_field_conditions ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.finsupp_apply_le_sum m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem log_height_bound_filtered_polynomial_evaluation {F : Type} [Field F] [NumberField F] (euler : vanishing_on_nonbranch) (hl : S.lead_is_section lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.valid_induction_hypothesis x v) (hn : S.is_normalized_x lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, log_height_by_label S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine main_result_12 (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem growth_function_product_sum_bound {G : ℕ → ℕ} (hG : good_basis_data G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem growth_function_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_basis_data G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem exponential_quadratic_inequality (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem lift_triple_iteration_bound {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (growth_function_product_sum_bound hG.1) 96 (G^[3] b)

theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (exponential_quadratic_inequality n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (lift_triple_iteration_bound hG n)

theorem k_log_bound_by_lift {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((exponential_quadratic_inequality (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (growth_function_product_sum_bound hG.1 _))
  have h3 := (growth_function_quadratic_lower_bound hG.1 (G (n + d))).2
  have h4 := (growth_function_quadratic_lower_bound hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (lift_triple_iteration_bound hG _))

end filtered_polynomial_evaluation

open filtered_polynomial_evaluation in
theorem implication_chain_step_five : lifted_growth_finrank := by
  intro euler G G' hG quot option_eval_helper scaled_polynomial S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_card_bound_3 : card (S.independent_pair_structure lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ sum_map_id_inl_injective).trans hn
  have hsize : card (S.independent_pair_structure lead ⊕ S.ν) + card (extended_variable_index S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (extended_variable_index S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [extended_variable_index, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on : ∀ i, bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (rho_polynomial_image lead i) := fun i => by
    have h0 := general_degree_bound (hρ i) hn
    have h1 := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (specialized_aeval lead) h0
      (degree_bound_filtered_polynomial_evaluation lead)
    exact poly_degree_monotone_algebraic_independence_bounding h1 (by nlinarith)
  have hentry : ∀ k, bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (rational_function_polynomial lead x k) ∧
      bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (denominator_poly_filtered_polynomial_evaluation lead x k) := fun k => by
    have hc : bounded_height_number_field_conditions 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ) := height_C_polynomial_l1_norm_height (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      exact ⟨poly_degree_monotone_algebraic_independence_bounding hc (by omega), poly_degree_monotone_algebraic_independence_bounding (height_C_polynomial_l1_norm_height (c := 1) (by norm_num)) (by omega)⟩
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      have hm := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (degree_bound_filtered_polynomial_evaluation lead k.2.1)
      have ha := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (degree_bound_filtered_polynomial_evaluation lead k.1) hm
      exact ⟨poly_degree_monotone_algebraic_independence_bounding ha (by omega), poly_degree_monotone_algebraic_independence_bounding (degree_bound_filtered_polynomial_evaluation lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, intertwining_structured_decomposition_partition_3⟩ := option_eval_helper S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.independent_pair_structure lead) S.ν (extended_variable_index S) (rho_polynomial_image lead) (rational_function_polynomial lead x) (denominator_poly_filtered_polynomial_evaluation lead x)
      hsize h_diff_on hentry F (x ∘ sum_map_id_inl lead) (fun s m => v s.1 (sum_map_id_inl lead m)) (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v)
      (reindexed_system_satisfies hyp hnx) (denominator_nonzero_and_product hnx) (derivative_sum_identity_filtered_polynomial_evaluation hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (growth_function_product_sum_bound hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := scaled_polynomial S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (polynomial_power_inequality_witt_vector_valuation_filtration_3 hG n), fun α => (hs.2.2 α).trans (polynomial_power_inequality_witt_vector_valuation_filtration_3 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) ha hb
    have heq : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v)) (fun I s => rational_function_evaluation_filtered_polynomial_evaluation x (I s))
        (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) =
        height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, log_height_by_label S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ sum_map_id_inl lead) l) ≤ n * ∑ b, log_height_by_label S.β x b := by
      calc _ ≤ ∑ _l : S.independent_pair_structure lead ⊕ S.ν, ∑ b, log_height_by_label S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_bound_filtered_polynomial_evaluation euler hl hyp hnx _
        _ = card (S.independent_pair_structure lead ⊕ S.ν) * ∑ b, log_height_by_label S.β x b := by simp
        _ ≤ n * ∑ b, log_height_by_label S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_bound_3) hT
    have fraction_surj : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, log_height_by_label S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, log_height_by_label S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast k_log_bound_by_lift hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have h_min_spec : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have supported_by_k := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h_log_height_bound_17 := mul_le_mul_of_nonneg_left hd h_min_spec
    simp only [System.rhs]
    nlinarith

end bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain

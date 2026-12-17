module

public import Proofs.masking_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → p_adic_condition}
  {c : J → Option (Bool × Fin τ) → F}

def permutation_coding_structure.matrix_entrywise_analytic_analytic_matrix_implicit_function (C : permutation_coding_structure π) (α : J × bounded_by_s_class (Bool ⊕ R) → F) (r : J × Bool) (μ : indexed_product_type (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    lift_equiv (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def permutation_coding_structure.weighted_sum_over_mu (C : permutation_coding_structure π) (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → p_adic_condition)
    (α : J × bounded_by_s_class (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : p_adic_condition :=
  ∑ μ, (lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α r μ) * if C.swap_pair r = r then 1 else lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α (C.swap_pair r) μ)) *
    C.scaled_y0 A X r μ
def score_function (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × bounded_by_s_class (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_factorization_masking_complexity_framework (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π)
    (α : J × bounded_by_s_class (Bool ⊕ R) → F) (x) :
    ∑ y, lift_equiv (∀ j, y (j, .inl (.inl true)) = α j) * (multivariate_eval e₁ e₂ e₃ A c x y * e7_structure y) =
      lift_equiv (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.structure_lt_m, C.weighted_sum_over_mu A α (matrix_update_algebra_hom x v) r := by
  refine (sum_product_expansion_main e₁ e₂ e₃ hk h2 h C x fun y => lift_equiv (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.structure_lt_m → indexed_product_type (Bool ⊕ R) w → F,
      (lift_equiv (∀ j, C.fiber_set_bounded_dependence_structure e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : p_adic_condition) =
        lift_equiv (∀ j b, c j none = α (j, .inl b)) * lift_equiv (∀ p, C.matrix_entrywise_analytic_analytic_matrix_implicit_function α p (μ (C.rep p))) := fun μ => by
    rw [prop_to_field_indicator_mul]
    exact prop_to_field_indicator_iff (by
      simp only [permutation_coding_structure.matrix_entrywise_analytic_analytic_matrix_implicit_function, permutation_coding_structure.fiber_set_bounded_dependence_structure, Prod.forall, Sum.forall, eval_bool_inl_true_gives_c, inl_true_eval e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.structure_lt_m → indexed_product_type (Bool ⊕ R) w → F, (lift_equiv (∀ p, C.matrix_entrywise_analytic_analytic_matrix_implicit_function α p (μ (C.rep p))) : p_adic_condition) =
      ∏ r : C.structure_lt_m, (lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α r (μ r)) *
        if C.swap_pair r = r then 1 else lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α (C.swap_pair r) (μ r))) :=
    fun μ => by
      rw [← indicator_prod_eq_forall, prod_pair C.involution_properties_combined]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.rep_invariant_under_involution, C.rep_is_section_of_quotient]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, permutation_coding_structure.weighted_sum_over_mu]
  refine congrArg (lift_equiv (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sum_prod_distrib_finite fun (r : C.structure_lt_m) μ => lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α r μ) *
    ((if C.swap_pair r = r then 1 else lift_equiv (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α (C.swap_pair r) μ)) * C.scaled_y0 A (matrix_update_algebra_hom x v) r μ)

lemma constraint_none_equals_one (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) {r : J × Bool} (n : C.swap_pair r ≠ r) (b : Bool) :
    c (cond b (C.swap_pair r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.involution_fixed_point_characterization r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, permutation_coding_structure.swap_pair, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × bounded_by_s_class (Bool ⊕ R) → F}
  {r : J × Bool}

lemma uniform_sign_dominance (C : permutation_coding_structure π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.swap_pair r) q) = t) :
    involutive_structure sd 0 fun z => C.weighted_sum_over_mu A α (fun p q => z (vr p q)) r := by
  refine involutive_structure.unit_avoidance_subset t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.swap_pair r) q) = z' (vr (C.swap_pair r) q) := fun q => H _ (h1 q)
  simp only [permutation_coding_structure.weighted_sum_over_mu, permutation_coding_structure.scaled_y0, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma fixed_point_score_bound (h_gamma_nonneg : 0 ≤ γ) (C : permutation_coding_structure π) (n : C.swap_pair r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    involutive_structure sd (score_function c (card L) w γ α r) fun z => C.weighted_sum_over_mu A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.involution_fixed_point_characterization r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have boolean_component_weight : ∀ z : Λ → F, C.weighted_sum_over_mu A α (fun p q => z (vr p q)) r =
        lift_equiv (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [permutation_coding_structure.weighted_sum_over_mu, permutation_coding_structure.scaled_y0, permutation_coding_structure.matrix_entrywise_analytic_analytic_matrix_implicit_function, n, hs, ha, ← prop_to_field_indicator_mul]
    have w_is_grade_zero : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have w_of_EE_identity : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((involutive_structure.height_prod_le fun i => involutive_structure.delta_object (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [boolean_component_weight, ← indicator_prod_eq_forall]
    by_cases hc : c r.1 none = 1 <;> simp [score_function, w_is_grade_zero, w_of_EE_identity, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine involutive_structure.integrable_zero_2.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [negative_eq_zero (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma nonfixed_pair_score_bound (h : masking_structure D i p γ A) (hc : permutation_encoding_structure c π) (C : permutation_coding_structure π) (n : C.swap_pair r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.swap_pair r) r) q) = q.1) :
    involutive_structure sd (score_function c (card L) w γ α r + score_function c (card L) w γ α (C.swap_pair r))
      fun z => C.weighted_sum_over_mu A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.involution_fixed_point_characterization r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, q_bracket_bound⟩ := hQ
    have h_key_result_3 : ∀ μ : indexed_product_type (Bool ⊕ R) w → F,
        (C.matrix_entrywise_analytic_analytic_matrix_implicit_function α r μ ∧ C.matrix_entrywise_analytic_analytic_matrix_implicit_function α (C.swap_pair r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [permutation_coding_structure.matrix_entrywise_analytic_analytic_matrix_implicit_function, permutation_coding_structure.swap_pair, n', n'', ne_eq, not_false_eq_true, prop_to_field_indicator_true, one_mul, q0, q_bracket_bound,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have complex_sign_to_zmod2 : ∀ X : J × Bool → Bool × L → F, C.weighted_sum_over_mu A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.swap_pair r) r))) := fun X => by
      simp only [permutation_coding_structure.weighted_sum_over_mu, permutation_coding_structure.scaled_y0, n, ↓reduceIte, prop_to_field_indicator_mul, h_key_result_3]
      rw [sum_split_sum_type_circuit_complexity_encoding_2]
      simp only [Sum.elim_inl, ← mul_sum]
      exact indicator_delta_right _ _
    have c0 : c r.1 none = 1 := constraint_none_equals_one hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := constraint_none_equals_one hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).project_all (h_mem := sd) (fun q => vr (cond q.1 (C.swap_pair r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => complex_sign_to_zmod2 fun p q => z (vr p q)
    simp [score_function, permutation_coding_structure.swap_pair, c0, c1, q0, q_bracket_bound, wo, boolean_component_weight]
    ring
  · refine involutive_structure.integrable_zero_2.congr fun z => ?_
    simp only [permutation_coding_structure.weighted_sum_over_mu, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [prop_to_field_indicator_mul, negative_eq_zero, zero_mul]
    rintro ⟨h1, h2⟩
    have g_at_base : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', permutation_coding_structure.swap_pair] using (h2 o).symm
    have idempotent_commutes_with_a : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => g_at_base (some j)
    exact hQ ⟨fun o => (g_at_base o).trans (by rw [idempotent_commutes_with_a]), fun o => (g1 o).trans (by rw [idempotent_commutes_with_a])⟩
end

lemma global_score_bound (hk : card J ≤ 2 ^ k) (h_gamma_nonneg : 0 ≤ γ) (h : masking_structure D i p γ A) (hc : permutation_encoding_structure c π)
    (C : permutation_coding_structure π) (α : J × bounded_by_s_class (Bool ⊕ R) → F) (s : Bool) :
    involutive_structure (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, score_function c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.structure_lt_m, C.weighted_sum_over_mu A α (matrix_update_algebra_hom x v) r := by
  obtain ⟨vr, coord_i_le_k_sq⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have theorem_aux : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [coord_i_le_k_sq]
    cases b <;> cases t <;> cases s <;> simp
  have fiber_card_bound : ∀ x v, matrix_update_algebra_hom x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [matrix_update_algebra_hom, coord_i_le_k_sq]; split_ifs <;> rfl
  have hb : ∀ r : C.structure_lt_m, involutive_structure (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then score_function c (card L) w γ α r +
        (if C.swap_pair r = r then 0 else score_function c (card L) w γ α (C.swap_pair r)) else 0)
      fun z => C.weighted_sum_over_mu A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.swap_pair r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact fixed_point_score_bound h_gamma_nonneg C n fun q => by rw [theorem_aux, if_pos ht]
      · rw [if_neg ht]
        exact uniform_sign_dominance C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [theorem_aux, if_neg ht]) fun q => by rw [n, theorem_aux, if_neg ht]
    · have a0 : c r.1.1 none = 1 := constraint_none_equals_one hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := constraint_none_equals_one hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine nonfixed_pair_score_bound h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [theorem_aux, permutation_coding_structure.swap_pair, a0, a1]
      · rw [if_neg ht]
        exact uniform_sign_dominance C (t := r.1.2) (fun q => by simp [theorem_aux, ht, a0])
          fun q => by simp [theorem_aux, permutation_coding_structure.swap_pair, ht, a1]
  refine ((involutive_structure.height_sum_le_bounded_arithmetic_instances_3 (fun q : J × L => decide (c q.1 none = 1) && !s) (involutive_structure.height_prod_le hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [fiber_card_bound]
  have hsum : ∑ j, score_function c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then score_function c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.involution_properties_combined]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.swap_pair r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.swap_pair r = r <;> simp [ht, n, hm]

theorem main_weighted_sum_bound (hk : card J ≤ 2 ^ k) (h_gamma_nonneg : 0 ≤ γ) (h : masking_structure D i p γ A) (hc : permutation_encoding_structure c π)
    (α : J × bounded_by_s_class (Bool ⊕ R) → F) :
    involutive_structure (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, lift_equiv (∀ j, y (j, .inl (.inl true)) = α j) * (multivariate_eval e₁ e₂ e₃ A c x y * e7_structure y) := by
  obtain ⟨C⟩ := perm_witness_nonempty π
  refine involutive_structure.congr ?_ fun x => sum_factorization_masking_complexity_framework e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [positive_eq_one hl, one_mul]
    have finsupp_of_tuple : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have w_of_WEx_identity : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [finsupp_of_tuple, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have W_cubed_zero : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [finsupp_of_tuple, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, score_function c (card L) w γ α (j, false) + ∑ j, score_function c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [finsupp_of_tuple (c · none), w_of_WEx_identity, W_cubed_zero, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [score_function]; ring
    have := mul_nonneg h_gamma_nonneg (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, score_function c (card L) w γ α (j, false) ≤ ∑ j, score_function c (card L) w γ α (j, true)
    · exact (global_score_bound hk h_gamma_nonneg h hc C α false).mono (by linarith)
    · exact (global_score_bound hk h_gamma_nonneg h hc C α true).mono (by linarith)
  · simp only [negative_eq_zero hl, zero_mul]
    exact involutive_structure.integrable_zero_2
end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds

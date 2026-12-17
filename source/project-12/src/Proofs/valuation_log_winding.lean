import Proofs.lex_valuation_decomposition

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph


theorem valuation_of_base_field_element_is_one_valuation_approximation_graph {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine both_opaque_functions_zero_implies_one ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem valuation_of_shifted_element_valuation_approximation_graph {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : valuation_family_structure D z c) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      valuation_int_part (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨intertwining_structured_decomposition_partition_3, h1⟩ := H.place a ha
  have kernel_nonzero_3 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, valuation_functions_zero_at_zero.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [kernel_nonzero_3, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((sign_characterization_via_opaque_functions kernel_nonzero_3 (intertwining_structured_decomposition_partition_3.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, identity_has_trivial_components.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      valuation_of_base_field_element_is_one_valuation_approximation_graph intertwining_structured_decomposition_partition_3 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, identity_has_trivial_components.2⟩


section s_norm_definitions
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : full_covering_structure l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem valuation_condition_def_valuation_approximation_graph.sc_filter {c σ : K} (h : valuation_condition_def_valuation_approximation_graph c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : good_sequence_properties c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem log_valuation_approximation.mv_to_adjoin (hw : log_valuation_approximation A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (sum_three_permuted_u_equals_one : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (boolean_component_weight : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → good_sequence_properties (A.c j) a τ ∧ log_cubed_bound ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    log_cubed_bound (w g) = x + n * Real.log ‖ρ‖ ∧ valuation_int_part (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at boolean_component_weight
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = log_cubed_bound (w g) - valuation_int_part (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (sum_three_permuted_u_equals_one.trans t1.1) t2
      have height_2_decomposition := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at height_2_decomposition
      rw [← (boolean_component_weight τ t1.1 t2).2, hs τ (boolean_component_weight τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := dense_norms_in_padic_algcl p _ _ (lt_max_of_lt_left sum_three_permuted_u_equals_one) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left sum_three_permuted_u_equals_one).trans t1
    obtain ⟨τ', bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩ := dense_norms_in_padic_algcl p _ _ t0 t2
    have product_le_c_m_sq_both_le_m := key τ t1 t2
    have product_le_c_m_sq_one_le_cm := key τ' (t1.trans bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t
    have height_2_forces_zero := Real.log_lt_log t0 bound_on_bind_one_pow_lie_lattice_entry_bounds
    have : (valuation_int_part (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 height_2_forces_zero).ne' (by linarith)
    exact ⟨by rw [this] at product_le_c_m_sq_both_le_m; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at boolean_component_weight
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = log_cubed_bound (w g) - valuation_int_part (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have height_2_decomposition := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at height_2_decomposition
      rw [← (boolean_component_weight τ t1 t2.1).2, hs τ (boolean_component_weight τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := dense_norms_in_padic_algcl p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩ := dense_norms_in_padic_algcl p _ _ p0 t1
    have product_le_c_m_sq_both_le_m := key τ t1 t2
    have product_le_c_m_sq_one_le_cm := key τ' bound_on_bind_one_pow_lie_lattice_entry_bounds (norm_of_four_lt_t.trans t2)
    have height_2_forces_zero := Real.log_lt_log (p0.trans bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t
    have : (valuation_int_part (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 height_2_forces_zero).ne' (by linarith)
    exact ⟨by rw [this] at product_le_c_m_sq_both_le_m; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end s_norm_definitions

theorem row_update_pair (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section locally_constant_on_gaps
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem H_sq_root (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have sum_three_permuted_u_equals_one : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (sum_three_permuted_u_equals_one hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨sum_three_permuted_u_equals_one hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem interval_index_set {R : Set K} (hR : R.Finite) {residual_vector : ℝ} (h : 0 < residual_vector) : ∃ y > 0, y ≤ residual_vector ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨residual_vector, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases sum_three_permuted_u_equals_one : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (sum_three_permuted_u_equals_one ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 sum_three_permuted_u_equals_one), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def divisibility_constraints_full {z : F} {c : K} (H : extended_valuation_family l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → stabilized_up_to_n c a → valuation_int_part (H.u a g) = q.2) ∧ ∀ τ, good_sequence_properties c a τ → x < ‖τ‖ → ‖τ‖ < y →
      log_cubed_bound (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem power_2 {z : F} {c : K} (H : extended_valuation_family l D z c) {a ρ : K} (h : good_sequence_properties c a ρ) (g : F) (hg : g ≠ 0) : divisibility_constraints_full H a g := by
  have m1 : ∀ t : K, t ≠ 0 → divisibility_constraints_full H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have max_val_second_pair : ∀ α : K, divisibility_constraints_full H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [derivation_valuation_shift_formula H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(valuation_of_shifted_element_valuation_approximation_graph H.tovaluation_family_structure hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [derivation_valuation_shift_formula H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have galois_division_valuation : ∀ x y, x ≠ 0 → y ≠ 0 → divisibility_constraints_full H a x → divisibility_constraints_full H a y → divisibility_constraints_full H a (x * y) := by
    rintro f g pair_zero_eq_encode_decode_state permuted_u_nonzero ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 g23_has_valuation_one, mul_ne_zero a2 product_le_exponential, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ pair_zero_eq_encode_decode_state) (valuation_nonzero_on_nonzero _ permuted_u_nonzero)).2, a3 e hi, card_le_two_pow_threshold e hi]
    · rw [map_mul, (components_additive_under_multiplication (valuation_nonzero_on_nonzero _ pair_zero_eq_encode_decode_state) (valuation_nonzero_on_nonzero _ permuted_u_nonzero)).1, a_le_t_minus_invR_times_J_with_Q τ s t t', complex_expression_le_bound τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 product_le_exponential)]
      push_cast; ring
  have transfer_integral_closure : ∀ x, x ≠ 0 → divisibility_constraints_full H a x → divisibility_constraints_full H a x⁻¹ := by
    rintro f pair_zero_eq_encode_decode_state ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(valuation_inverse_negates _ pair_zero_eq_encode_decode_state).2, a3 e hi]
    · rw [(valuation_inverse_negates _ pair_zero_eq_encode_decode_state).1, a_le_t_minus_invR_times_J_with_Q τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ divisibility_constraints_full H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (z_minus_embedding_nonzero H h α) ih.1, galois_division_valuation _ _ (z_minus_embedding_nonzero H h α) ih.1 (max_val_second_pair α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → divisibility_constraints_full H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_factorization_alg_closed]
    exact galois_division_valuation _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have implication_chain_2 : divisibility_constraints_full H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [valuation_near_one_implies_unit_valuation _ (h1 a τ s), identity_has_trivial_components.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := valuation_of_base_field_element_is_one_valuation_approximation_graph (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, identity_has_trivial_components.2]
  have := galois_division_valuation _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (galois_division_valuation _ _ hx hP implication_chain_2 (mp P hP)) (transfer_integral_closure _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem finite_exceptional_set_for_valuation_comparison (A : full_covering_structure l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', valuation_condition_def_valuation_approximation_graph (A.c j) a σ false → log_valuation_approximation A j a σ false w' → (∀ ρ w, valuation_condition_def_valuation_approximation_graph (A.c j) a ρ true → log_valuation_approximation A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → canonical_submodule_pair T w w') ∧
    (stabilized_up_to_n (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.valuation_admissibility_condition T (j, a) w') := by
  by_cases ha : stabilized_up_to_n (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨product_triple_homomorphism, q_bracket_bound, pm_identity⟩ := dense_norms_in_padic_algcl p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at q_bracket_bound
  choose! R S hR hS hP using power_2 (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans q_bracket_bound.2), pm_identity, lt_max_of_lt_right q_bracket_bound.1⟩
  choose alg_closed_sqrt monic_root_height_bound using H_sq_root (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ alg_closed_sqrt '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have sum_three_permuted_u_equals_one : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have argmin_second_pair := Real.log_lt_log sum_three_permuted_u_equals_one hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 argmin_second_pair, fun g hg => ?_⟩
    by_cases permuted_u_nonzero : g = 0
    · simp [permuted_u_nonzero, valuation_functions_zero_at_zero.1, valuation_functions_zero_at_zero.2]
    obtain ⟨q, a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := hP g permuted_u_nonzero ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, permuted_u_nonzero⟩ (Or.inl h))
    have boolean_component_weight : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → good_sequence_properties (A.c j) a τ ∧ log_cubed_bound ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.sc_filter t (t'.trans_le s1), a_le_t_minus_invR_times_J_with_Q τ (d'.sc_filter t (t'.trans_le s1)) t t'⟩
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := s'.mv_to_adjoin d'.2.1 permuted_u_nonzero s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.mv_to_adjoin d.2.1 permuted_u_nonzero sum_three_permuted_u_equals_one hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at product_le_exponential
    rw [if_neg Bool.false_ne_true] at c2
    rw [order_characterization_via_components (valuation_nonzero_on_nonzero _ permuted_u_nonzero) one_ne_zero, order_characterization_via_components (valuation_nonzero_on_nonzero _ permuted_u_nonzero) one_ne_zero, g23_has_valuation_one, product_le_exponential, c1, c2, identity_has_trivial_components.1, identity_has_trivial_components.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, row_update_pair _ argmin_second_pair fun n0 => ⟨_, (monic_root_height_bound q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, permuted_u_nonzero⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (monic_root_height_bound q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases permuted_u_nonzero : g = 0
  · refine ⟨by simp [permuted_u_nonzero], by simp [permuted_u_nonzero], fun t t0 h => ?_⟩
    rw [permuted_u_nonzero, zero_sub, Valuation.map_neg, valuation_of_base_field_element_is_one_valuation_approximation_graph pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → good_sequence_properties (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have reindex_multiset_element : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, good_sequence_properties (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      log_cubed_bound ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → log_cubed_bound (w' f) = x + n * Real.log ‖σ‖ ∧ valuation_int_part (w' f) = n :=
    fun f x n pair_zero_eq_encode_decode_state hf => s.mv_to_adjoin d.2.1 pair_zero_eq_encode_decode_state (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hP g permuted_u_nonzero 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, permuted_u_nonzero⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := reindex_multiset_element g _ _ permuted_u_nonzero a_le_t_minus_invR_times_J_with_Q
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [sign_characterization_via_opaque_functions (valuation_nonzero_on_nonzero _ permuted_u_nonzero) (pl.1 g), a3 rfl hi]
    rw [order_characterization_via_components (valuation_nonzero_on_nonzero _ permuted_u_nonzero) one_ne_zero, c1, c2, identity_has_trivial_components.1, identity_has_trivial_components.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := monic_root_height_bound q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, permuted_u_nonzero⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := valuation_of_base_field_element_is_one_valuation_approximation_graph pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, identity_has_trivial_components.2]
  have pair_zero_eq_encode_decode_state : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, residual_vector, parameter_y_at_least_one, y2⟩ := interval_index_set ((hR _ pair_zero_eq_encode_decode_state).union ((hS _ pair_zero_eq_encode_decode_state).image alg_closed_sqrt)) s0
  obtain ⟨q', g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := hP _ pair_zero_eq_encode_decode_state 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← card_le_two_pow_threshold rfl hi]
    exact lt_of_le_of_ne ((sign_characterization_via_opaque_functions (valuation_nonzero_on_nonzero _ pair_zero_eq_encode_decode_state) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (both_opaque_functions_zero_implies_one (valuation_nonzero_on_nonzero _ pair_zero_eq_encode_decode_state) (pl.1 _) e.symm)
  obtain ⟨τ, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := dense_norms_in_padic_algcl p _ _ (half_pos residual_vector) (half_lt_self residual_vector)
  have norm_of_four_lt_t := (half_pos residual_vector).trans t2
  have height_decrease_and_nor_bound_conclusion := ad τ norm_of_four_lt_t (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_le parameter_y_at_least_one)
  obtain ⟨e0, e⟩ := monic_root_height_bound q' product_le_exponential n1.ne'
  have l1 := Real.log_lt_log norm_of_four_lt_t (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_le (y2 _ (Or.inr ⟨q', g23_has_valuation_one, rfl⟩) e0))
  have norm_of_two_eq_half : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := valuation_near_one_implies_unit_valuation _ (by
    rw [← map_one ((A.H j).v a τ), valuation_order_via _ pair_zero_eq_encode_decode_state one_ne_zero, map_one, identity_has_trivial_components.1, complex_expression_le_bound τ height_decrease_and_nor_bound_conclusion norm_of_four_lt_t bound_on_bind_one_pow_lie_lattice_entry_bounds]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (valuation_nonzero_on_nonzero _ t1)] at v1
  have x1 := a_le_t_minus_invR_times_J_with_Q τ height_decrease_and_nor_bound_conclusion norm_of_four_lt_t (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_le parameter_y_at_least_one)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := reindex_multiset_element (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [gamma_decomposition_from_lex_pair _ (valuation_nonzero_on_nonzero w' permuted_u_nonzero), gamma_decomposition_from_lex_pair _ (valuation_nonzero_on_nonzero w' t1), c1, c2, d1, d2, n0, x1]
  simp
end locally_constant_on_gaps

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework

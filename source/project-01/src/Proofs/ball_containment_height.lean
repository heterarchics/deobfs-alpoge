import Proofs.polynomial_vanishing_height
import Proofs.derivation_height_bounds_3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.B.automorphic_torus_weight
open MvPolynomial Module reduction_valuation_roth E291425 bounded_height_framework_2.V.primcodable_structure Height NumberField
open bounded_height_framework_2.V (pointed_stalk_hom)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem tower_monotonicity_hilbert_irreducibility_nullstellensatz {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := T_monotone_in_both_args (tower_le_monotone h) e le_rfl
theorem lower_bound_on_T (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := sq_le_two_pow_approximation_growth_bounds (shifted_iterate_satisfies_predicate 0 g)
attribute [local irreducible] T
theorem monotone_in_degree_log_derivative_valuation_pairs_2 (a : bounded_height_number_field_conditions g P) (h : g ≤ g') : bounded_height_number_field_conditions g' P := (trace_ball σ σ g g' P P).1 h a
theorem height_of_variable_algebraic_adjoin_dependence (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (trace_ball σ σ 0 0 0 0).2.2.1 i
theorem box_power : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := (trace_ball σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem add_log_derivative_valuation_pairs_2 (a : bounded_height_number_field_conditions g P) (b : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P + Q) := (trace_ball σ σ g g P Q).2.2.2.2.2.1 a b
theorem height_of_mul (a : bounded_height_number_field_conditions g P) (b : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := (trace_ball σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem pderiv_log_derivative_valuation_pairs (a : bounded_height_number_field_conditions g P) (i : σ) : bounded_height_number_field_conditions (2 * g) (pderiv i P) := (trace_ball σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem rename_log_derivative_valuation_pairs (a : bounded_height_number_field_conditions g P) (e : σ → τ) : bounded_height_number_field_conditions g (rename e P) := (trace_ball σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : pointed_stalk_hom L F}
theorem monotone_in_degree_log_derivative_valuation_pairs_3 (a : bounded_rational_expression g w x) (h : g ≤ g') : bounded_rational_expression g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, monotone_in_degree_log_derivative_valuation_pairs_2 a h, monotone_in_degree_log_derivative_valuation_pairs_2 b h, e⟩
theorem aeval_rename_2 (a : bounded_height_number_field_conditions g P) (e : σ → τ) : bounded_rational_expression g w (aeval (w ∘ e) P) := ⟨_, 1, rename_log_derivative_valuation_pairs a e, box_power, by simp, by simp [aeval_rename]⟩
theorem field_extension_valuation_closure : bounded_rational_expression g w 1 := ⟨1, 1, box_power, box_power, by simp, by simp⟩
theorem computable_mul_computable_function_closure_2_3 : bounded_rational_expression g w x → bounded_rational_expression g' w y → bounded_rational_expression (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, height_of_mul a a', height_of_mul b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem computable_inv_computable_function_closure_2 (h : bounded_rational_expression g w x) : bounded_rational_expression g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem neg_log_derivative_valuation_pairs : bounded_rational_expression g w x → bounded_rational_expression g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (trace_ball τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem computable_add_computable_function_closure_2_3 : bounded_rational_expression g w x → bounded_rational_expression g' w y → bounded_rational_expression (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, add_log_derivative_valuation_pairs_2 (height_of_mul a b') (height_of_mul b a'), monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_mul b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem computable_list_prod_computable_function_closure_5 {f : σ → L} (h : ∀ i, bounded_rational_expression g w (f i)) (s : Finset σ) : bounded_rational_expression (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact field_extension_valuation_closure
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact computable_mul_computable_function_closure_2_3 ih (h i)
theorem computable_pow_computable_function_closure_2_3 (h : bounded_rational_expression g w x) (n : ℕ) : bounded_rational_expression (n * g) w (x ^ n) := by simpa using computable_list_prod_computable_function_closure_5 (fun _ => h) (Finset.range n)
theorem computable_list_sum_computable_function_closure_2 {f : σ → L} (h : ∀ i, bounded_rational_expression g w (f i)) (s : Finset σ) : bounded_rational_expression (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (trace_ball τ τ _ 0 0 0).2.1, box_power, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact computable_add_computable_function_closure_2_3 ih (h i)
theorem det_of_bounded_matrix_is_bounded [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, bounded_rational_expression g w (A i j)) :
    bounded_rational_expression ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine computable_list_sum_computable_function_closure_2 (fun s => ?_) _
  have := computable_list_prod_computable_function_closure_5 (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact neg_log_derivative_valuation_pairs this]
theorem rule_pair_list [Fintype σ] (h : bounded_degree_polynomial_cardinality) : ({H : MvPolynomial σ ℤ | bounded_height_number_field_conditions g H} ×ˢ {H : MvPolynomial σ ℤ | bounded_height_number_field_conditions g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem encard_le_implies_fintype_card_le {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def multiplicative_submultiplicative (z : pointed_stalk_hom L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem card_product_bound_T (h : x ∈ z.A) : multiplicative_submultiplicative z x (z.val x) := ⟨⟨x, h⟩, rfl, (height_chain_conjectures.transcendence_prop_statement.val_equals_phi z ⟨x, h⟩).symm⟩
namespace multiplicative_submultiplicative
theorem val : multiplicative_submultiplicative z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact height_chain_conjectures.transcendence_prop_statement.val_equals_phi z a
theorem zero_2 : multiplicative_submultiplicative z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : multiplicative_submultiplicative z x c → multiplicative_submultiplicative z y d → multiplicative_submultiplicative z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem sub_2 : multiplicative_submultiplicative z x c → multiplicative_submultiplicative z y d → multiplicative_submultiplicative z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : multiplicative_submultiplicative z x c → multiplicative_submultiplicative z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem inv_2 (h : multiplicative_submultiplicative z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ multiplicative_submultiplicative z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := height_chain_conjectures.transcendence_prop_statement.mem_and_inv_mem_implies_reduction_nonzero z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, multiplicative_submultiplicative z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : multiplicative_submultiplicative z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ height_chain_conjectures.transcendence_prop_statement.ring_hom_commutes_with_aeval_witt_vector_pair_constructions z.A.subtype a P, _root_.funext f ▸ height_chain_conjectures.transcendence_prop_statement.ring_hom_commutes_with_aeval_witt_vector_pair_constructions z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, multiplicative_submultiplicative z (A i j) (B i j)) : multiplicative_submultiplicative z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end multiplicative_submultiplicative
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem f_eq_f_natAbs (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem product_powers (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem const_nat_is_pred [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← f_eq_f_natAbs, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : bounded_height_number_field_conditions g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem infinite_place_nat_eq_id (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem sum_places_log_bound {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (finite_nonunit_places h).toFinset, mapped_generator w ≤ finrank ℚ F * Real.log N := by
  have e := product_formula_logs_reduction_valuation_roth h
  rw [finsum_eq_sum_of_support_subset (s := (finite_nonunit_places h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [infinite_place_nat_eq_id] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((finite_place_distinguished_prime w).2 N).1 ((finite_place_bounded_by_one_reduction_valuation_roth w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (finite_place_bounded_by_one_reduction_valuation_roth w m)
include b e n
theorem galois_sum_norm_bound (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have theta_nonvanishing_bound : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (const_nat_is_pred v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((f_eq_f_natAbs v.1 _).trans (infinite_place_nat_eq_id v _)).le (product_powers v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from infinite_place_nat_eq_id v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ theta_nonvanishing_bound, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem finite_place_lower_bound_log_derivative_valuation_pairs (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((const_nat_is_pred v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((f_eq_f_natAbs v.1 _).trans_le (finite_place_bounded_by_one_reduction_valuation_roth v _))).trans_lt
      (product_powers v.1 h (finite_place_bounded_by_one_reduction_valuation_roth v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (finite_place_bounded_by_one_reduction_valuation_roth v m)

omit b e n in
theorem conjecture_torsion_bound_via_field_extension (al : master_axioms) (cd : bounded_degree_polynomial_cardinality) (main_bounded_result : zero_set_volume_bound) : conjecture_torsion_bound := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C fg_implies_finite_span m_theorem rel_iff_char_equiv a0 g_at_base hermitian_bilinear_form_pure q_form_on_scaled_imaginary_element loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (lower_bound_on_T g)
  generalize hs : r * g + g + (g + g) = s at s0
  have log2_color_count : g ≤ s := by omega
  have mem : ∀ {x}, bounded_rational_expression s w x → x ∈ z.A := fun h => rel_iff_char_equiv _ (monotone_in_degree_log_derivative_valuation_pairs_3 h (T_monotone_in_both_args ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : bounded_rational_expression g w x) n => (card_product_bound_T (mem (monotone_in_degree_log_derivative_valuation_pairs_3 h log2_color_count))).inv_2 n (mem (computable_inv_computable_function_closure_2 (monotone_in_degree_log_derivative_valuation_pairs_3 h log2_color_count)))
  have q0 := hermitian_bilinear_form_pure g₀ (.inl rfl)
  have field_extension_valuation_closure := fun i => hermitian_bilinear_form_pure _ (.inr (.inl ⟨i, rfl⟩))
  have existence_of_t_and_pi := fun i => hermitian_bilinear_form_pure _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), bounded_height_number_field_conditions (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := encard_le_implies_fintype_card_le (S := {x | bounded_rational_expression s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (rule_pair_list (g := s) cd)))
    have nat_index_eq : T 8 (s + card κ) ≤ T 10 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz (le_trans (by have := fg_implies_finite_span.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, bounded_rational_expression s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, real_inequality_convexity⟩ := main_bounded_result L τ {x | bounded_rational_expression s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨fg_implies_finite_span.1, T_inequality_via_sum_indices 2 10
        ((Le.le_of_le_R (T_lower_bound_via_x 10 (by have := fg_implies_finite_span.2.1; omega))).add (((Le.le_of_le_R nat_index_eq).mul (Le.le_of_le_R nat_index_eq)).Le_antitone c)), fun l =>
        (al L τ κ s y w l ⟨fg_implies_finite_span.1, fg_implies_finite_span.2.1.trans log2_color_count, fun l => (fg_implies_finite_span.2.2 l).imp fun _ h => ⟨h.1, monotone_in_degree_log_derivative_valuation_pairs_2 h.2.1 log2_color_count, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, monotone_in_degree_log_derivative_valuation_pairs_2 h.2.1 (T_monotone_in_both_args ((shifted_iterate_monotone le_rfl (Nat.le_add_right _ _)).trans nat_index_eq)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (monotone_in_degree_log_derivative_valuation_pairs_2 r1 (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl)) (multiplicative_submultiplicative.zero_2 (z := z) (by
        rw [← r2]; exact multiplicative_submultiplicative.ev (fun l => card_product_bound_T (mem l.2.1)) R)) real_inequality_convexity
      exact m.not_gt l.2.2
    obtain ⟨β, u1, primrec_snd_unpair⟩ := loc O o
    obtain ⟨-, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := q_form_on_scaled_imaginary_element β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (monotone_in_degree_log_derivative_valuation_pairs_3 (j_cusp_form_discriminant_decay i).2 log2_color_count) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (j_cusp_form_discriminant_decay i).2 (j_cusp_form_discriminant_decay i).1).2.val]
      exact k _ (computable_inv_computable_function_closure_2 (monotone_in_degree_log_derivative_valuation_pairs_3 (j_cusp_form_discriminant_decay i).2 log2_color_count)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (card_product_bound_T z.A.zero_mem).zero_2, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero g_at_base e)
    have witt_vector_generator_root_height_bounds_3_2 := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans primrec_snd_unpair
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [value_group_of_family, c, Finset.sup_empty, bot_eq_zero, mul_zero] at witt_vector_generator_root_height_bounds_3_2)) fun i => O.valuation (b i)
    have := k _ (hs ▸ computable_mul_computable_function_closure_2_3 (computable_mul_computable_function_closure_2_3 (computable_pow_computable_function_closure_2_3 aeval_ring_hom_transcendence_composite_result r) (existence_of_t_and_pi l)) (computable_mul_computable_function_closure_2_3 (computable_inv_computable_function_closure_2 q0) (computable_inv_computable_function_closure_2 (field_extension_valuation_closure i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact witt_vector_generator_root_height_bounds_3_2)
    rw [((((card_product_bound_T (mem (monotone_in_degree_log_derivative_valuation_pairs_3 aeval_ring_hom_transcendence_composite_result log2_color_count))).pow r).mul (card_product_bound_T (mem (monotone_in_degree_log_derivative_valuation_pairs_3 (existence_of_t_and_pi l) log2_color_count)))).mul ((inv q0 g_at_base).2.mul (inv (field_extension_valuation_closure i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 g_at_base).1 (inv (field_extension_valuation_closure i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have theta_nonvanishing_bound : 0 < N := hN ▸ Nat.factorial_pos _
  have height_bound_implications : (0 : ℝ) < N := Nat.cast_pos.2 theta_nonvanishing_bound
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 theta_nonvanishing_bound.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 height_bound_implications) fun _ _ _ p q s => hN ▸ galois_sum_norm_bound p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ finite_place_lower_bound_log_derivative_valuation_pairs p q s v
  have h0 := fun β => And.intro (inv (q_form_on_scaled_imaginary_element β).2.1 (q_form_on_scaled_imaginary_element β).1).1 fun i => (inv ((q_form_on_scaled_imaginary_element β).2.2 i).2 ((q_form_on_scaled_imaginary_element β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 g_at_base).1 (inv (field_extension_valuation_closure i) e).1⟩
  have m := height_inequality_with_finite_sets a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 height_bound_implications) (sup_weight_positive v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using chowla_number_bound_scales (F' := F) _ _ h0 C fs α β) r 0 N theta_nonvanishing_bound (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ height_bound_implications).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (finite_nonunit_places N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 g_at_base).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ T_inequality_via_sum_indices 5 33
    (((Le.le_of_le_default (j := 3)).add (Le.le_of_le_R (T_lower_bound_via_x 33 m_theorem))).mul (((Le.le_of_le_default (j := 0)).pow (Le.le_of_le_R le_rfl)).le_factorial)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have sum_type_cardinality_bound := mul_le_mul_of_nonneg_left (sum_places_log_bound N2) (Nat.cast_nonneg r)
  have H1_pi_plus_terms_le_exp_T := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self height_bound_implications.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end hilbert_function_degree_bounds.B.automorphic_torus_weight

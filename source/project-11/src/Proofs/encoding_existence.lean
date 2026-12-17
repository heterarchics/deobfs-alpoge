module

public import Proofs.power_bound_arithmetic_lemmas
public import Proofs.augmented_filter_structure

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.valuation_trivial

def encoding_exists {ι κ : Type} (quadruple_with_auxiliary_type : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → nnreal_weighted_index, expressible_by_small_circuit_val s Φ ∧ ∀ x, quadruple_with_auxiliary_type x → ∀ b, Φ (Sum.elim x b) = ite_one_zero (b = g x)

variable {ι κ μ : Type} {quadruple_with_auxiliary_type : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma transcendental_extension_class_valuation_derivation_degree.on (h : transcendental_extension_class_valuation_derivation_degree s a) : encoding_exists quadruple_with_auxiliary_type s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma encoding_exists.le {a' : (ι → F) → κ → F} (h : encoding_exists quadruple_with_auxiliary_type s a) (hs : s ≤ s') (e : ∀ x, quadruple_with_auxiliary_type x → a' x = a x) :
    encoding_exists quadruple_with_auxiliary_type s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, degree_monotone_circuit_complexity_encoding h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma encoding_exists.ext (h : encoding_exists quadruple_with_auxiliary_type s a) {Ψ : (κ ⊕ μ → F) → nnreal_weighted_index} (h' : expressible_by_small_circuit_val s' Ψ)
    (e : ∀ x, quadruple_with_auxiliary_type x → ∀ b, Ψ (Sum.elim (a x) b) = ite_one_zero (b = g x)) :
    encoding_exists quadruple_with_auxiliary_type (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (measurable_precompose h1 (Sum.map id .inl)).mul (measurable_precompose h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, indicator_of_true rfl, one_mul]
    exact prop_to_field_indicator_iff (by simp [funext_iff, ← q])
  · rw [indicator_of_false q, zero_mul, indicator_of_false fun o => q (by rw [o]; rfl)]

lemma encoding_exists.encoding_compose (h : encoding_exists quadruple_with_auxiliary_type s a) {f : (κ → F) → μ → F} (h' : transcendental_extension_class_valuation_derivation_degree s' f) (e : ∀ x, quadruple_with_auxiliary_type x → g x = f (a x)) :
    encoding_exists quadruple_with_auxiliary_type (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma encoding_exists.proj [Fintype κ] [Fintype μ] (h : encoding_exists quadruple_with_auxiliary_type s a) (r : μ → κ) :
    encoding_exists quadruple_with_auxiliary_type (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, measurable_sum_elim ((measurable_precompose h1 (Sum.map .inl id)).mul (agreement_indicator_degree_bound (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .block_to_move _) fun _ => .block_to_move _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_ite_eq_right, Sum.elim_inl, Sum.elim_inr]

lemma encoding_exists.encoding_key_value {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : encoding_exists quadruple_with_auxiliary_type s a)
    (real_inner_product_compatibility : (κ → F) → Q → K → F) (determinant_nat_abs : (κ → F) → D → K → F) (prime_divisor_valuation_one : (κ → F) → D → V → F)
    (lq : ∀ j k, depends_on_single_coord (real_inner_product_compatibility · j k)) (ld : ∀ j k, depends_on_single_coord (determinant_nat_abs · j k)) (lv : ∀ j k, depends_on_single_coord (prime_divisor_valuation_one · j k))
    {key : Z → K → F} (v_le_bound_expr : key.Injective) (val : (ι → F) → Z → V → F) (int_matrix_to_rat_bilinear_form_shift_operator : (ι → F) → Q → Z)
    (level_c_preservation : (ι → F) → D → Z) (e1 : ∀ x, quadruple_with_auxiliary_type x → ∀ j, real_inner_product_compatibility (a x) j = key (int_matrix_to_rat_bilinear_form_shift_operator x j))
    (e2 : ∀ x, quadruple_with_auxiliary_type x → ∀ j, determinant_nat_abs (a x) j = key (level_c_preservation x j) ∧ prime_divisor_valuation_one (a x) j = val x (level_c_preservation x j))
    (eval_rename_sum_inr_eq_aeval_map : ∀ x, quadruple_with_auxiliary_type x → ∀ j, ∃ d, level_c_preservation x d = int_matrix_to_rat_bilinear_form_shift_operator x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (int_matrix_to_rat_bilinear_form_shift_operator x p.1) p.2 := by
  refine h.ext (degree_monotone_circuit_complexity_encoding (tag_value_consistency_decidable_in_bounded_steps (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (real_inner_product_compatibility fun i => y (.inl i)) (determinant_nat_abs fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (prime_divisor_valuation_one fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).multi_poly_index_map _, (ld j k).multi_poly_index_map _])
    (by rintro (j | j) k; exacts [.block_to_move _, (lv j k).multi_poly_index_map _])) ?_) fun x hx b => prop_to_field_indicator_iff ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, v_le_bound_expr.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := eval_rename_sum_inr_eq_aeval_map x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma encoding_exists.encoding_to [Fintype μ] (h : encoding_exists quadruple_with_auxiliary_type s g) (hG : transcendental_extension_class_valuation_derivation_degree s' fun x (_ : Unit) => ite_one_zero (quadruple_with_auxiliary_type x)) :
    transcendental_extension_class_valuation_derivation_degree (1 + (s' + (10 * s + 10 * card μ))) fun x k => ite_one_zero (quadruple_with_auxiliary_type x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : expressible_by_small_circuit_val (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => ite_one_zero ((fun k => y (.inl (.inr k))) = 0) :=
    agreement_indicator_degree_bound (fun _ => .block_to_move _) fun _ => .const _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (transcendental_extension_class_valuation_derivation_degree.use (hG.multi_poly_index_map (R := ι ⊕ μ) .inl)
    (complexity_if_then_else_circuit_complexity_encoding (.block_to_move (.inr ())) (measurable_precompose h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]
  by_cases q : quadruple_with_auxiliary_type fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma transcendental_extension_class_valuation_derivation_degree.threshold_x {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (act · j))
    (left_kernel_of_one_minus_eps : card J < 2 ^ w) : transcendental_extension_class_valuation_derivation_degree (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => ite_one_zero (wt (act x) ≤ n) := by
  have v : ∀ t, depends_on_single_coord fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have hc : ∀ (p : J → Prop) t, fin_function_fin_equiv_combinatorics (inv_fun_decode w (norm_ratio_bound_special p t)) = norm_ratio_bound_special p t := fun p t => encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt left_kernel_of_one_minus_eps)
  have hn : fin_function_fin_equiv_combinatorics (inv_fun_decode w (min n (card J))) = min n (card J) := encode_decode_roundtrip_combinatorics ((min_le_right ..).trans_lt left_kernel_of_one_minus_eps)
  have hw : ∀ x, wt (act x) ≤ n ↔ norm_ratio_bound_special (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [full_count_equals_card, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (indexed_counting_witness (fun j => (ha j).multi_poly_index_map fun i => .inl (.inl i)) fun t k => v (t, k))
    (circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison w (fun k => v (.last _, k)) (fun k => depends_on_single_coord.const (inv_fun_decode w (min n (card J)) k))
      (depends_on_single_coord.const 1) (depends_on_single_coord.block_to_move (.inl (.inr ()))))) (fun x p => inv_fun_decode w (norm_ratio_bound_special (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, eq_one_iff_prop]
  refine ⟨fun h => ⟨funext fun p => congrFun (encode_injective_combinatorics ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma transcendental_extension_class_valuation_derivation_degree.support_constraint [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    transcendental_extension_class_valuation_derivation_degree (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      ite_one_zero ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let galois_lattice_torsion := fun j : Fin k × Bool => {r // approximation_step_frobenius_approximation_convergence r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (galois_lattice_torsion j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : transcendental_extension_class_valuation_derivation_degree (∑ j, 20 * (card (galois_lattice_torsion j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      ite_one_zero (wt (fun r : galois_lattice_torsion j => x (e r)) ≤ σ) :=
    measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.finite_product_polynomials fun j => measurable_precompose (transcendental_extension_class_valuation_derivation_degree.threshold_x (w := w) σ (act := fun x (r : galois_lattice_torsion j) => x (e r)) (fun _ => .block_to_move _)
      (by have := Fintype.card_subtype_le fun r => approximation_step_frobenius_approximation_convergence r = some (i₀ + j.1, j.2); simp only [galois_lattice_torsion]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_ite_eq_ite_all, funext_iff]
  have h2 := transcendental_extension_class_valuation_derivation_degree.threshold_x (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(depends_on_single_coord.block_to_move _).map fun a => if ∃ r, e r = p then 0 else a, (depends_on_single_coord.block_to_move _).map (· + 1)])
    (by simp; omega)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (transcendental_extension_class_valuation_derivation_degree.use (h1.multi_poly_index_map (R := ι ⊕ Unit) .inl)
    (measurable_precompose h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => prop_to_field_indicator_iff ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => prop_to_field_indicator_iff ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : galois_lattice_torsion j => x (e r)) = complexity_card_filter approximation_step_frobenius_approximation_convergence (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt complexity_card_filter
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have exponential_size_bound : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have product_le_exponential : ∀ p : Prop, (ite_one_zero p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, exponential_size_bound, product_le_exponential, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [complexity_card_filter, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end entropy_decomposition_determinant.circuit_complexity_encoding

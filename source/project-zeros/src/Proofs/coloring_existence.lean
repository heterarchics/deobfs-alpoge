module
public import Proofs.multiround_protocol_shift
import Proofs.hash_family_circuit_complexity
import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace multiround_protocol_coloring

lemma coloring_existence_bound (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def bounded_iff_threshold (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma monotone_multiround_protocol_coloring (a : ℕ) : Monotone (bounded_iff_threshold a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [bounded_iff_threshold]
  | succ l =>
    simp only [bounded_iff_threshold]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma kappa_times_x_le_two_B {a n l : ℕ} (h : bounded_iff_threshold a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [bounded_iff_threshold] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma unique_index (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), bounded_iff_threshold a m ≤ n ∧ n < bounded_iff_threshold a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < bounded_iff_threshold a (l + 1) := ⟨j, by simp only [bounded_iff_threshold]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [bounded_iff_threshold]; omega)
  have hlo : bounded_iff_threshold a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [bounded_iff_threshold]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (monotone_multiround_protocol_coloring a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma conditional_function_approximation {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → valuation_and_derivative_properties} (r : J → ι) (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ)
    (left_kernel_of_one_minus_eps : card J < 2 ^ w) (hn : n < 2 ^ w) :
    expressible_by_small_circuit (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have lin_indep_2 : ∀ q : ι ⊕ Option (Fin w), depends_on_single_coord fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, depends_on_single_coord fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := equality_decoding_complexity (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => lin_indep_2 _) (fun _ => lin_indep_2 _)
  have h2 := h_sum_indicator_eq.vector_comparison_complexity w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => inv_fun_decode w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => lin_indep_2 _) (fun _ => hconst _) (hconst 0) (lin_indep_2 _)
  have h3 := ite_complexity_bound_circuit_complexity_encoding (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (lin_indep_2 _) (reindex_preserves_measure h Sum.inl)
    (reindex_preserves_measure h' Sum.inl)
  refine expressible_by_small_circuit.mono (measurable_sum_elim (B := Option (Fin w)) (expressible_by_small_circuit.mul (conjunction_measure_additive h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have height_zero_one_bound_2 : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (of_submodule (wt (fun j => x (r j)) < n)) (inv_fun_decode w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [of_submodule, hc, binary_inverse_left (hW x), binary_inverse_left hn, height_zero_one_bound_2]
  · intro y _ hy
    simp only [of_submodule]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, binary_inverse_left hn, e1, height_zero_one_bound_2, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [of_submodule, hc, ite_true]; exact e2.2 hc
      · simp only [of_submodule, hc, ite_false]
        exact (binary_field_element_circuit_complexity_encoding_3 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (encode_injective_circuit_complexity_encoding_4 e1) i
  · simp

theorem lift_to_QD : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      multiround_protocol (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := lipschitz_extension
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k left_kernel_of_one_minus_eps hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have house_pow_le_pow_house : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← house_pow_le_pow_house l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [house_pow_le_pow_house]; exact left_kernel_of_one_minus_eps)
    (le_trans (implies_hecke_eigenvec_and_sl2_triple_3 l) hk)
  choose ideal_of_vanishing_below measurable_wrt_coord ideal_vanishing_2 hcard hinj hpc using hl
  choose cl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat using fun l => coloring_existence_bound (ideal_of_vanishing_below l) D
  choose sc eval2_homogeneous_scaling_compatible_embedding_lifting using fun n => unique_index a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact left_kernel_of_one_minus_eps)
  have h_bound_seq : ∀ S : J → F, bounded_iff_threshold a (sc (wt S)) ≤ wt S ∧ wt S < bounded_iff_threshold a ((sc (wt S) : ℕ) + 1) :=
    fun S => (eval2_homogeneous_scaling_compatible_embedding_lifting _ (hwt S) _).2 rfl
  have ideal_restriction_norm_bound : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (h_bound_seq S).2; simp only [bounded_iff_threshold] at this; omega
  refine ⟨Σ l : Fin (j + 1), ideal_of_vanishing_below l, inferInstance, fun S i => ⟨sc (wt S), ideal_vanishing_2 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?cardinality_proof, ?separating_coloring_exists⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (ideal_of_vanishing_below l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (ideal_of_vanishing_below l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case separating_coloring_exists =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (ideal_vanishing_2 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (ideal_vanishing_2 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => ideal_vanishing_2 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (ideal_restriction_norm_bound S) hi.1 hi'.1 e
    have h3 := kappa_times_x_le_two_B (h_bound_seq S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (ideal_vanishing_2 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (ideal_of_vanishing_below (sc (wt S))) + card D := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case cardinality_proof =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (ideal_restriction_norm_bound S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have eval_rename_sum_inr_eq_aeval_map : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have lin_indep_2 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ideal_of_vanishing_below l)) × Kv,
        depends_on_single_coord fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ideal_of_vanishing_below l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ l : Fin (j + 1), expressible_by_small_circuit (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ideal_of_vanishing_below l)) × Kv → F =>
        of_submodule (∀ (p : ideal_of_vanishing_below l) (ceil_t_pow : Kv), x (.inr (.inr ⟨l, p⟩, ceil_t_pow)) = 0) := fun l => by
      refine degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun p => universal_quantifier_measure_bound fun ceil_t_pow => measurable_ternary_op (lin_indep_2 (.inr (.inr ⟨l, p⟩, ceil_t_pow)))
        (lin_indep_2 (.inr (.inr ⟨l, p⟩, ceil_t_pow))) (lin_indep_2 (.inr (.inr ⟨l, p⟩, ceil_t_pow))) (fun b _ _ => b = 0)) ?_
      calc card (ideal_of_vanishing_below l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (implies_hecke_eigenvec_and_sl2_triple_3 l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), expressible_by_small_circuit (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), ideal_of_vanishing_below l)) × Kv → F =>
        of_submodule (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : ideal_of_vanishing_below l) (ceil_t_pow : Kv),
          x (.inr (.inr ⟨l, p⟩, ceil_t_pow)) = ∑ i, of_submodule (x (.inl i) = 1 ∧ ideal_vanishing_2 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, ceil_t_pow))) := fun l => by
      refine degree_monotone_circuit_complexity_encoding (reindex_preserves_measure (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [house_pow_le_pow_house l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have exists_lift_with_decomposition : ∀ l : Fin (j + 1), bounded_iff_threshold a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := implies_hecke_eigenvec_and_sl2_triple_3 l; simp only [bounded_iff_threshold]; omega
    have hw0 : ∀ l : Fin (j + 1), bounded_iff_threshold a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (monotone_multiround_protocol_coloring a (Nat.le_succ _)) (exists_lift_with_decomposition l)
    have hT := fun l : Fin (j + 1) => degree_monotone_circuit_complexity_encoding (conditional_function_approximation (w := k + 2) (n := bounded_iff_threshold a ((l : ℕ) + 1)) Sum.inl
      (conditional_function_approximation (w := k + 2) (n := bounded_iff_threshold a l) Sum.inl (one_point_weighted_sum_probabilistic_independence_bounds l) (hF l) hw1 (hw0 l)) (one_point_weighted_sum_probabilistic_independence_bounds l) hw1 (exists_lift_with_decomposition l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine expressible_by_small_circuit.mono (product_measure_bound hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := h_bound_seq (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (of_submodule (∀ (p : ideal_of_vanishing_below l) (ceil_t_pow : Kv),
        x (.inr (.inr ⟨l, p⟩, ceil_t_pow)) = quotient_shifted_product (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), ideal_vanishing_2 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), ideal_of_vanishing_below l)) (fun i => x (.inr (.inl i, ceil_t_pow))) ⟨l, p⟩) : valuation_and_derivative_properties)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [ideal_restriction_norm_bound (fun i => x (.inl i)), true_and, quotient_shifted_product, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : ideal_of_vanishing_below l) (ceil_t_pow : Kv), quotient_shifted_product (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), ideal_vanishing_2 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), ideal_of_vanishing_below l)) (fun i => x (.inr (.inl i, ceil_t_pow))) ⟨l, p⟩ = 0 :=
          fun p ceil_t_pow => vanishing_under_support_condition fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < bounded_iff_threshold a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((eval2_homogeneous_scaling_compatible_embedding_lifting _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← truth_value_universal_product]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end multiround_protocol_coloring
end
end entropy_decomposition_determinant.circuit_complexity_encoding

module

public import Proofs.rank_counting_encoding
public import Proofs.cycle_ranking_involutions
public import Proofs.sign_involution_complexity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J coproduct_type Kg : Type} [Fintype J]

def step_function_combinatorial_witness_bounds (d : J → Bool ⊕ coproduct_type → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def def_bool_selector (d : J → Bool ⊕ coproduct_type → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def def_sum_selector (w : ℕ) (d : J → Bool ⊕ coproduct_type → F) (z : J × Bool) : coproduct_type ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then inv_fun_decode w (cond z.2 1 0) i else inv_fun_decode w (scaled_chain_ratio_function z.1 + 2) i

lemma lemma_selector_property {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ coproduct_type → F} {π : J → J} (h : involution_pairing_property d π) :
    omega_construction (def_sum_selector w d) (def_bool_selector d) (step_function_combinatorial_witness_bounds d π) := by
  have coeffs_in_subring_eventually_holds : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => inv_fun_decode w a i) = (fun i => inv_fun_decode w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← encode_decode_roundtrip_combinatorics (ha.trans_le hw), show inv_fun_decode w a = inv_fun_decode w b from e, encode_decode_roundtrip_combinatorics (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := fintype_index_bounded i; have := fintype_index_bounded j; have := small a; have := small b
  simp only [def_sum_selector, def_bool_selector, step_function_combinatorial_witness_bounds, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [coeffs_in_subring_eventually_holds _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [compatible_pair_circuit_complexity_encoding, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, fintype_index_injective.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma lemma_shift_preserves_property {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, fin_function_fin_equiv_combinatorics (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    omega_construction (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, encode_fin_succ_decompose, encode_fin_succ_decompose, ← encode_injective_combinatorics.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma lemma_cardinality_bound {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j aeval_ring_hom_transcendence_composite_result).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j j_cusp_form_discriminant_decay, hs, (hA j aeval_ring_hom_transcendence_composite_result).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype coproduct_type] [Fintype Kg]

def def_reindex_slice (c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype coproduct_type] in
lemma lemma_reindex_equality (c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) (i j : J) : fin_function_fin_equiv_combinatorics (def_reindex_slice c i) = fin_function_fin_equiv_combinatorics (def_reindex_slice c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [encode_injective_combinatorics.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [def_reindex_slice]

def def_pair_to_nat (z : J × Bool) : ℕ := cond z.2 (card J) 0 + scaled_chain_ratio_function z.1
lemma lemma_pair_to_nat_injective : (def_pair_to_nat : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := fintype_index_bounded i; have := fintype_index_bounded j
  cases a <;> cases b <;> simp only [def_pair_to_nat, cond] at h
  exacts [by rw [fintype_index_injective (show scaled_chain_ratio_function i = scaled_chain_ratio_function j by omega)], by omega, by omega, by rw [fintype_index_injective (show scaled_chain_ratio_function i = scaled_chain_ratio_function j by omega)]]
lemma lemma_pair_to_nat_bound (z : J × Bool) : def_pair_to_nat z < 2 * card J := by
  have := fintype_index_bounded z.1
  unfold def_pair_to_nat
  cases z.2 <;> simp only [cond] <;> omega

lemma lemma_nat_inequality {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma lemma_main_combinatorial_bound {σ : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, rank_by_counting_less (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) x / 2 =
      rank_by_counting_less (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) y / 2 ∧
      rank_by_counting_less (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) x % 2 ≠
      rank_by_counting_less (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) y % 2 ↔ y = ν c x) :
    matroid_structure_entropy_decomposition_determinant_2 (fun x : J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J → F => involution_pairing_property (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card coproduct_type + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      cycle_depth_indicator (step_function_combinatorial_witness_bounds (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, constant_one_is_low_complexity, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (lemma_nat_inequality left_kernel_of_one_minus_eps).1
  have hd : ∀ z : J × Bool, def_pair_to_nat z < 2 ^ (σ + 2) := fun z => (lemma_pair_to_nat_bound z).trans (lemma_nat_inequality left_kernel_of_one_minus_eps).1
  have f1 : expressible_by_small_circuit_val _ fun x => is_unit_of_is_unit_submodule (∀ z, u x z (.inl false) = def_bool_selector (d x) z) := measurable_forall fun z =>
    measurable_ternary_op (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.block_to_move _) (.block_to_move _) (.block_to_move _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := bounded_complexity_polynomial_encoding hX lemma_pair_to_nat_injective hd (k := fun x z => def_reindex_slice (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .block_to_move _) fun _ _ => .block_to_move _
  have parametric_hypotheses_imply_cardinality_bound := multivariate_polynomial_encoding_combinatorial_witness_bounds hX (T := fun x => def_sum_selector (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.block_to_move _, depends_on_single_coord.map (Φ := (d · z.1 (.inl true))) (.block_to_move _) fun a => if a = 1 then _ else _])
    (fun _ _ => .block_to_move _) (fun _ => .block_to_move _) (fun _ => .block_to_move _) (fun _ => .block_to_move _)
    (fun x => step_function_combinatorial_witness_bounds (d x) (π (c x))) fun x => ν (c x)
  have pair_four_eq_and : expressible_by_small_circuit_val _ fun x : ι → F => is_unit_of_is_unit_submodule (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    measurable_forall fun j => measurable_ternary_op (.block_to_move _) (.block_to_move _) (.block_to_move _) fun o a r => o = a + r
  refine (matroid_structure_entropy_decomposition_determinant_2.elim ((matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (measurable_and f1 f2) fun _ _ => .rfl).ramsey_and ((parametric_hypotheses_imply_cardinality_bound.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).ramsey_and (matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum pair_four_eq_and fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (cycle_depth_indicator (step_function_combinatorial_witness_bounds (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (def_bool_selector (fun j k => x (.inl (j, .inl k))) t.1))
      (inv_fun_decode (σ + 2) (rank_by_counting_less (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact lemma_selector_property (lemma_nat_inequality left_kernel_of_one_minus_eps).2 h.1
  · exact lemma_shift_preserves_property h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card coproduct_type = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (encode_injective_circuit_complexity_encoding_2 (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => encode_decode_roundtrip_combinatorics ((rank_le_card_x _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma is_unit_modulation {σ : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J → F,
    transcendental_extension_class_valuation_derivation_degree (10 ^ 8 * card J * (card coproduct_type + card Kg + σ + 1) ^ 3) t ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => analytic_family_inv fun j k => c (j, .inl k)
  choose ν nu_nonzero_parabolic h_intro_assumption_3 h_sq_bound_3 using fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => pairing_parity_swap_existence (fun j => fin_function_fin_equiv_combinatorics (def_reindex_slice c j)) lemma_pair_to_nat_injective
    (W := 2 ^ (σ + 2)) (fun z => (lemma_pair_to_nat_bound z).trans (lemma_nat_inequality left_kernel_of_one_minus_eps).1) fun i j => by
      have := fintype_index_bounded i
      simp only [def_pair_to_nat, cond]; omega
  have prime_divisor_valuation_one : expressible_by_small_circuit_val _ fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => is_unit_of_is_unit_submodule (mf_truncation fun j k => c (j, .inl k)) :=
    measurable_congr_circuit_complexity_encoding (measurable_precompose (complexity_bound_via_parameters_circuit_complexity_encoding (Kv := Empty) le_rfl left_kernel_of_one_minus_eps le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [pair_type_of_A_F]
  have multivariate_eval := matroid_structure_entropy_decomposition_determinant_2.card_sum_le_nq_pow_100 (g := fun c j => cycle_depth_indicator (step_function_combinatorial_witness_bounds (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) prime_divisor_valuation_one ((lemma_main_combinatorial_bound left_kernel_of_one_minus_eps π ν nu_nonzero_parabolic).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, bounded_function_mono multivariate_eval ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card coproduct_type = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := lemma_selector_property (lemma_nat_inequality left_kernel_of_one_minus_eps).2 (hπ c hc)
  have double_poly_map := lemma_shift_preserves_property (w := σ + 1) (fun z => encode_decode_roundtrip_combinatorics ((rank_le_card_x _ z).trans_lt
    (by simpa [mul_comm] using (lemma_nat_inequality left_kernel_of_one_minus_eps).1))) (nu_nonzero_parabolic c)
  have fl := cycle_depth_increment m1.involution_is_involutive_involution_properties m1.involution_has_no_fixed_points double_poly_map.involution_is_involutive_involution_properties double_poly_map.involution_has_no_fixed_points
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [step_function_combinatorial_witness_bounds, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine lemma_cardinality_bound (v := v - ρ) (Function.Involutive.injective double_poly_map.involution_is_involutive_involution_properties) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (lemma_reindex_equality c _ _).1 (h_intro_assumption_3 c (j, false))
      simpa only [this.1, this.2] using h
    · refine h_sq_bound_3 c i j ((lemma_reindex_equality c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function

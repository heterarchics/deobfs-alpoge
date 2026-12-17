module

public import Proofs.cardinality_bound_props
public import Proofs.hamming_weight_pseudorandom
public import Proofs.pseudorandom_weight_compression

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma existence_of_compressor_with_y_ad (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (hd : ∀ i, depends_on_single_coord (ad · i)) :
    ∃ Θ : (bool_vec T → ι → F) → nnreal_weighted_index, expressible_by_small_shifted_circuit (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, fin_function_fin_equiv_combinatorics (y (x g) c) ≤ m) →
        Θ x = masked_perturbed_ratio_flat_main_constructions H D vr fun g c => fin_function_fin_equiv_combinatorics (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : bool_vec T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, partial_sum_by_rank vr n j < 2 ^ w := fun n hn j =>
    (partial_sum_upper_bound vr hn j).trans_lt (by simpa using hm)
  let off := partial_sum_by_rank vr fun (_ : bool_vec T) _ => D
  have tensor_add_subgroup_closure := prefix_sum_shifted_polynomial_identity (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).reindex_chain Sum.inl) fun _ _ => depends_on_single_coord.block_to_move _
  have union_of_intervals := card_forall_pointwise_prop (T := T) (measurable_forall fun j : Fin (r + 1) =>
    hamming_weight_interval_is_pseudorandom (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => depends_on_single_coord.block_to_move _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := exists_pseudorandom_pow_diff_offset (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => depends_on_single_coord.block_to_move _)
    (fun i => (hd i).reindex_chain Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, frobenius_power_apply.mono (sum_over_auxiliary_low_complexity (product_complexity_additive tensor_add_subgroup_closure (product_complexity_additive union_of_intervals hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => fin_function_fin_equiv_combinatorics (y (x g) c)
  let b₀ : bool_vec T → B → F := fun _ p => inv_fun_decode w (partial_sum_by_rank vr n p.1) p.2
  have hb : ∀ g j, fin_function_fin_equiv_combinatorics (fun i => b₀ g (j, i)) = partial_sum_by_rank vr n j := fun g j => encode_decode_roundtrip_combinatorics (small n hy j)
  have forall_u_prop : ∀ b : bool_vec T → B → F, (∀ j g, fin_function_fin_equiv_combinatorics (fun i => b g (j, i)) = partial_sum_by_rank vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (encode_injective_circuit_complexity_encoding_2 (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (prop_to_field_indicator_iff (forall_u_prop b))).trans ((sum_ite_eq_right _ _).trans ?_)
  simp only [hb, forall_const]
  change is_unit_of_is_unit_submodule (parameter_conditions H D vr n) * _ = ((masked_perturbed_ratio_flat_main_constructions H D vr n : ℤ) : nnreal_weighted_index)
  rw [masked_perturbed_ratio_flat_main_constructions]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [indicator_of_true hw, one_mul, e _ (partial_sum_by_rank vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [indicator_of_false hw]

structure key_structure_pseudorandom_weight_compression (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  h_circuit_expressible : ∀ c, expressible_by_small_circuit_val 1 fun x => (sg c x : nnreal_weighted_index)
  h_unit_submodule : ∀ c k, expressible_by_small_circuit_val 1 fun x : R ⊕ Unit → F => is_unit_of_is_unit_submodule (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  le_k_sq : ∀ c x, fin_function_fin_equiv_combinatorics (nb c x) ≤ m

lemma existence_of_compressor_with_key_structure (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : key_structure_pseudorandom_weight_compression C R (r + 1) v m) (arg : C → R → bool_vec T × ι) (ad : Fin T → ι) :
    ∃ Θ : (bool_vec T → ι → F) → nnreal_weighted_index, expressible_by_small_shifted_circuit (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          masked_perturbed_ratio_flat_main_constructions H D K.var fun g c => fin_function_fin_equiv_combinatorics (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : nnreal_weighted_index) := by
  have main_existence_with_valuation_bounds_valuation_bounds_existence := product_shift_low_complexity (measurable_finprod fun c => measurable_precompose (K.h_circuit_expressible c).lift (arg c))
  have power_two_le_n := subset_sum_shift_equiv (measurable_forall fun p : C × Fin v => measurable_precompose (κ := bool_vec T × (ι ⊕ C × Fin v))
    (K.h_unit_submodule p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := existence_of_compressor_with_y_ad (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _
  refine ⟨_, frobenius_power_apply.mono (product_complexity_additive main_existence_with_valuation_bounds_valuation_bounds_existence (sum_over_auxiliary_low_complexity (product_complexity_additive power_two_le_n hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : bool_vec T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have forall_u_prop : ∀ b : bool_vec T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (prop_to_field_indicator_iff (forall_u_prop b))).trans ((sum_ite_eq_right _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.le_k_sq c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def key_structure_pseudorandom_weight_compression.reindex_T {C' : Type} (K : key_structure_pseudorandom_weight_compression C R r v m) (f : C' → C) : key_structure_pseudorandom_weight_compression C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.h_circuit_expressible _, fun _ => K.h_unit_submodule _,
    fun _ => K.le_k_sq _⟩

omit [Val] in
theorem main_theorem_pseudorandom_weight_compression {V : Val} {s α : ℕ} {I : Type} {Φ : I → (bool_vec T → ι → F) → nnreal_weighted_index} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : key_structure_pseudorandom_weight_compression (@circuit_element V) (@height_bound_number_field V) (r + 1) v m) (hK : ∀ f x, @circuit_element.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((fin_function_fin_equiv_combinatorics (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @uniformly_expressible_family V _ _ _ s α Φ) : ∃ Ψ : I → (bool_vec T → ι → F) → ℤ,
      @uniformly_expressible_family Val.valuation_trivial _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : nnreal_weighted_index)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * eval_with_bound H (r + 1) (single_element_monomial (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.valuation_trivial
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨tiling_type, coeff_zero_eq_4, e⟩ := existence_of_compressor_with_key_structure hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.reindex_T rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (bool_vec T → ι → F) → (bool_vec T → A → F) → bool_vec T → C → @height_bound_number_field V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    masked_perturbed_ratio_flat_main_constructions H D (fun c => K.var (rel c)) fun g c => fin_function_fin_equiv_combinatorics (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      frobenius_power_apply.mono (sum_over_auxiliary_low_complexity coeff_zero_eq_4) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have T_r_determine_point : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [T_r_determine_point, key_structure_pseudorandom_weight_compression.reindex_T]
  · rw [← hΦ, hΘ, mul_sum, eval_with_bound, eval_finset_sum_circuit_complexity_encoding, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (scaled_product_equals_rational_expression hH _ _ _).symm

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.polynomial_eval_degree

module

public import Proofs.boolean_branch_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

@[reducible] def multiset_nil {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, full_partition_conditions := Unit, var := fun _ => i, φ := fun _ => φ }

lemma bounded_evaluation_lemma {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) → nnreal_weighted_index}
    (G : Bool → (Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) → nnreal_weighted_index) (h : ∀ c v y, norm_from_origin D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    norm_from_origin D (recursive_evaluation_scheme A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → nnreal_weighted_index) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, norm_from_origin D (f j) ≤ 2 ^ b) →
      norm_from_origin D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (weight_finset_sum_le_public _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, recursive_evaluation_scheme, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => norm_nonneg_normed_cone_structure_2 _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem main_complexity_theorem_state_machine_mono [V : Val] {E bool_prod_fin_succ2 Y closed_ball_in_X evaluation_construction_data : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype bool_prod_fin_succ2] [Fintype evaluation_construction_data]
    {S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y} {x w N i D a σ Z s s' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.compatibility_condition_extension_data_boundedness i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.compatibility_condition_extension_data_boundedness i φ → S.valuation_compatibility_state_machine_expansion V i)
    (Q : optional_bool → bool_prod_fin_succ2 → ℕ → Prop) (e : closed_ball_in_X × Y → index_pair_type_circuit_complexity_encoding x w) (hw : 0 < w) (hq : card closed_ball_in_X * card evaluation_construction_data + N ≤ w)
    (hm : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w)
    (hN : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, S.vanishing_ideal_cone_geometry (Q none) cd → wt (S.global_mask cd none) ≤ N)
    (h1 : card closed_ball_in_X + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (closed_ball_in_X × E) + (x + 1) * w ≤ Z) (h4 : card (closed_ball_in_X × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card bool_prod_fin_succ2 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (triangular_map : ∀ X : Fin 4 × index_pair_type_circuit_complexity_encoding x w → F, (∀ t, norm_from_origin D (S.product_eval i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      derivation_on_polynomial_ring D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.product_eval i (Q t) fun b v r => X (v, e (b, r))) : gowers_sphere_energy_bounds D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (closed_ball_in_X × evaluation_construction_data ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (multiset_nil i φ).valid_encoding_structure_conditional_midpoint_protocol D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (multiset_nil i φ).Le V := fun _ => hφ
  have reindex_multiset_element : S.valuation_compatibility_state_machine_expansion (multiset_nil i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have analytic_apply_shift : ∀ c v, @expressible_by_small_circuit (multiset_nil i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @degree_monotone_circuit_complexity_encoding (multiset_nil i φ) _ _ _ _ (zeta_function_structure.ring_degree_bound (V := multiset_nil i φ) reindex_multiset_element hw h1 h2 h3 h4 hσ c v) hs
  have section_map_morphism_pullback : ∀ b, @expressible_by_small_circuit (multiset_nil i φ) _ s fun X : Fin 4 × index_pair_type_circuit_complexity_encoding x w → F =>
      S.product_eval i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := multiset_nil i φ
    refine degree_monotone_circuit_complexity_encoding (complexity_add_two_via_sum_elim (zeta_function_structure.card_bound_with_fintype_and_y (ι := Unit ⊕ Fin 4 × index_pair_type_circuit_complexity_encoding x w) reindex_multiset_element (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => depends_on_single_coord.block_to_move _) 0) (le_trans ?_ hs)
    have a1 : (card bool_prod_fin_succ2 + 1) * Z * 1 ≤ (card bool_prod_fin_succ2 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card bool_prod_fin_succ2 + 2) h1
    rw [Fintype.card_prod closed_ball_in_X evaluation_construction_data]
    nlinarith [Nat.zero_le (card bool_prod_fin_succ2 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have norm_sup := fun c v y => @expressible_by_small_circuit.bounded_z_le_R (multiset_nil i φ) _ _ _ _ _ _ (analytic_apply_shift c v) ok y
  have norm_squared_bound := fun b y => @expressible_by_small_circuit.bounded_z_le_R (multiset_nil i φ) _ _ _ _ _ _ (section_map_morphism_pullback b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.product_eval i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => degree_monotone_circuit_complexity_encoding ((analytic_apply_shift c v).lift' le) hs', fun b => degree_monotone_circuit_complexity_encoding ((section_map_morphism_pullback b).lift' le) hs',
    fun c v y => ⟨@expressible_by_small_circuit.poly_range_in_domain (multiset_nil i φ) _ _ _ _ _ _ (analytic_apply_shift c v) ok y, (norm_sup c v y).trans up⟩, fun b y => (norm_squared_bound b y).trans up,
    fun _ _ _ _ _ _ => zeta_function_structure.ring_c_unique, fun _ _ _ => zeta_function_structure.ring_vanishing_condition hm, fun X => ?_⟩
  have key : recursive_evaluation_scheme (S.ring i (Q none) q e) (fun b X => S.product_eval i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.product_eval i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [zeta_function_structure.triple_sum_ring_expansion hw hm hN X, rfl]
  rw [key]
  refine triangular_map X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (bounded_evaluation_lemma _ norm_sup X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (norm_squared_bound b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma sequence_selector_def (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * log_cubed_bound w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [log_cubed_bound, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma lemma_nat_inequality {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have shift_two : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have degree_triple : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have weight_vector_root_height_bounds_3_3 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have torsion_setup_w_four_eq_zero := Nat.mul_le_mul_right m degree_triple
  have ceiling_quotient_formula := Nat.div_mul_le_self w (12 * n)
  have degree_formula_local_embedding_approximation := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma division_inequality_lemma {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have matrix_divisibility_implies_subspace_preservation := Nat.mul_le_mul_left C h2
  have four_element_fin_vector := Nat.mul_le_mul_left C' h2
  have shifted_cl_index := Nat.mul_le_mul_right w hC
  have main_result_49 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma linear_bound_lemma {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem main_existence_theorem_state_machine_mono_2 {x C C' β n b J K : ℕ} {B : partition_block (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) cycle_depth_indicator ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (left_kernel_of_one_minus_eps : card (term_index_type J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, sign_type_approximability x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, char_coeff_map_range, snoc_extend, norm_at_infty⟩ := zeta_function_exists (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (term_index_type J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using left_kernel_of_one_minus_eps)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → term_index_type J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.sign_to_pair enc dec).exists_bounded_polynomial_encoding (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [zeta_function_structure.sign_to_pair]
      split_ifs
      exacts [norm_at_infty .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := sequence_selector_def x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ index_pair_type_circuit_complexity_encoding x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨kronecker_delta_index, weight_vector_root_height_bounds_3_3, κ, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := lemma_nat_inequality hb hn hm hw hx
  have period_matrix_col0 : x' * m * n = x' * w := by rw [hm]; ring
  have between_points_inequality : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have h_val_eq_max : card (Fin (x' * m) × encoding_type n) = 6 * (x' * w) := by simp [← period_matrix_col0]; ring
  have extended_weight_root_height_bounds_3 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine main_complexity_theorem_state_machine_mono (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * log_cubed_bound w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (constraint_predicate κ) e kronecker_delta_index (by simpa using ceiling_quotient_formula) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [h_val_eq_max, add_mul x']; omega)
    (by rw [h_val_eq_max]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (linear_bound_lemma hx kronecker_delta_index (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [zeta_function_structure.global_mask_weight_decomposition, zeta_function_structure.global_mask_weight_decomposition, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => char_coeff_map_range _).trans_eq (by simp [period_matrix_col0])
  · have h' : valid_row_add_condition κ none fun c => dec (cd c) := (constraint_iff ..).1 (by simpa only [zeta_function_structure.vanishing_ideal_cone_geometry, zeta_function_structure.sign_to_pair, sf] using h)
    rw [zeta_function_structure.global_mask_weight_decomposition]
    refine (sum_le_sum fun c _ => snoc_extend (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (right_state_count_bound h')).trans_eq (by ring)
  have key : ∀ t, (S.sign_to_pair enc dec).product_eval i (constraint_predicate κ t) (fun c v r => X (v, e (c, r))) = B.product_eval ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => approx_construction n fun r => X (v, e (c, r))) t := fun t => by
    rw [zeta_function_structure.encode_decode_preserves_weighted_sum _ hd]
    simp only [zeta_function_structure.product_eval, partition_block.product_eval, st, zeta_function_structure.vanishing_ideal_cone_geometry, sf, constraint_iff]
  simp only [key] at h ⊢
  have main_classification_result : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, period_matrix_col0]
    exact Nat.mul_le_mul_left _ between_points_inequality
  obtain ⟨c1, c2⟩ := division_inequality_lemma hC hC' weight_vector_root_height_bounds_3_3 degree_formula_local_embedding_approximation main_classification_result
  convert spec_main_theorem hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(approx_construction n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding

module
public import Proofs.boolean_encoding_scheme

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

@[reducible] def one_2 {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, full_partition_conditions := Unit, var := fun _ => i, φ := fun _ => φ }

private lemma sum_denominator_bound {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → p_adic_condition} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, p_adic_norm_formula D (f i) ≤ 2 ^ b) : p_adic_norm_formula D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc p_adic_norm_formula D (∑ i, f i) ≤ ∑ i, p_adic_norm_formula D (f i) := norm_finset_sum_le_circuit_complexity_encoding _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma prod_denominator_bound {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → p_adic_condition} (hb : ∀ i, p_adic_norm_formula D (f i) ≤ 2 ^ b) :
    p_adic_norm_formula D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc p_adic_norm_formula D (∏ i, f i) ≤ ∏ i, p_adic_norm_formula D (f i) := norm_finset_prod_le_circuit_complexity_encoding _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => norm_nonneg_normed_cone_structure_3 _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma bound_on_evaluated_expression {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ structure_factorization_bound x w ⊕ Bool × structure_factorization_bound (x + 1) w → F) → p_adic_condition}
    (G : Bool → (Fin 4 × structure_factorization_bound x w → F) → p_adic_condition) (h : ∀ c v y, p_adic_norm_formula D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    p_adic_norm_formula D (recursive_evaluation_scheme A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : p_adic_norm_formula D (recursive_evaluation_scheme A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show p_adic_norm_formula D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → structure_factorization_bound (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine sum_denominator_bound (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine sum_denominator_bound ?_ fun θ => ?_
    · simp
    refine sum_denominator_bound ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact prod_denominator_bound (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
  congr 1; ring

theorem main_existence_theorem_state_machine_mono_3 [V : Val] {E decomposition_data_weight_decomposition_proximity Y closed_ball_in_X local_chart_structure_nonvanishing_interpolation : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype decomposition_data_weight_decomposition_proximity] [Fintype local_chart_structure_nonvanishing_interpolation]
    {S : zeta_measure_structure (local_chart_structure_nonvanishing_interpolation → F) E decomposition_data_weight_decomposition_proximity Y} {x w N i D a σ Z s s' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.compatibility_condition_extension_data_boundedness i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.compatibility_condition_extension_data_boundedness i φ → S.valuation_compatibility_state_machine_expansion V i)
    (Q : optional_bool → decomposition_data_weight_decomposition_proximity → ℕ → Prop) (e : closed_ball_in_X × Y → structure_factorization_bound x w) (hw : 0 < w) (hq : card closed_ball_in_X * card local_chart_structure_nonvanishing_interpolation + N ≤ w)
    (hm : ∀ cd : closed_ball_in_X → local_chart_structure_nonvanishing_interpolation → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w)
    (hN : ∀ cd : closed_ball_in_X → local_chart_structure_nonvanishing_interpolation → F, S.vanishing_ideal_cone_geometry (Q none) cd → wt (S.global_mask cd none) ≤ N)
    (h1 : card closed_ball_in_X + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (closed_ball_in_X × E) + (x + 1) * w ≤ Z) (h4 : card (closed_ball_in_X × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card decomposition_data_weight_decomposition_proximity + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (three_way_shifted_sum : ∀ X : Fin 4 × structure_factorization_bound x w → F, (∀ t, p_adic_norm_formula D (S.product_eval i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      principal_element_conditions D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.product_eval i (Q t) fun b v r => X (v, e (b, r))) : gowers_sphere_energy_bounds D i p x w s' := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := closed_ball_in_X × local_chart_structure_nonvanishing_interpolation ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (one_2 i φ).Le V := fun _ => hφ
  have h_theta_param : (one_2 i φ).base_change_data D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.valuation_compatibility_state_machine_expansion (one_2 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have iterate_bound_by_next_a : ∀ c v, expressible_by_small_circuit (V := one_2 i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    degree_monotone_circuit_complexity_encoding (V₀ := one_2 i φ) (zeta_measure_structure.ring_evaluation_bound (V := one_2 i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have section_map_morphism_pullback : ∀ b, expressible_by_small_circuit (V := one_2 i φ) s fun X : Fin 4 × structure_factorization_bound x w → F =>
      S.product_eval i (Q (some b)) fun reindex_family_via_equiv_structure_transfer_via_reindexing v r => X (v, e (reindex_family_via_equiv_structure_transfer_via_reindexing, r)) := by
    intro b
    have h := zeta_measure_structure.of_state_machine_expansion_4 (V := one_2 i φ) (ι := Unit ⊕ (Fin 4 × structure_factorization_bound x w)) hR (Q (some b))
      (y := fun X reindex_family_via_equiv_structure_transfer_via_reindexing v r => X (.inr (v, e (reindex_family_via_equiv_structure_transfer_via_reindexing, r)))) fun reindex_family_via_equiv_structure_transfer_via_reindexing v r => Comp.depends_on_single_coord.projection_2 _
    refine degree_monotone_circuit_complexity_encoding (V₀ := one_2 i φ) (@sum_elim_shift_preserves_bound (one_2 i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card decomposition_data_weight_decomposition_proximity + 1) * Z * 1 ≤ 10 ^ 6 * (card decomposition_data_weight_decomposition_proximity + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card decomposition_data_weight_decomposition_proximity + 2) * (card closed_ball_in_X + 1) ≤ (card decomposition_data_weight_decomposition_proximity + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card closed_ball_in_X * card local_chart_structure_nonvanishing_interpolation ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.product_eval i (Q (some b)) fun reindex_family_via_equiv_structure_transfer_via_reindexing v r => X (v, e (reindex_family_via_equiv_structure_transfer_via_reindexing, r)),
    fun c v => degree_monotone_circuit_complexity_encoding (expressible_by_small_circuit.lift' hle (iterate_bound_by_next_a c v)) hs', fun b => degree_monotone_circuit_complexity_encoding (expressible_by_small_circuit.lift' hle (section_map_morphism_pullback b)) hs',
    fun c v y => ⟨expressible_by_small_circuit.term_soudpy (V := one_2 i φ) (iterate_bound_by_next_a c v) h_theta_param y,
      (expressible_by_small_circuit.ball_bounds (V := one_2 i φ) (iterate_bound_by_next_a c v) h_theta_param y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (expressible_by_small_circuit.ball_bounds (V := one_2 i φ) (section_map_morphism_pullback b) h_theta_param y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => zeta_measure_structure.ring_coefficient_uniqueness h h' hy, fun c v y h b j hj => zeta_measure_structure.ring_right_component_vanishes hm h b j hj, fun X => ?_⟩
  have hX : recursive_evaluation_scheme (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.product_eval i (Q (some b)) fun reindex_family_via_equiv_structure_transfer_via_reindexing v r => X (v, e (reindex_family_via_equiv_structure_transfer_via_reindexing, r))) X =
      fun t => S.product_eval i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact zeta_measure_structure.ring_product_expansion hw hm hN X
    | some b => rfl
  rw [hX]
  refine three_way_shifted_sum X fun t => ?_
  cases t with
  | none =>
    have h := bound_on_evaluated_expression (D := D) (fun b X => S.product_eval i (Q (some b)) fun reindex_family_via_equiv_structure_transfer_via_reindexing v r => X (v, e (reindex_family_via_equiv_structure_transfer_via_reindexing, r)))
      (fun c v y => expressible_by_small_circuit.ball_bounds (V := one_2 i φ) (iterate_bound_by_next_a c v) h_theta_param y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (expressible_by_small_circuit.ball_bounds (V := one_2 i φ) (section_map_morphism_pullback b) h_theta_param X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma sequence_selector_def (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * theta_log_map w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * theta_log_map w := by rw [mul_pow]; rfl

lemma jacobian_u_bound_exp {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have matrix_right_inverse := Nat.div_mul_le_self w (12 * n)
  have matrix_left_inverse := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma division_inequality_pair {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma polynomial_bound_inequality_state_machine_mono {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem existence_of_structured_function {x C C' β n b J K : ℕ} {B : partition_block (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) implies_next ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (left_kernel_of_one_minus_eps : card (cartan_matrix_condition J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, sign_type_approximability x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have h_bound_99 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, log_height_bound_2, zeta_bound, hnone, hτ⟩ := zeta_measure_existence (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (cartan_matrix_condition J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := cartan_matrix_condition J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using left_kernel_of_one_minus_eps)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, card_le_k, quasiconvex_descendant⟩ := (S.sign_to_pair enc (Function.invFun enc)).existence_of_bounded_sign_map (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [zeta_measure_structure.sign_to_pair]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, card_le_k, fun V D i w x' hφ hD norm_sq_bound_5 h_four_le_b_pow hx' => ?_⟩
  obtain ⟨m, rfl⟩ := norm_sq_bound_5
  obtain ⟨hw0, h_size_bound, κ, h_kappa_ge_one, h_softplus_cont_diff⟩ := jacobian_u_bound_exp hb hn rfl h_four_le_b_pow hx'
  obtain ⟨σ, hσ1, hσ2⟩ := sequence_selector_def x (n * m)
  have e : Fin (x' * m) × Fin n ≃ structure_factorization_bound x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have surj_onto_intermediate : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have h_kappa_pow_eight : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) h_kappa_ge_one
  refine main_existence_theorem_state_machine_mono_3 (closed_ball_in_X := Fin (x' * m)) (local_chart_structure_nonvanishing_interpolation := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * theta_log_map (n * m)) hφ ?hD quasiconvex_descendant (constraint_predicate κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?three_way_shifted_sum
  case hD => exact fun y => (card_le_k y).trans (by exact_mod_cast hD)
  case hq => simpa using h_kappa_ge_one
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) quadratic_form_real_part_nonnegativity]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * theta_log_map (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact polynomial_bound_inequality_state_machine_mono hx' hw0 (by unfold theta_log_map; positivity)
  case hm =>
    intro cd
    rw [zeta_measure_structure.weight_of_decomposition, zeta_measure_structure.weight_of_decomposition, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => zeta_bound _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd implies_hecke_eigenvec_and_sl2_triple_3
    have hA : valid_row_add_condition κ none fun b => Function.invFun enc (cd b) :=
      (equiv_condition_characterization κ none _).1 fun k => by simpa [zeta_measure_structure.vanishing_ideal_cone_geometry, zeta_measure_structure.sign_to_pair, hfl] using implies_hecke_eigenvec_and_sl2_triple_3 k
    rw [zeta_measure_structure.weight_of_decomposition]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (right_count_bound hA)
      _ = 8 * (n * κ) := by ring
  case three_way_shifted_sum =>
    intro X hX
    have hW : ∀ t, (S.sign_to_pair enc (Function.invFun enc)).product_eval i (constraint_predicate κ t) (fun b v r => X (v, e (b, r))) =
        B.product_eval ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => product_sum_eval n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.encoded_preservation hde]
      unfold zeta_measure_structure.product_eval partition_block.product_eval
      refine Finset.sum_congr rfl fun st _ => ?_
      have implies_hecke_eigenvec_and_sl2_triple_3 : S.vanishing_ideal_cone_geometry (constraint_predicate κ t) st ↔ valid_row_add_condition κ t st := by
        rw [← equiv_condition_characterization]; simp only [zeta_measure_structure.vanishing_ideal_cone_geometry, hfl]
      simp only [implies_hecke_eigenvec_and_sl2_triple_3]
      congr 1
      exact Finset.prod_congr rfl fun b _ => log_height_bound_2 _ _ _
    simp only [hW] at hX ⊢
    have h_sum_log_bound := division_inequality_pair (N := x' * m) (L := n * κ) hC hC' h_size_bound h_softplus_cont_diff hxm
    have h := main_theorem_spec_property (D := D) (i := i) (κ := κ) (p := parameter_tuple_construction (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [parameter_tuple_construction, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact h_sum_log_bound.1)
      (by simpa [parameter_tuple_construction] using hxm)
      (by simp only [parameter_tuple_construction, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact h_sum_log_bound.2)
      (fun b v => product_sum_eval n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(product_sum_eval n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨h_height_bound_25, h13⟩ b
      exact ⟨fun r => h_height_bound_25 _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun commutator_x => (h commutator_x.1).1 commutator_x.2, e.surjective.forall.2 fun commutator_x => (h commutator_x.1).2 commutator_x.2⟩

end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding

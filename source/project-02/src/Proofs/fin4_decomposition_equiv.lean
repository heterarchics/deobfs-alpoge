module

public import Proofs.state_machine_expansion

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

def flat_energy : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def bool_flag_fin4 : Fin 4 → Bool := ![false, false, true, true]
lemma involution_is_left_inverse : ∀ s, branch_index_selector (flat_energy s) (bool_flag_fin4 s) = s := by decide
lemma bool_flag_recovers_from_inverse : ∀ v b, bool_flag_fin4 (branch_index_selector v b) = b := by decide

section h_section_21
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def homogeneous_polynomial_relation (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = nth_element (m none · = 1) d k) ∧ ∀ b j, u b j = nth_element (m (some b) · = 1) d (ε b j)

lemma double_sum_swap_single_function (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (is_unit_of_is_unit_submodule (∀ v, homogeneous_polynomial_relation ε m (d v) L fun b => u (branch_index_selector v b)) : nnreal_weighted_index) =
      is_unit_of_is_unit_submodule (mask_deterministic m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_unique_exists (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => nth_element (m none · = 1) (d 0) k,
    fun s j => nth_element (m (some (bool_flag_fin4 s)) · = 1) (d (flat_energy s)) (ε (bool_flag_fin4 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (agrees_iff_agrees_on_support (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (agrees_iff_agrees_on_support (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : branch_index_selector v b = branch_index_selector v' b)).trans ((h v').2 b k)
  · exact (agrees_iff_agrees_on_support (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [bool_flag_recovers_from_inverse]
    refine (agrees_iff_agrees_on_support (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := involution_is_left_inverse (branch_index_selector v b)
    rwa [bool_flag_recovers_from_inverse] at this
  · have := (ha (flat_energy s)).2 (bool_flag_fin4 s) j
    simpa only [involution_is_left_inverse] using this

lemma sum_product_expansion (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → nnreal_weighted_index) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, is_unit_of_is_unit_submodule (homogeneous_polynomial_relation ε m d L fun b => u (branch_index_selector v b)) * T v d =
      ∑ d : Fin 4 → J → F, is_unit_of_is_unit_submodule (mask_deterministic m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_distrib_finite, prod_mul_distrib, prod_ite_eq_ite_all, ← double_sum_swap_single_function ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end h_section_21

def var_selector (x w : ℕ) (b : Bool) : index_pair_type_circuit_complexity_encoding x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma pair_equiv_fin_mul_false {x w : ℕ} (j : index_pair_type_circuit_complexity_encoding x w) : (var_selector x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma pair_equiv_fin_mul_true {x w : ℕ} (j : index_pair_type_circuit_complexity_encoding x w) : (var_selector x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def local_data_structure_local_embedding_approximation_2 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma local_data_structure_local_embedding_approximation_2.floor_div_unique {w c c' P : ℕ} (h : local_data_structure_local_embedding_approximation_2 w c P) (h' : local_data_structure_local_embedding_approximation_2 w c' P) : c = c' := by
  have k : ∀ {a b}, local_data_structure_local_embedding_approximation_2 w a P → local_data_structure_local_embedding_approximation_2 w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma floor_div_indicator_sum {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (is_unit_of_is_unit_submodule (local_data_structure_local_embedding_approximation_2 w c P) : nnreal_weighted_index) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_indicator_unique_exists (p := True) (fun _ _ => trivial) fun _ => ?_).trans prop_to_field_indicator_true
  have hc : local_data_structure_local_embedding_approximation_2 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.floor_div_unique hc)⟩

namespace zeta_function_structure
variable {E bool_prod_fin_succ2 Y closed_ball_in_X evaluation_construction_data : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype bool_prod_fin_succ2] [Fintype evaluation_construction_data] (S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y)
  {x w N : ℕ} (i : ℕ) (Q : bool_prod_fin_succ2 → ℕ → Prop) (q : closed_ball_in_X × evaluation_construction_data ⊕ Fin N ↪ Fin w)

def ring_component_def (c : ℕ) (v : Fin 4) (cd : closed_ball_in_X → evaluation_construction_data → F) (L : Fin N → F) (y : closed_ball_in_X → Y → F) (u : Bool → index_pair_type_circuit_complexity_encoding (x + 1) w → F) :
    nnreal_weighted_index := is_unit_of_is_unit_submodule (S.vanishing_ideal_cone_geometry Q cd ∧ local_data_structure_local_embedding_approximation_2 w c (wt (S.global_mask cd (some false)))) *
  ∑ d : closed_ball_in_X × E → F, is_unit_of_is_unit_submodule (homogeneous_polynomial_relation (var_selector (x + 1) w) (S.global_mask cd) d L u) * S.swap_limit i v cd y d

def ring (e : closed_ball_in_X × Y → index_pair_type_circuit_complexity_encoding x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.ring_component_def i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : closed_ball_in_X × Y → index_pair_type_circuit_complexity_encoding x w}
lemma ring_c_unique {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.floor_div_unique k')

lemma ring_vanishing_condition (hm : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul hd)).2 b j).trans (zero_beyond_weight ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [pair_equiv_fin_mul_false, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [pair_equiv_fin_mul_true]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma triple_sum_ring_expansion (hw : 0 < w)
    (hm : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w)
    (hN : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, S.vanishing_ideal_cone_geometry Q cd → wt (S.global_mask cd none) ≤ N) (X : Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (branch_index_selector v p.1) p.2)) =
    S.product_eval i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (is_unit_of_is_unit_submodule p : nnreal_weighted_index) = is_unit_of_is_unit_submodule p := fun p => by rw [prod_ite_eq_ite_all]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_extend_by_default 0 q q.injective fun a => ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v,
    S.ring_component_def i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (branch_index_selector v b) j, sum_comm, sum_split_sum_type_circuit_complexity_encoding_2, product_eval, ← sum_curry_pair_type]
  refine sum_congr rfl fun cd _ => ?_
  simp only [ring_component_def, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← prop_to_field_indicator_mul]
  by_cases hA : S.vanishing_ideal_cone_geometry Q fun b k => cd (b, k)
  swap
  · simp only [indicator_of_false hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [floor_div_indicator_sum hw (by omega), mul_one, term_product_expansion_state_machine_expansion_2, sum_product_expansion _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma ring_degree_bound [V : Val] (hS : S.valuation_compatibility_state_machine_expansion V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card closed_ball_in_X + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (closed_ball_in_X × E) + (x + 1) * w ≤ Z) (h4 : card (closed_ball_in_X × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    expressible_by_small_circuit (10 ^ 6 * (card bool_prod_fin_succ2 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w
  let cd : (ι → F) → closed_ball_in_X → evaluation_construction_data → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, depends_on_single_coord (cd · b k) := fun _ _ => depends_on_single_coord.block_to_move _
  have h_depends : ∀ b k, depends_on_single_coord fun y : ι ⊕ closed_ball_in_X × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).reindex_chain Sum.inl
  have p1 := measurable_forall fun k : Fin w => measurable_ternary_op (ι := ι) (depends_on_single_coord.block_to_move (.inl k)) (depends_on_single_coord.block_to_move (.inl k)) (depends_on_single_coord.block_to_move (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := measurable_and (card_bound_for_composed_function hS lc Q) (extend_mono_to_sum (hS.mask (some false)) lc
    (compress_boolean_predicate (a := fun y p => y (.inr p)) (fun _ => depends_on_single_coord.block_to_move _) (local_data_structure_local_embedding_approximation_2 w c)))
  have two_pow_le_ack_three := extend_mono_to_sum (hS.mask none) h_depends (compress_evaluation_check (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
  have pow_four_le_two_pow := measurable_forall fun b : Bool => extend_mono_to_sum (hS.mask (some b)) h_depends (compress_evaluation_check (var_selector (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
  have primrec2_const_second := card_bound_with_y_and_d hS h_depends v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _
  refine degree_monotone_circuit_complexity_encoding (p1.mul (p2.mul (measurable_sum_elim ((measurable_and two_pow_le_ack_three pow_four_le_two_pow).mul primrec2_const_second)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have a_le_t_minus_invR_times_J_with_Q : (card bool_prod_fin_succ2 + 1) * (card closed_ball_in_X + 1) ≤ (card bool_prod_fin_succ2 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 a_le_t_minus_invR_times_J_with_Q ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card bool_prod_fin_succ2) 1 U] at *
  omega
end zeta_function_structure
end state_machine_mono
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence

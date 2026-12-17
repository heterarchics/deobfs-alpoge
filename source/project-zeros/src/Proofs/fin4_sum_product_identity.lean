module
public import Proofs.state_machine_expansion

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

namespace state_machine_mono

def flat_energy : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def bool_flag_fin4 : Fin 4 → Bool := ![false, false, true, true]
lemma left_inverse_state_machine_mono : ∀ s, branch_index_selector (flat_energy s) (bool_flag_fin4 s) = s := by
  decide
lemma right_inverse_state_machine_mono : ∀ v b, bool_flag_fin4 (branch_index_selector v b) = b := by
  decide

section h_section_12
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def decomposition_property_state_machine_mono (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = nth_element (m none · = 1) d k) ∧ ∀ b j, u b j = nth_element (m (some b) · = 1) d (ε b j)

lemma sum_product_identity (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (of_submodule (∀ v, decomposition_property_state_machine_mono ε m (d v) L fun b => u (branch_index_selector v b)) : valuation_and_derivative_properties) =
      of_submodule (mask_deterministic m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_unique_exists (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, decomposition_property_state_machine_mono ε m (d v) p.1 fun b => p.2 (branch_index_selector v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' boolean_component_weight
    · exact (conditional_eval_agreement_iff (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change branch_index_selector v b = branch_index_selector v' b at boolean_component_weight
      refine (conditional_eval_agreement_iff (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [boolean_component_weight] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => nth_element (m none · = 1) (d 0) k,
      fun s j => nth_element (m (some (bool_flag_fin4 s)) · = 1) (d (flat_energy s)) (ε (bool_flag_fin4 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (conditional_eval_agreement_iff (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := left_inverse_state_machine_mono (branch_index_selector v b)
      simp only [right_inverse_state_machine_mono] at hs ⊢
      exact (conditional_eval_agreement_iff (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (flat_energy s)).2 (bool_flag_fin4 s) j
      simpa only [left_inverse_state_machine_mono] using this

lemma sum_product_with_T_identity (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → valuation_and_derivative_properties) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, of_submodule (decomposition_property_state_machine_mono ε m d L fun b => u (branch_index_selector v b)) * T v d =
      ∑ d : Fin 4 → J → F, of_submodule (mask_deterministic m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (of_submodule (decomposition_property_state_machine_mono ε m d L fun b => u (branch_index_selector v b)) : valuation_and_derivative_properties) * T v d =
        ∑ d : Fin 4 → J → F, of_submodule (∀ v, decomposition_property_state_machine_mono ε m (d v) L fun b => u (branch_index_selector v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sum_prod_distrib_finite]
    simp only [Finset.prod_mul_distrib, indicator_prod_eq_forall]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_product_identity ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end h_section_12

def pair_equiv_fin_mul (x w : ℕ) (b : Bool) : index_pair_type_circuit_complexity_encoding x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma pair_equiv_fin_mul_false {x w : ℕ} (j : index_pair_type_circuit_complexity_encoding x w) : (pair_equiv_fin_mul x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma pair_equiv_fin_mul_true {x w : ℕ} (j : index_pair_type_circuit_complexity_encoding x w) : (pair_equiv_fin_mul x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def quotient_valid_sections (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma quotient_valid_sections.unique_c {w c c' P : ℕ} (h : quotient_valid_sections w c P) (h' : quotient_valid_sections w c' P) : c = c' := by
  have key : ∀ {a b}, quotient_valid_sections w a P → quotient_valid_sections w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma sum_partition_indicator {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (of_submodule (quotient_valid_sections w c P) : valuation_and_derivative_properties) = 1 := by
  rw [sum_indicator_unique_exists (p := True) (fun _ _ => trivial), prop_to_field_indicator_true]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : quotient_valid_sections w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.unique_c hc)⟩

namespace zeta_measure_structure
variable {E bool_prod_fin_succ2 Y closed_ball_in_X evaluation_construction_data : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype bool_prod_fin_succ2] [Fintype evaluation_construction_data] (S : zeta_measure_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y)
  {x w N : ℕ} (i : ℕ) (Q : bool_prod_fin_succ2 → ℕ → Prop) (q : closed_ball_in_X × evaluation_construction_data ⊕ Fin N ↪ Fin w)

def scaled_cycle (c : ℕ) (v : Fin 4) (cd : closed_ball_in_X → evaluation_construction_data → F) (L : Fin N → F) (y : closed_ball_in_X → Y → F) (u : Bool → index_pair_type_circuit_complexity_encoding (x + 1) w → F) :
    valuation_and_derivative_properties := of_submodule (S.vanishing_ideal_cone_geometry Q cd ∧ quotient_valid_sections w c (wt (S.global_mask cd (some false)))) *
  ∑ d : closed_ball_in_X × E → F, of_submodule (decomposition_property_state_machine_mono (pair_equiv_fin_mul (x + 1) w) (S.global_mask cd) d L u) * S.swap_limit i v cd y d

def ring (e : closed_ball_in_X × Y → index_pair_type_circuit_complexity_encoding x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) : valuation_and_derivative_properties :=
  of_submodule (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.scaled_cycle i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : closed_ball_in_X × Y → index_pair_type_circuit_complexity_encoding x w}
lemma ring_coefficient_uniqueness {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → quotient_valid_sections w c (wt (S.global_mask (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).unique_c hc)

lemma ring_right_component_vanishes (hm : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul hd)).2 b j).trans (conditional_eval_zero_beyond_weight ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [pair_equiv_fin_mul_false]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [pair_equiv_fin_mul_true]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma ring_product_expansion (hw : 0 < w)
    (hm : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, wt (S.global_mask cd (some false)) + wt (S.global_mask cd (some true)) ≤ x * w)
    (hN : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, S.vanishing_ideal_cone_geometry Q cd → wt (S.global_mask cd none) ≤ N) (X : Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (branch_index_selector v p.1) p.2)) =
    S.product_eval i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (branch_index_selector v p.1) p.2)) =
        of_submodule (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (of_submodule (S.vanishing_ideal_cone_geometry Q (fun b k => θ (q (.inl (b, k)))) ∧
              quotient_valid_sections w c (wt (S.global_mask (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, of_submodule (decomposition_property_state_machine_mono (pair_equiv_fin_mul (x + 1) w)
              (S.global_mask fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (branch_index_selector v b)) *
                S.swap_limit i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [zeta_measure_structure.ring, zeta_measure_structure.scaled_cycle, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, indicator_prod_eq_forall, forall_const]
  have key : ∀ cd : closed_ball_in_X → evaluation_construction_data → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      of_submodule (S.vanishing_ideal_cone_geometry Q cd ∧ quotient_valid_sections w c (wt (S.global_mask cd (some false)))) *
        ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v, ∑ d, of_submodule (decomposition_property_state_machine_mono (pair_equiv_fin_mul (x + 1) w) (S.global_mask cd) d L
          fun b => u (branch_index_selector v b)) * S.swap_limit i v cd (fun b r => X (v, e (b, r))) d =
      of_submodule (S.vanishing_ideal_cone_geometry Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.vanishing_ideal_cone_geometry Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.global_mask cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [positive_eq_one hA, one_mul, term_product_expansion_state_machine_expansion_3, ← sum_product_with_T_identity (pair_equiv_fin_mul (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [sum_partition_indicator hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, prop_to_field_indicator_false, zero_mul, Finset.sum_const_zero]
  rw [zeta_measure_structure.product_eval, ← (Equiv.curry closed_ball_in_X evaluation_construction_data F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => sum_extend_by_default (K := valuation_and_derivative_properties) (0 : F) q q.injective fun a =>
    of_submodule (S.vanishing_ideal_cone_geometry Q (fun b k => a (.inl (b, k))) ∧ quotient_valid_sections w c (wt (S.global_mask (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v, ∑ d, of_submodule (decomposition_property_state_machine_mono (pair_equiv_fin_mul (x + 1) w) (S.global_mask fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (branch_index_selector v b)) *
          S.swap_limit i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, sum_split_sum_type_circuit_complexity_encoding_2]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma ring_evaluation_bound [V : Val] (hS : S.valuation_compatibility_state_machine_expansion V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card closed_ball_in_X + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (closed_ball_in_X × E) + (x + 1) * w ≤ Z) (h4 : card (closed_ball_in_X × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    expressible_by_small_circuit (10 ^ 6 * (card bool_prod_fin_succ2 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), depends_on_single_coord fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := universal_quantifier_measure_bound (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w)
      measurable_ternary_op l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := conjunction_measure_additive
    (of_state_machine_expansion_2 hS (cd := fun (y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (extend_satisfying_assignment (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (exists_assignment_detecting_property (a := fun (z : (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w) ⊕ closed_ball_in_X × E → F) p => z (.inr p))
        (fun p => lit _) (quotient_valid_sections w c)))
  have two_pow_le_ack_three := extend_satisfying_assignment (hS.mask none)
    (cd := fun (z : (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w) ⊕ closed_ball_in_X × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (exists_assignment_matching_output (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have pow_four_le_two_pow := universal_quantifier_measure_bound (J := Bool) fun b => extend_satisfying_assignment (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w) ⊕ closed_ball_in_X × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (exists_assignment_matching_output (pair_equiv_fin_mul (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have primrec2_const_second := of_state_machine_expansion_3 hS
    (cd := fun (z : (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w) ⊕ closed_ball_in_X × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine expressible_by_small_circuit.mono (p1.mul (p2.mul (measurable_sum_elim ((conjunction_measure_additive two_pow_le_ack_three pow_four_le_two_pow).mul primrec2_const_second)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 two_pow_le_ack_three pow_four_le_two_pow primrec2_const_second
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have a_le_t_minus_invR_times_J_with_Q := Nat.mul_le_mul_left (card bool_prod_fin_succ2 + 1) (h1.trans a3)
  have ackermann_bound_by_A : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have iterate_ack_four_le_ack_six := Nat.zero_le (card bool_prod_fin_succ2 * Z * T)
  linarith
end zeta_measure_structure
end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding

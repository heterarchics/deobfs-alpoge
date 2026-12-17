module

public import Proofs.coloring_constraint_consistency
public import Proofs.group_permutation_cost

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D good_points_density X Λ W : Type} [Fintype D] [Fintype good_points_density] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev bool_prod_fin_succ2 (D good_points_density : Type) := D × sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density

section cells
variable (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin z → Λ) (g : quadruple_with_auxiliary_type D good_points_density)
def four_element_fin_vector : Fin 4 → Fin z → Λ := ![cl (place_indicator_w0 g) false, cl (map_quadruple_to_restricted_triple_inr g) false, cl (place_indicator_w0 g) true, cl (map_quadruple_to_restricted_triple_inr g) true]
def linear_bound_coefficient (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  four_element_fin_vector cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - quarter_min s * 4)))
def select_fin4_from_bool (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![four_element_index (!b) false false, four_element_index (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev number_field_discriminant_height_bounds (D good_points_density Λ : Type) (z : ℕ) := Λ ⊕ (quadruple_with_auxiliary_type D good_points_density × Fin 4) × Bool × Fin z
def state_constructor (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : number_field_discriminant_height_bounds D good_points_density Λ z :=
  let v := select_fin4_from_bool b p t
  let u := cond t (.inl (linear_bound_coefficient cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (four_element_fin_vector cl g v j), .inl (four_element_fin_vector cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin z → Λ) (n : bool_prod_fin_succ2 D good_points_density → X → ℕ)
def pair_map_group_permutation_cost_bounds (g : quadruple_with_auxiliary_type D good_points_density) (v : Fin 4) (o : X) : X × sum_type_with_bool_pair D good_points_density := (perm_four_tuple π g v o, shifted_finsupp_construction g v)
lemma injection_of_pi_g (g : quadruple_with_auxiliary_type D good_points_density) (v) : (pair_map_group_permutation_cost_bounds π g v).Injective := by
  exact fun x y h => (perm_four_tuple π g v).injective (congrArg Prod.fst h)
def count_pair (o : X) (g : quadruple_with_auxiliary_type D good_points_density) : ℕ × ℕ := (n (place_indicator_w0 g) o, n (map_quadruple_to_restricted_triple_inr g) o)
def shift_erase (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) : Prop :=
  (∀ (k : restricted_triple_subtype D good_points_density) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (place_indicator_w0 g) o - quarter_min (count_pair n o g) * 4 →
      a (pair_map_group_permutation_cost_bounds π g 0 o) (four_element_fin_vector cl g 0 j) = a (pair_map_group_permutation_cost_bounds π g 2 o) (four_element_fin_vector cl g 2 j)) ∧
    ∀ j : Fin z, j < n (map_quadruple_to_restricted_triple_inr g) o - quarter_min (count_pair n o g) * 4 →
      a (pair_map_group_permutation_cost_bounds π g 1 o) (four_element_fin_vector cl g 1 j) = a (pair_map_group_permutation_cost_bounds π g 3 o) (four_element_fin_vector cl g 3 j)
def feasible_set_def (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) (g : quadruple_with_auxiliary_type D good_points_density) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  eval_color_at_index (linear_bound_coefficient cl g (count_pair n o g)) j fun v => a (pair_map_group_permutation_cost_bounds π g v o)

variable {π cl n}
lemma fin_index_split {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega),
    fun p hp => H _ ((Nat.mod_le _ _).trans_lt (by omega))⟩,
    fun ⟨H1, H2⟩ j hj => if h : (j : ℕ) < a - m then H1 j h else ?_⟩
  convert H2 (j - (a - m)) (by omega)
  ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
lemma block_decomposition_quantifier {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) := by
  refine ⟨fun H j hj r => H _ (by omega), fun H p hp => ?_⟩
  have := H ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  simpa [Nat.mod_add_div] using this
lemma bound_on_shift_function (o : X) (g : quadruple_with_auxiliary_type D good_points_density) :
    quarter_min (count_pair n o g) * 4 ≤ n (place_indicator_w0 g) o ∧ quarter_min (count_pair n o g) * 4 ≤ n (map_quadruple_to_restricted_triple_inr g) o := by
  exact le_min_iff.mp (times_four_le_min _)

lemma agreement_iff_symmetry_condition (hn : ∀ k o, n k o ≤ z) (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    shift_erase π cl n a ∧ ∀ u : (quadruple_with_auxiliary_type D good_points_density × X) × Fin z, u.2 < quarter_min (count_pair n u.1.2 u.1.1) →
      feasible_set_def π cl n a u.1.1 u.1.2 u.2 0 = feasible_set_def π cl n a u.1.1 u.1.2 u.2 2 ∧
      feasible_set_def π cl n a u.1.1 u.1.2 u.2 1 = feasible_set_def π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [sum_elim_bijective.surjective.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr, shift_erase, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans (Iff.trans (forall_congr' fun g =>
    forall_and.symm.trans (Iff.trans (forall_congr' fun o => ?_) forall_and)) forall_and))
  obtain ⟨h0, h1⟩ := bound_on_shift_function (n := n) o g
  have hc : quarter_min (count_pair n o g) ≤ z := by have := hn (place_indicator_w0 g) o; omega
  rw [fin_index_split h0 (hn _ _), fin_index_split h1 (hn _ _), and_and_and_comm]
  simp only [block_decomposition_quantifier hc, funext_iff, imp_and, forall_and]
  rfl

abbrev galois_orbit_finiteness_2 (D good_points_density Λ : Type) (z : ℕ) := (sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density) × number_field_discriminant_height_bounds D good_points_density Λ z
variable (cl) in
def extended_state_from_m (m : restricted_triple_subtype D good_points_density → ℕ) (b b' : Bool) (k : restricted_triple_subtype D good_points_density) (p : Fin 5) : tangent_cone_condition z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  (if p = 0 then m (flip_pair_components b b' k) else 0, (false, true), fun t j =>
    (cond t (swap_flag b' k.1.2.2, k.1.2.2) (swap_flag b k.1.2.1, k.1.2.1), .inl (cl (flip_pair_components b b' k) t j)))
variable (cl) in
def indexed_tuple_construction (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (b : Bool) (g : quadruple_with_auxiliary_type D good_points_density) (p : Fin 5) : tangent_cone_condition z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  (component_map b (μ (conditional_mid b p g)) p, sd b p, fun t j =>
    ((shifted_finsupp_construction (conditional_mid b p g) (select_fin4_from_bool b p t), swap_flag b (shifted_finsupp_construction (conditional_mid b p g) (select_fin4_from_bool b p t))),
      state_constructor cl (conditional_mid b p g) b (μ (conditional_mid b p g)).1 p t j))
variable (π cl n) in
def norm_cone_card_bound (μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (op : X → Bool) (q : restricted_triple_subtype D good_points_density ⊕ quadruple_with_auxiliary_type D good_points_density) (p : Fin 5) (o : X) :
    tangent_cone_condition z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  q.elim (fun k => extended_state_from_m cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => indexed_tuple_construction cl (μ o) (op o) g p
variable (π) in
def triple_split_construction (b : Bool) (x : X × sum_type_with_bool_pair D good_points_density) : X × sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density :=
  (perm_from_sum_elim π (swap_flag b x.2) x.1, x.2, swap_flag b x.2)
variable (π cl n) in
def consistency_property (μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (op : X → Bool) (a : X × sum_type_with_bool_pair D good_points_density → number_field_discriminant_height_bounds D good_points_density Λ z → W) : Prop :=
  shift_erase π cl n (fun x l => a x (.inl l)) ∧
    ∀ g o, consistency_condition_group_permutation_cost_bounds_3 (!op o) (quarter_min (μ o g).1) ((μ o g).2 !op o) (linear_bound_coefficient cl g (μ o g).1)
    fun v l => a (pair_map_group_permutation_cost_bounds π g v o) (l.map id ((g, v), ·))

variable {μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → Bool}
lemma pairwise_balance_equivalence (hμ : ∀ o g, (μ o g).1 = count_pair n o g) (a : X → galois_orbit_finiteness_2 D good_points_density Λ z → W) :
    (∀ q o p (j : Fin z), j < (norm_cone_card_bound π cl n μ op q p o).1 →
      a (perm_action_def π q (norm_cone_card_bound π cl n μ op q p o).2.1.1 o) ((norm_cone_card_bound π cl n μ op q p o).2.2 false j) =
        a (perm_action_def π q (norm_cone_card_bound π cl n μ op q p o).2.1.2 o) ((norm_cone_card_bound π cl n μ op q p o).2.2 true j)) ↔
    consistency_property π cl n μ op fun x l => a (triple_split_construction π (op x.1) x).1 ((triple_split_construction π (op x.1) x).2, l) := by
  rw [Sum.forall, consistency_property, shift_erase, and_assoc]
  refine and_congr ?_ ?_
  · refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    refine Iff.trans ?_ (conditional_flip_involutive (op o) fun d => op (π d o)).surjective.forall.symm
    simp [Fin.forall_fin_succ, flip_pair_components, perm_action_def, norm_cone_card_bound, extended_state_from_m, triple_split_construction]
  · refine Iff.trans ?_ ((forall_congr' fun g => forall_and).trans forall_and)
    refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    rw [forall_swap, forall_congr' fun p => (is_involutive (op o) p).surjective.forall, forall_swap]
    refine forall_congr' fun g => ?_
    simp only [norm_cone_card_bound, indexed_tuple_construction, Sum.elim_inr, is_involutive _ _ g, consistency_condition_group_permutation_cost_bounds_3]
    cases hb : op o <;>
      simp [hb, hμ, Fin.forall_fin_succ, conditional_mid, sd, select_fin4_from_bool, shifted_finsupp_construction, perm_four_tuple, perm_action_def, perm_from_sum_elim, place_indicator_w0, map_quadruple_to_restricted_triple_inr, state_constructor, four_element_index, component_map, triple_split_construction,
        pair_map_group_permutation_cost_bounds, count_pair] <;> simp [swap_flag] <;> tauto

lemma sum_decomposition_over_index_set {M : Type} [AddCommMonoid M] (f : bool_prod_fin_succ2 D good_points_density → M) :
    ∑ k, f k = ∑ k : restricted_triple_subtype D good_points_density, f k + (∑ g, f (place_indicator_w0 g) + ∑ g, f (map_quadruple_to_restricted_triple_inr g)) := by
  simp [← sum_elim_bijective.sum_comp f]

lemma branch_count_bounded_by_two_K {K : ℕ} (hμ : ∀ o g, (μ o g).1 = count_pair n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * quarter_min (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (norm_cone_card_bound π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [norm_cone_card_bound, Sum.elim_inl, extended_state_from_m]
    split_ifs
    exacts [(hn _ o).trans (by omega), Nat.zero_le _]
  · simp only [norm_cone_card_bound, Sum.elim_inr, indexed_tuple_construction]
    generalize conditional_mid (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := times_four_le_min (μ o g').1
    have := hn (place_indicator_w0 g') o; have := hn (map_quadruple_to_restricted_triple_inr g') o
    fin_cases p <;> simp [component_map, hμ, count_pair] at h1 h2 ⊢ <;> omega

lemma triple_sum_first_component_bound (hμ : ∀ o g, (μ o g).1 = count_pair n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * quarter_min (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (norm_cone_card_bound π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  have := sum_le_sum fun g (_ : g ∈ univ) =>
    show ∑ p, component_map (op o) (μ o g) p ≤ 3 * (n (place_indicator_w0 g) o + n (map_quadruple_to_restricted_triple_inr g) o) by
      have h1 := hr o g (!op o); have h2 := times_four_le_min (μ o g).1
      simp [Fin.sum_univ_five, component_map, hμ, count_pair] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ =>
    (is_involutive (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [Fintype.sum_sum_type, sum_decomposition_over_index_set,
    ← (conditional_flip_involutive (op o) fun d => op (π d o)).bijective.sum_comp fun k : restricted_triple_subtype D good_points_density => n k o]
  simp [norm_cone_card_bound, extended_state_from_m, indexed_tuple_construction]; omega

abbrev summand_weight (q : restricted_triple_subtype D good_points_density ⊕ quadruple_with_auxiliary_type D good_points_density) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma weighted_squared_sum_identity_group_permutation_cost_bounds (o : X) : ∑ q, (∑ p, ((norm_cone_card_bound π cl n μ op q p o).step_filtration_upper : ℝ)) ^ 2 / summand_weight q =
    (∑ k : restricted_triple_subtype D good_points_density, (n k o : ℝ) ^ 2) / 640 + score_function (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type, score_function, sum_div, sum_div]
  congr 1
  simp [norm_cone_card_bound, extended_state_from_m, tangent_cone_condition.step_filtration_upper]
  exact (conditional_flip_involutive (op o) fun d => op (π d o)).bijective.sum_comp
    fun k : restricted_triple_subtype D good_points_density => (n k o : ℝ) ^ 2 / 640

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds

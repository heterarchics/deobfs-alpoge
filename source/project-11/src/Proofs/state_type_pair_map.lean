module

public import Proofs.group_permutation_cost_bounds
public import Proofs.permutation_cost_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D good_points_density X Λ W : Type} [Fintype D] [Fintype good_points_density] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev bool_prod_fin_succ2 (D good_points_density : Type) := D × sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density

section cells
variable (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin z → Λ) (g : quadruple_with_auxiliary_type D good_points_density)
def four_element_fin_vector : Fin 4 → Fin z → Λ := ![cl (map_quadruple_to_restricted_triple_inl g) false, cl (map_quadruple_to_restricted_triple_inr g) false, cl (map_quadruple_to_restricted_triple_inl g) true, cl (map_quadruple_to_restricted_triple_inr g) true]
def shifted_cl_index (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := four_element_fin_vector cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - span_2 s * 4)))
def select_fin4_from_bool (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![four_element_index (!b) false false, four_element_index (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev number_field_discriminant_height_bounds (D good_points_density Λ : Type) (z : ℕ) := Λ ⊕ (quadruple_with_auxiliary_type D good_points_density × Fin 4) × Bool × Fin z
def state_constructor (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : number_field_discriminant_height_bounds D good_points_density Λ z :=
  let v := select_fin4_from_bool b p t
  let u := cond t (.inl (shifted_cl_index cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (four_element_fin_vector cl g v j), .inl (four_element_fin_vector cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : bool_prod_fin_succ2 D good_points_density → Bool → Fin z → Λ) (n : bool_prod_fin_succ2 D good_points_density → X → ℕ)
def pair_map_group_permutation_cost_bounds (g : quadruple_with_auxiliary_type D good_points_density) (v : Fin 4) (o : X) : X × sum_type_with_bool_pair D good_points_density := (perm_four_tuple π g v o, product_gaussian_measure g v)
lemma pair_map_injective (g : quadruple_with_auxiliary_type D good_points_density) (v) : (pair_map_group_permutation_cost_bounds π g v).Injective := fun _ _ h => (perm_four_tuple π g v).injective (congrArg Prod.fst h)
def count_pair (o : X) (g : quadruple_with_auxiliary_type D good_points_density) : ℕ × ℕ := (n (map_quadruple_to_restricted_triple_inl g) o, n (map_quadruple_to_restricted_triple_inr g) o)
def lower_step_map (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) : Prop :=
  (∀ (k : restricted_triple_subtype D good_points_density) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (map_quadruple_to_restricted_triple_inl g) o - span_2 (count_pair n o g) * 4 →
      a (pair_map_group_permutation_cost_bounds π g 0 o) (four_element_fin_vector cl g 0 j) = a (pair_map_group_permutation_cost_bounds π g 2 o) (four_element_fin_vector cl g 2 j)) ∧
    ∀ j : Fin z, j < n (map_quadruple_to_restricted_triple_inr g) o - span_2 (count_pair n o g) * 4 →
      a (pair_map_group_permutation_cost_bounds π g 1 o) (four_element_fin_vector cl g 1 j) = a (pair_map_group_permutation_cost_bounds π g 3 o) (four_element_fin_vector cl g 3 j)
def feasible_set_def (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) (g : quadruple_with_auxiliary_type D good_points_density) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  eval_column_entry (shifted_cl_index cl g (count_pair n o g)) j fun v => a (pair_map_group_permutation_cost_bounds π g v o)

variable {π cl n}
lemma index_split_lemma {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma mod4_decomposition_lemma {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma count_bound_lemma (o : X) (g : quadruple_with_auxiliary_type D good_points_density) : span_2 (count_pair n o g) * 4 ≤ n (map_quadruple_to_restricted_triple_inl g) o ∧ span_2 (count_pair n o g) * 4 ≤ n (map_quadruple_to_restricted_triple_inr g) o :=
  le_min_iff.1 (quarter_min_bound (count_pair n o g))

lemma consistency_equivalence (hn : ∀ k o, n k o ≤ z) (a : X × sum_type_with_bool_pair D good_points_density → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (perm_cond_apply π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (perm_cond_apply π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    lower_step_map π cl n a ∧ ∀ u : (quadruple_with_auxiliary_type D good_points_density × X) × Fin z, u.2 < span_2 (count_pair n u.1.2 u.1.1) →
      feasible_set_def π cl n a u.1.1 u.1.2 u.2 0 = feasible_set_def π cl n a u.1.1 u.1.2 u.2 2 ∧
      feasible_set_def π cl n a u.1.1 u.1.2 u.2 1 = feasible_set_def π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [comparison_network_bijection.surjective.forall, Sum.forall, Sum.forall, lower_step_map, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := quadruple_with_auxiliary_type D good_points_density × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := count_bound_lemma (n := n) o g
  have k' : span_2 (count_pair n o g) ≤ z := by have := hn (map_quadruple_to_restricted_triple_inl g) o; omega
  refine (and_congr (index_split_lemma k.1 (hn ..) _) (index_split_lemma k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [mod4_decomposition_lemma k', mod4_decomposition_lemma k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev galois_orbit_finiteness_2 (D good_points_density Λ : Type) (z : ℕ) := (sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density) × number_field_discriminant_height_bounds D good_points_density Λ z
variable (cl) in
def extended_state_from_m (m : restricted_triple_subtype D good_points_density → ℕ) (b b' : Bool) (k : restricted_triple_subtype D good_points_density) (p : Fin 5) : bounded_by_m z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  (if p = 0 then m (flip_pair_components b b' k) else 0, (false, true), fun t j =>
    (cond t (swap_flag b' k.1.2.2, k.1.2.2) (swap_flag b k.1.2.1, k.1.2.1), .inl (cl (flip_pair_components b b' k) t j)))
variable (cl) in
def extended_state_from_mu (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (b : Bool) (g : quadruple_with_auxiliary_type D good_points_density) (p : Fin 5) : bounded_by_m z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  (safe_pair_index b (μ (conditional_mid b p g)) p, sd b p, fun t j =>
    ((product_gaussian_measure (conditional_mid b p g) (select_fin4_from_bool b p t), swap_flag b (product_gaussian_measure (conditional_mid b p g) (select_fin4_from_bool b p t))), state_constructor cl (conditional_mid b p g) b (μ (conditional_mid b p g)).1 p t j))
variable (π cl n) in
def build_step_result (μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (op : X → Bool) (q : restricted_triple_subtype D good_points_density ⊕ quadruple_with_auxiliary_type D good_points_density) (p : Fin 5) (o : X) : bounded_by_m z (galois_orbit_finiteness_2 D good_points_density Λ z) :=
  q.elim (fun k => extended_state_from_m cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => extended_state_from_mu cl (μ o) (op o) g p
variable (π) in
def pair_update_group_permutation_cost_bounds (b : Bool) (x : X × sum_type_with_bool_pair D good_points_density) : X × sum_type_with_bool_pair D good_points_density × sum_type_with_bool_pair D good_points_density := (perm_from_sum_elim π (swap_flag b x.2) x.1, x.2, swap_flag b x.2)
variable (π cl n) in
def invariant_predicate (μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (op : X → Bool) (a : X × sum_type_with_bool_pair D good_points_density → number_field_discriminant_height_bounds D good_points_density Λ z → W) : Prop :=
  lower_step_map π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, consistency_conditions (!op o) (span_2 (μ o g).1) ((μ o g).2 !op o) (shifted_cl_index cl g (μ o g).1)
    fun v l => a (pair_map_group_permutation_cost_bounds π g v o) (l.map id ((g, v), ·))

variable {μ : X → quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation} {op : X → Bool}
lemma invariant_equivalence (hμ : ∀ o g, (μ o g).1 = count_pair n o g) (a : X → galois_orbit_finiteness_2 D good_points_density Λ z → W) :
    (∀ q o p (j : Fin z), j < (build_step_result π cl n μ op q p o).1 →
      a (perm_from_sum_and_group π q (build_step_result π cl n μ op q p o).2.1.1 o) ((build_step_result π cl n μ op q p o).2.2 false j) =
        a (perm_from_sum_and_group π q (build_step_result π cl n μ op q p o).2.1.2 o) ((build_step_result π cl n μ op q p o).2.2 true j)) ↔
    invariant_predicate π cl n μ op fun x l => a (pair_update_group_permutation_cost_bounds π (op x.1) x).1 ((pair_update_group_permutation_cost_bounds π (op x.1) x).2, l) := by
  rw [invariant_predicate, lower_step_map, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(flip_pair_involutive (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, flip_pair_components, perm_from_sum_and_group, build_step_result, extended_state_from_m, pair_update_group_permutation_cost_bounds]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (permute_group_element_involutive (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [build_step_result, extended_state_from_mu, Sum.elim_inr, permute_group_element_involutive _ _ g, hμ, consistency_conditions]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, conditional_mid, sd, select_fin4_from_bool, product_gaussian_measure, perm_four_tuple, perm_from_sum_and_group, perm_from_sum_elim, map_quadruple_to_restricted_triple_inl, map_quadruple_to_restricted_triple_inr, state_constructor, four_element_index, safe_pair_index, pair_update_group_permutation_cost_bounds, pair_map_group_permutation_cost_bounds, count_pair] <;>
      simp [swap_flag] <;> tauto

lemma sum_decomposition_group_permutation_cost_bounds {M : Type} [AddCommMonoid M] (f : bool_prod_fin_succ2 D good_points_density → M) :
    ∑ k, f k = ∑ k : restricted_triple_subtype D good_points_density, f k + (∑ g, f (map_quadruple_to_restricted_triple_inl g) + ∑ g, f (map_quadruple_to_restricted_triple_inr g)) := by
  rw [← comparison_network_bijection.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma step_result_bound {K : ℕ} (hμ : ∀ o g, (μ o g).1 = count_pair n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * span_2 (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (build_step_result π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (flip_pair_components (op o) (op (π k.1.1 o)) k) o
    simp only [build_step_result, extended_state_from_m, Sum.elim_inl]; split_ifs <;> omega
  · simp only [build_step_result, extended_state_from_mu, Sum.elim_inr]
    generalize conditional_mid _ _ _ = g
    have a := count_bound_lemma (n := n) o g; have b := hr o g !op o; have := hn (map_quadruple_to_restricted_triple_inl g) o; have := hn (map_quadruple_to_restricted_triple_inr g) o
    fin_cases p <;> simp [safe_pair_index, hμ, count_pair] at a b ⊢ <;> omega

lemma total_step_bound (hμ : ∀ o g, (μ o g).1 = count_pair n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * span_2 (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (build_step_result π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_decomposition_group_permutation_cost_bounds, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (flip_pair_involutive (op o) fun k => op (π k o)).bijective.sum_comp fun k : restricted_triple_subtype D good_points_density => n k o]
    simp [build_step_result, extended_state_from_m]; omega
  · simp only [build_step_result, extended_state_from_mu, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (permute_group_element_involutive (op o) p).bijective.sum_comp fun g =>
      safe_pair_index (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := count_bound_lemma (n := n) o g; have b := hr o g !op o
    simp [safe_pair_index, hμ, count_pair, Fin.sum_univ_five] at a b ⊢; omega

abbrev summand_weight (q : restricted_triple_subtype D good_points_density ⊕ quadruple_with_auxiliary_type D good_points_density) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma weighted_sum_identity_group_permutation_cost_bounds (o : X) : ∑ q, (∑ p, ((build_step_result π cl n μ op q p o).step_filtration_upper : ℝ)) ^ 2 / summand_weight q =
    (∑ k : restricted_triple_subtype D good_points_density, (n k o : ℝ) ^ 2) / 640 + total_cost_group_permutation_cost_bounds (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (flip_pair_involutive (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [bounded_by_m.step_filtration_upper, build_step_result, extended_state_from_m]
  · rw [total_cost_group_permutation_cost_bounds, sum_div]; rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds

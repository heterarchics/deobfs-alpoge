module
public import Proofs.rank_counting_witness
public import Proofs.permutation_cycle_coloring
public import Proofs.circuit_complexity_encoding_8

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

variable {J coproduct_type Kg : Type} [Fintype J]

def step_function_combinatorial_witness_bounds (d : J → Bool ⊕ coproduct_type → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def def_bool_selector (d : J → Bool ⊕ coproduct_type → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def def_sum_selector (w : ℕ) (d : J → Bool ⊕ coproduct_type → F) (z : J × Bool) : coproduct_type ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then inv_fun_decode w (cond z.2 1 0) i else inv_fun_decode w (fintype_index z.1 + 2) i

lemma existence_of_good_permutation {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ coproduct_type → F} {π : J → J} (h : bounded_error_existence d π) :
    involution_properties (def_sum_selector w d) (def_bool_selector d) (step_function_combinatorial_witness_bounds d π) := by
  obtain ⟨total_variation_distance, htv⟩ : ∃ total_variation_distance : J × Bool → ℕ,
      ∀ z, total_variation_distance z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else fintype_index z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, total_variation_distance z < 2 ^ w := by
    intro z
    have := lt_card z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, def_sum_selector w d z = Sum.elim (fun k => d z.1 (.inr k)) (inv_fun_decode w (total_variation_distance z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [def_sum_selector, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have extend_apply_eq : ∀ x y, def_sum_selector w d x = def_sum_selector w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ total_variation_distance x = total_variation_distance y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← binary_inverse_left (hlt x), ← binary_inverse_left (hlt y)]
      exact congrArg fin_function_fin_equiv_combinatorics (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold involution_properties
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [extend_apply_eq, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases independent_x : d i (.inl true) = 1 <;> by_cases transition_matrix_e7_padic_matrix_and_dense_action : d j (.inl true) = 1 <;>
    simp only [def_bool_selector, step_function_combinatorial_witness_bounds, independent_x, transition_matrix_e7_padic_matrix_and_dense_action, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact independent_x
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have h_m_le_j := hm j
    simp only [compatible_pair_circuit_complexity_encoding, independent_x, transition_matrix_e7_padic_matrix_and_dense_action, true_and] at h_m_le_j
    constructor
    · rintro ⟨⟨ht, rfl⟩, kernel_nonzero_2⟩
      rcases h_m_le_j.1 ht with rfl | rfl
      · exact absurd rfl kernel_nonzero_2
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨h_m_le_j.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact independent_x).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at transition_matrix_e7_padic_matrix_and_dense_action
      exact absurd hpi transition_matrix_e7_padic_matrix_and_dense_action
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at transition_matrix_e7_padic_matrix_and_dense_action
      exact absurd transition_matrix_e7_padic_matrix_and_dense_action independent_x
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := injective_combinatorial_witness_bounds (by omega : fintype_index i = fintype_index j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma shift_preserves_property_combinatorial_witness_bounds {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, fin_function_fin_equiv_combinatorics (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    involution_properties (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold involution_properties
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      fin_function_fin_equiv_combinatorics (fun i : Fin w => p x i.succ) = fin_function_fin_equiv_combinatorics (fun i => p y i.succ) := encoding_injective_combinatorics.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := encode_cons_decompose (p x)
  have hy := encode_cons_decompose (p y)
  rw [hp] at hx hy
  have embed_single_coord := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma bounded_subset_cardinality {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have kernel_nonzero_2 : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => kernel_nonzero_2 v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype coproduct_type] [Fintype Kg]

def def_reindex_slice (c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype coproduct_type] in
lemma weight_equality_characterization (c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) (i j : J) : fin_function_fin_equiv_combinatorics (def_reindex_slice c i) = fin_function_fin_equiv_combinatorics (def_reindex_slice c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [encoding_injective_combinatorics.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [def_reindex_slice] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [def_reindex_slice] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [def_reindex_slice, h1, h2]

def def_pair_to_nat (z : J × Bool) : ℕ := cond z.2 (card J) 0 + fintype_index z.1
lemma index_map_injective_combinatorial_witness_bounds : (def_pair_to_nat : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := lt_card i
  have hj := lt_card j
  cases a <;> cases b <;> simp only [def_pair_to_nat, Bool.cond_true, Bool.cond_false] at h
  · rw [injective_combinatorial_witness_bounds (by omega : fintype_index i = fintype_index j)]
  · omega
  · omega
  · rw [injective_combinatorial_witness_bounds (by omega : fintype_index i = fintype_index j)]
lemma index_map_bounded (z : J × Bool) : def_pair_to_nat z < 2 * card J := by
  have := lt_card z.1
  cases h : z.2 <;> simp [def_pair_to_nat, h] <;> omega

lemma beta_T_bounds {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma parity_split_lemma {σ : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) x / 2 =
      u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) y / 2 ∧
      u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) x % 2 ≠
      u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (def_reindex_slice c z.1) * 2 ^ (σ + 2) + def_pair_to_nat z) y % 2 ↔ y = ν c x) :
    matroid_structure_entropy_decomposition_determinant_4 (fun x : J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J → F => bounded_error_existence (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card coproduct_type + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      implies_next (step_function_combinatorial_witness_bounds (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := beta_T_bounds left_kernel_of_one_minus_eps
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, def_pair_to_nat y < 2 ^ (σ + 2) := fun y => (index_map_bounded y).trans hr.1
  have h1 := universal_quantifier_measure_bound (ι := (J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      def_bool_selector (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    measurable_ternary_op (f := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := bounded_complexity_linear_encoding (ι := (J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX index_map_injective_combinatorial_witness_bounds hdl (k := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => def_reindex_slice (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := uniform_orbit_count_encoding (ι := (J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (coproduct_type := coproduct_type ⊕ Fin (σ + 2)) (has_unit_determinant_submatrix := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => def_sum_selector (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then inv_fun_decode (σ + 2) (cond y.2 1 0) i else inv_fun_decode (σ + 2) (fintype_index y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => step_function_combinatorial_witness_bounds (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := universal_quantifier_measure_bound (ι := (J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    measurable_ternary_op (f := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have differentiability_determinant := matroid_structure_entropy_decomposition_determinant_4.intro_2 (P := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => bounded_error_existence (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (conjunction_measure_additive h1 h2) fun _ _ => Iff.rfl
  have coeff_map_ideal_image := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => bounded_error_existence (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = def_bool_selector (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, fin_function_fin_equiv_combinatorics (fun t => z (.inr (y, .inr t))) = u0_lower_bound (fun y => fin_function_fin_equiv_combinatorics (def_reindex_slice (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + def_pair_to_nat y) y))
    (fun z hz => by
      refine ⟨?_, shift_preserves_property_combinatorial_witness_bounds (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = def_bool_selector (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact existence_of_good_permutation hr.2 hz.1) fun _ _ => Iff.rfl
  have homogeneous_ideal_membership := matroid_structure_entropy_decomposition_determinant_4.intro_2 (P := fun (z : ((J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (bounded_error_existence (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = def_bool_selector (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, fin_function_fin_equiv_combinatorics (fun t => z (.inr (y, .inr t))) = u0_lower_bound (fun y => fin_function_fin_equiv_combinatorics (def_reindex_slice (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + def_pair_to_nat y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = implies_next (step_function_combinatorial_witness_bounds (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := matroid_structure_entropy_decomposition_determinant_4.and_complexity differentiability_determinant (matroid_structure_entropy_decomposition_determinant_4.and_complexity coeff_map_ideal_image homogeneous_ideal_membership)
  have E := matroid_structure_entropy_decomposition_determinant_4.elim (P := fun x : J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J → F => bounded_error_existence (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      implies_next (step_function_combinatorial_witness_bounds (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ coproduct_type) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (implies_next (step_function_combinatorial_witness_bounds (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (def_bool_selector (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => inv_fun_decode (σ + 2) (u0_lower_bound (fun y => fin_function_fin_equiv_combinatorics (def_reindex_slice (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + def_pair_to_nat y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map⟩
        refine ⟨funext fun h_eventual_log_bound => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := h_eventual_log_bound
          · exact e1 y
          · exact eval_rename_sum_inr_eq_aeval_map y
          · exact congrFun (encode_injective_circuit_complexity_encoding_4 (e2 y)) t
        · exact (bounded_rational_projection_from_linear_map j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (eval_rename_sum_inr_eq_aeval_map (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => binary_inverse_left ((spec_index_bounded_by_r _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have reduction_coordinate_height_dichotomy : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have h_weight := Nat.mul_le_mul h7 hq
    have nonzero_weight_existence_main_implication_chains_2 := Nat.mul_le_mul reduction_coordinate_height_dichotomy hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card coproduct_type) (card Kg) σ)
  nlinarith

lemma quantize_step {σ : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J → F,
    expressible_with_equality_constraint (10 ^ 8 * card J * (card coproduct_type + card Kg + σ + 1) ^ 3) t ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold expressible_with_equality_constraint
    refine polynomial_characterization_circuit_complexity_encoding.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [of_submodule, funext_iff]
  have hr := beta_T_bounds left_kernel_of_one_minus_eps
  choose π hπ using fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => renaming_inv (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, def_pair_to_nat y < 2 ^ (σ + 2) := fun y => (index_map_bounded y).trans hr.1
  have hb : ∀ i j : J, def_pair_to_nat (i, false) < def_pair_to_nat (j, true) := by
    intro i j
    have := lt_card i
    simp only [def_pair_to_nat, Bool.cond_true, Bool.cond_false]
    omega
  choose ν h_one_le_nu h_nu_bound_2 h_growth_bound_2 using fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F =>
    pairing_involution_existence (fun j => fin_function_fin_equiv_combinatorics (def_reindex_slice c j)) index_map_injective_combinatorial_witness_bounds hdl hb
  have hpp := parity_split_lemma left_kernel_of_one_minus_eps π ν h_one_le_nu
  have h_val_lt_one_6 : expressible_by_small_circuit_val (1002 * (card J * (card coproduct_type + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => of_submodule (mf_truncation fun j k => c (j, .inl k)) := by
    refine measurable_congr_circuit_complexity_encoding (reindex_preserves_measure (complexity_bound_N_b (J := J) (coproduct_type := coproduct_type) (Kv := Empty) le_rfl left_kernel_of_one_minus_eps le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [well_typed_assignment]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have h_sum_bound_15 := matroid_structure_entropy_decomposition_determinant_4.total_index_sum (P := fun c : J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F => mf_truncation fun j k => c (j, .inl k))
    (g := fun c j => implies_next (step_function_combinatorial_witness_bounds (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    h_val_lt_one_6 (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, mono_combinatorial_witness_bounds_3 h_sum_bound_15 ?_, fun c boolean_component_weight => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have h_growth_bound_13 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n h_growth_bound_13
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [boolean_component_weight, ↓reduceIte]
  have hI := hπ c boolean_component_weight
  have hmt := existence_of_good_permutation hr.2 hI
  have h_pos_pow : ∀ z, ν c z ≠ z := fun z e => ((h_one_le_nu c z (ν c z)).2 rfl).2 (by rw [e])
  have hc_applied : Function.Involutive (ν c) := fun x =>
    ((h_one_le_nu c (ν c x) x).1 (let h := (h_one_le_nu c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have h_teich_first := involution_orbit_count_increment (fun x => hmt.phi_involutive x) hmt.phi_fixed_point_free hc_applied h_pos_pow
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : step_function_combinatorial_witness_bounds (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [step_function_combinatorial_witness_bounds, hij.1]
      have hs := (h_teich_first (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have surjective_witness := two _ _ (hact hij.1).1
      have exists_equiv_pair_condition : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (exists_equiv_pair_condition _ _).trans (congrArg _ surjective_witness.symm)
  · have cross_product_proportionality : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (fin_function_fin_equiv_combinatorics (def_reindex_slice c i) = fin_function_fin_equiv_combinatorics (def_reindex_slice c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [weight_equality_characterization]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine bounded_subset_cardinality (σ := ν c) (s := implies_next (step_function_combinatorial_witness_bounds (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      hc_applied.injective (fun z => (h_teich_first z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (cross_product_proportionality j _ hj).1 (h_nu_bound_2 c (j, false)).symm
    · intro i hi j hj hti main_theorem_conjugation_vanishing
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h_growth_bound_2 c i j ((cross_product_proportionality i j hi).2 hj) hti main_theorem_conjugation_vanishing
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function

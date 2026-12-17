module

public import Proofs.compressed_representation_bound
public import Proofs.dyadic_level_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

abbrev vector_field_and_frame_conditions (hensel_lift_structure Kv : Type) := (Bool ⊕ hensel_lift_structure) ⊕ Kv
abbrev multiplicative_action_instance {hensel_lift_structure Kv : Type} : vector_field_and_frame_conditions hensel_lift_structure Kv := .inl (.inl true)

section
variable {J P V hensel_lift_structure Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma reindex_at_image_point (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    exists_structure_with_range_property S ν v (ν i) = v i := by
  rw [exists_structure_with_range_property, Fintype.sum_eq_single i fun j hj => by
    rw [negative_eq_zero fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma reindex_at_non_image_point {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : exists_structure_with_range_property S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [negative_eq_zero fun e => h ⟨j, e⟩, zero_mul]

lemma product_ne_one_everywhere {x : P × vector_field_and_frame_conditions hensel_lift_structure Kv → F} (h : ∀ i, x (i, multiplicative_action_instance) ≠ 1) : e7_structure x = 1 :=
  positive_eq_one ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma product_invariance_under_reindex (x : J × vector_field_and_frame_conditions hensel_lift_structure Kv → F) (hS : ∀ i, S i = x (i, multiplicative_action_instance))
    (h : Set.InjOn ν {i | S i = 1}) :
    e7_structure (fun p : P × vector_field_and_frame_conditions hensel_lift_structure Kv => exists_structure_with_range_property S ν (fun i => x (i, p.2)) p.1) = e7_structure x := by
  rw [product_factorization_circuit_complexity_encoding (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((reindex_at_non_image_point (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := reindex_at_image_point h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, reindex_at_image_point h ((hS _).trans hj)]⟩⟩

lemma prod_eq_prod_if_inj_on [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → p_adic_condition) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => exists_structure_with_range_property S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact reindex_at_non_image_point (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (reindex_at_image_point h (by simpa using hi) (Y · c)).symm
end

lemma exists_bounded_compression_scheme : ∃ c, ∀ (a j k κ : ℕ) (J hensel_lift_structure Kv : Type) [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × vector_field_and_frame_conditions hensel_lift_structure Kv → F) → J₁ × vector_field_and_frame_conditions hensel_lift_structure Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, multiplicative_action_instance)) → e7_structure (Y x) = e7_structure x) ∧
      bracket_structure (c * (j + 1) ^ 2 * 2 ^ j * a * (card hensel_lift_structure + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => lift_equiv (local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, multiplicative_action_instance)))) (Y x) := by
  obtain ⟨c, hc⟩ := derivation_image
  refine ⟨60 * c + 300, fun a j k κ J hensel_lift_structure Kv _ _ _ left_kernel_of_one_minus_eps ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := left_kernel_of_one_minus_eps.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, abs_le_one_cases⟩ := hc J (vector_field_and_frame_conditions hensel_lift_structure Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, multiplicative_action_instance)) then
      fun q => exists_structure_with_range_property (fun i => x (i, multiplicative_action_instance)) (ν fun i => x (i, multiplicative_action_instance)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact product_invariance_under_reindex x (fun _ => rfl) (c2 _ hx.le)
  unfold bracket_structure
  refine expressible_by_small_circuit.mono (expressible_by_small_circuit.mul (cardinality_bound_via_compression (act := fun z i => z (.inl (i, multiplicative_action_instance)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 _) left_kernel_of_one_minus_eps ha hκ)
    (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.projection_2 (.inr (.inl ())))
    (reindex_preserves_measure abs_le_one_cases (Sum.elim (fun j => .inl (j, multiplicative_action_instance)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (equality_indicator_bound (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => depends_on_single_coord.projection_2 _)
      fun _ => (depends_on_single_coord.projection_2 (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card hensel_lift_structure + card Kv) ≤ (κ + i + 1) * (card hensel_lift_structure + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card hensel_lift_structure + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card hensel_lift_structure + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card hensel_lift_structure + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × vector_field_and_frame_conditions hensel_lift_structure Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [ite_indicator_decomposition, prop_to_field_indicator_mul, key, Sum.elim_inl, Sum.elim_inr]
    refine prop_to_field_indicator_iff ?_
    by_cases hC : local_data_structure_local_embedding_approximation_2 a κ (wt fun i => z (.inl (i, multiplicative_action_instance))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, local_data_structure_local_embedding_approximation_2.le, exists_structure_with_range_property, funext_iff, Prod.forall]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config

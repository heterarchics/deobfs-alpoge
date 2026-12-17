module

public import Proofs.tensor_decomposition_circuit

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma main_data_structure_sieve_bilinear_intersection_axioms_2.option_equiv_index_type {p : approx_params} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → p_adic_condition} {scaled_ker_projection : R → Option (ℕ × Bool)} {V : (R → F) → X → p_adic_condition} (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f scaled_ker_projection V)
    (e : X' ≃ X) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p k (fun x => f (e x)) scaled_ker_projection fun κ x => V κ (e x) := by
  unfold main_data_structure_sieve_bilinear_intersection_axioms_2 at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace name_consistent_decoding
variable {auxiliary_structure_hypotheses_transcendence_flatness_framework structure_main_conditions S tau_condition structure_equiv_lift : Type} {l : ℕ}

abbrev state_with_optional_step (S auxiliary_structure_hypotheses_transcendence_flatness_framework : Type) (l : ℕ) := Bool × S × bool_vec l ⊕ auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l

def name (nm : S → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions)) : state_with_optional_step S auxiliary_structure_hypotheses_transcendence_flatness_framework l → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions) × bool_vec l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def eval_sum_x (v : S → boolean_formula l) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) : state_with_optional_step S auxiliary_structure_hypotheses_transcendence_flatness_framework l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def invariant_function_structure (nm : S → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions)) (v : S → boolean_formula l) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) : Prop :=
  ∀ a b : state_with_optional_step S auxiliary_structure_hypotheses_transcendence_flatness_framework l, name nm a = name nm b → eval_sum_x v x a = eval_sum_x v x b

lemma sum_elim_construction_name_consistent_decoding (nm : S → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions)) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) (y : structure_main_conditions → boolean_formula l) :
    invariant_function_structure nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, eval_sum_x] <;>
    simp [← h.1]

lemma invariant_function_structure.local_data_update {nm : S → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions)} {v : S → boolean_formula l} {x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l} (h : invariant_function_structure nm v x) :
    ∃ y : structure_main_conditions → boolean_formula l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def sign_to_pair (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F) (matrix_to_complex : Option structure_main_conditions → structure_equiv_lift → F) (n : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions) × bool_vec l) :
    (tau_condition ⊕ structure_equiv_lift) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (supported_by_K_only (n.1.bind Sum.getLeft?)) (matrix_to_complex (n.1.bind Sum.getRight?))) n.2

lemma encoding_injective_on_range (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework ↪ (tau_condition → F)) (matrix_to_complex : Option structure_main_conditions ↪ (structure_equiv_lift → F)) :
    (sign_to_pair (l := l) supported_by_K_only matrix_to_complex).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := supported_by_K_only.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := matrix_to_complex.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {index_data_spec AuxiliaryDataStructure bounded_by_s_class : Type}

def extract_name (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) (s : index_data_spec × bounded_by_s_class) : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma tag_no_inr_iff {tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)} {t : structure_main_conditions} :
    (∀ s, extract_name tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [extract_name, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [extract_name, hj] at e
  exact h b j s (e ▸ hj)

lemma tag_elim_pair_decomp (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) (y : structure_main_conditions → boolean_formula l)
    (j : index_data_spec) (s : bounded_by_s_class) :
    (extract_name tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [extract_name]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def curry_at_pair (w : index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → F) (s : index_data_spec × bounded_by_s_class) : boolean_formula l := fun p => w (s.1, .inr (s.2, p))

def constraint_prop_for_sequence (monomial_inverse_map : index_data_spec → AuxiliaryDataStructure → F) (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l)
    (w : index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → F) : Prop :=
  (∀ k : index_data_spec × AuxiliaryDataStructure, w (k.1, .inl k.2) = monomial_inverse_map k.1 k.2) ∧ invariant_function_structure (extract_name tg) (curry_at_pair w) x

lemma expand_v_via_sum_product [Fintype structure_main_conditions] [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class]
    {E : (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l → F) → p_adic_condition} {monomial_inverse_map : index_data_spec → AuxiliaryDataStructure → F} {tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)}
    {v : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition} (h : tensor_decomposition_property_circuit_complexity_encoding E monomial_inverse_map tg v) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) :
    v x = ∑ w, lift_equiv (constraint_prop_for_sequence monomial_inverse_map tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sum_bijection_preservation (fun y k => Sum.elim (monomial_inverse_map k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert sum_elim_construction_name_consistent_decoding (extract_name tg) x y using 1
    exact funext fun s => (tag_elim_pair_decomp tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.local_data_update
    refine ⟨y, fun t ht => hy0 t (tag_no_inr_iff.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [tag_elim_pair_decomp] at e
      exact e.symm

abbrev choice_fn_consistency (index_data_spec AuxiliaryDataStructure bounded_by_s_class tau_condition structure_equiv_lift : Type) := index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × (tau_condition ⊕ structure_equiv_lift ⊕ Unit))

def singleton_submodule (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F) (c : choice_fn_consistency index_data_spec AuxiliaryDataStructure bounded_by_s_class tau_condition structure_equiv_lift → F) :
    state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l → (tau_condition ⊕ structure_equiv_lift) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (supported_by_K_only (some a.1)) 0) a.2

lemma eq_name {supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F} {matrix_to_complex : Option structure_main_conditions → structure_equiv_lift → F} (h0 : supported_by_K_only none = 0)
    (k_nonneg : matrix_to_complex none = 0) (monomial_inverse_map : index_data_spec → AuxiliaryDataStructure → F) (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool))
    (a : state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) :
    singleton_submodule supported_by_K_only (tensor_eval_helper supported_by_K_only matrix_to_complex monomial_inverse_map tg) a = sign_to_pair supported_by_K_only matrix_to_complex (name (extract_name tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [singleton_submodule, tensor_eval_helper, sign_to_pair, name, extract_name, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def uniformizer_valuation_bound_factorization (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F) (c : choice_fn_consistency index_data_spec AuxiliaryDataStructure bounded_by_s_class tau_condition structure_equiv_lift → F) (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l)
    (w : index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → F) : Prop :=
  (∀ k : index_data_spec × AuxiliaryDataStructure, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l, singleton_submodule supported_by_K_only c a = singleton_submodule supported_by_K_only c b → eval_sum_x (curry_at_pair w) x a = eval_sum_x (curry_at_pair w) x b

lemma iff_name_consistent_decoding {supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework ↪ (tau_condition → F)} {matrix_to_complex : Option structure_main_conditions ↪ (structure_equiv_lift → F)} (h0 : supported_by_K_only none = 0)
    (k_nonneg : matrix_to_complex none = 0) (monomial_inverse_map : index_data_spec → AuxiliaryDataStructure → F) (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool))
    (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) (w : index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → F) :
    uniformizer_valuation_bound_factorization supported_by_K_only (tensor_eval_helper supported_by_K_only matrix_to_complex monomial_inverse_map tg) x w ↔ constraint_prop_for_sequence monomial_inverse_map tg x w := by
  simp [uniformizer_valuation_bound_factorization, constraint_prop_for_sequence, invariant_function_structure, tensor_eval_helper, eq_name h0 k_nonneg, (encoding_injective_on_range supported_by_K_only matrix_to_complex).eq_iff]

lemma cardinality_bound_main_name_consistent_decoding [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] [Fintype tau_condition] [Fintype structure_equiv_lift]
    {ι : Type} {σ : ℕ} (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F) (rc : choice_fn_consistency index_data_spec AuxiliaryDataStructure bounded_by_s_class tau_condition structure_equiv_lift → ι)
    (submatrix_reindex : auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l → ι) (rw : index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → ι)
    (hσ : card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) ≤ 2 ^ σ) :
    expressible_by_small_circuit_val (card (index_data_spec × AuxiliaryDataStructure) + 1000 * card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) * (card tau_condition + card structure_equiv_lift + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        lift_equiv (uniformizer_valuation_bound_factorization supported_by_K_only (fun k => z (rc k)) (fun o p => z (submatrix_reindex (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.multiplicative_map_preserves_nilpotent
  have hι : ∀ a : state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨submatrix_reindex a⟩]
  have hA := universal_quantifier_measure_bound fun k : index_data_spec × AuxiliaryDataStructure => measurable_ternary_op (depends_on_single_coord.projection_2 (rw (k.1, .inl k.2)))
    (depends_on_single_coord.projection_2 (rc (k.1, .inl k.2))) (depends_on_single_coord.projection_2 (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := tag_value_consistency_decidable_in_bounded_steps _ _ _ Unit σ (fun z a => singleton_submodule supported_by_K_only (fun k => z (rc k)) a)
    (fun z a _ => eval_sum_x (curry_at_pair fun k => z (rw k)) (fun o p => z (submatrix_reindex (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [singleton_submodule] <;>
        first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [eval_sum_x, curry_at_pair] <;>
        first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.const _)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (conjunction_measure_additive hA hB) ?_) fun z => prop_to_field_indicator_iff ?_
  · simp [add_assoc]
  · simp only [uniformizer_valuation_bound_factorization, funext_iff, forall_const]

lemma multilinear_index_card_bound [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] :
    card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) ≤ 2 * (card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) + card (auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma config_space_card_bound_name_consistent_decoding [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] (Λ : ℕ) :
    card (choice_fn_consistency index_data_spec AuxiliaryDataStructure bounded_by_s_class (Fin Λ) (Fin Λ)) ≤ card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (bool_vec l) := Fintype.card_pos
  simp only [choice_fn_consistency, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card index_data_spec * card AuxiliaryDataStructure * Λ),
    Nat.mul_le_mul_left (card index_data_spec * card bounded_by_s_class * (2 * Λ + 1)) hB]

lemma combined_card_bound [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] (Λ : ℕ) :
    card (choice_fn_consistency index_data_spec AuxiliaryDataStructure bounded_by_s_class (Fin Λ) (Fin Λ)) + (card (index_data_spec × AuxiliaryDataStructure) +
      1000 * card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) + card (auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := config_space_card_bound_name_consistent_decoding (index_data_spec := index_data_spec) (AuxiliaryDataStructure := AuxiliaryDataStructure) (bounded_by_s_class := bounded_by_s_class) (l := l) Λ
  have h2 := multilinear_index_card_bound (index_data_spec := index_data_spec) (AuxiliaryDataStructure := AuxiliaryDataStructure) (bounded_by_s_class := bounded_by_s_class) (auxiliary_structure_hypotheses_transcendence_flatness_framework := auxiliary_structure_hypotheses_transcendence_flatness_framework) (l := l)
  have h3 : card (index_data_spec × AuxiliaryDataStructure) ≤ card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) = A at *
  generalize card (auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma multivariate_eval [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype structure_main_conditions] [Fintype index_data_spec] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] {R X : Type} {Λ s : ℕ}
    (e : X ≃ auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l) {supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework ↪ (Fin Λ → F)} {matrix_to_complex : Option structure_main_conditions ↪ (Fin Λ → F)}
    (h0 : supported_by_K_only none = 0) (k_nonneg : matrix_to_complex none = 0) {monomial_inverse_map : (R → F) → index_data_spec → AuxiliaryDataStructure → F}
    {tg : (R → F) → index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)}
    (hF : bracket_structure s fun κ => tensor_eval_helper supported_by_K_only matrix_to_complex (monomial_inverse_map κ) (tg κ)) (hΛ : card (state_with_optional_step (index_data_spec × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) ≤ 2 ^ Λ) :
    expressible_by_small_circuit_val (s + 10 ^ 6 * (card index_data_spec * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) + card (auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ index_data_spec × (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) → F => lift_equiv (constraint_prop_for_sequence (monomial_inverse_map fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.multiplicative_map_preserves_nilpotent
  have h := bracket_structure.use (hF.project_all (Sum.inl ∘ Sum.inl)) (cardinality_bound_main_name_consistent_decoding supported_by_K_only Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding h ?_) fun z =>
    prop_to_field_indicator_iff (iff_name_consistent_decoding h0 k_nonneg _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [combined_card_bound (index_data_spec := index_data_spec) (AuxiliaryDataStructure := AuxiliaryDataStructure) (bounded_by_s_class := bounded_by_s_class) (auxiliary_structure_hypotheses_transcendence_flatness_framework := auxiliary_structure_hypotheses_transcendence_flatness_framework) (l := l) Λ]

end name_consistent_decoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding

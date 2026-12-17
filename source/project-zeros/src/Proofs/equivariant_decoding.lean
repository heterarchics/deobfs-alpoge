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

lemma constraint_satisfaction_property.option_equiv_index_type {p : approx_params} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → valuation_and_derivative_properties} {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {V : (R → F) → X → valuation_and_derivative_properties} (H : constraint_satisfaction_property p k f approximation_step_frobenius_approximation_convergence V)
    (e : X' ≃ X) :
    constraint_satisfaction_property p k (fun x => f (e x)) approximation_step_frobenius_approximation_convergence fun κ x => V κ (e x) := by
  unfold constraint_satisfaction_property at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace name_consistent_decoding
variable {option_bool_fin_pair_type option_bool_fin_sum_type S theta_shifted_by_characteristic diagram_energy_bounds : Type} {l : ℕ}

abbrev state_with_optional_step (S option_bool_fin_pair_type : Type) (l : ℕ) := Bool × S × bool_vec l ⊕ option_bool_fin_pair_type × bool_vec l

def name (nm : S → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type)) : state_with_optional_step S option_bool_fin_pair_type l → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type) × bool_vec l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def eval_sum_x (v : S → polynomial_function l) (x : option_bool_fin_pair_type → polynomial_function l) : state_with_optional_step S option_bool_fin_pair_type l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def invariant_function_structure (nm : S → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type)) (v : S → polynomial_function l) (x : option_bool_fin_pair_type → polynomial_function l) : Prop :=
  ∀ a b : state_with_optional_step S option_bool_fin_pair_type l, name nm a = name nm b → eval_sum_x v x a = eval_sum_x v x b

lemma sum_elim_construction_name_consistent_decoding (nm : S → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type)) (x : option_bool_fin_pair_type → polynomial_function l) (y : option_bool_fin_sum_type → polynomial_function l) :
    invariant_function_structure nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, eval_sum_x] <;>
    simp [← h.1]

lemma invariant_function_structure.lift_fiber_construction {nm : S → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type)} {v : S → polynomial_function l} {x : option_bool_fin_pair_type → polynomial_function l} (h : invariant_function_structure nm v x) :
    ∃ y : option_bool_fin_sum_type → polynomial_function l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def sign_to_pair (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F) (n : Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type) × bool_vec l) :
    (theta_shifted_by_characteristic ⊕ diagram_energy_bounds) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (supported_by_K_only (n.1.bind Sum.getLeft?)) (mk_renaming_perm (n.1.bind Sum.getRight?))) n.2

lemma encoding_injective_on_range (supported_by_K_only : Option option_bool_fin_pair_type ↪ (theta_shifted_by_characteristic → F)) (mk_renaming_perm : Option option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)) :
    (sign_to_pair (l := l) supported_by_K_only mk_renaming_perm).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := supported_by_K_only.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := mk_renaming_perm.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {source_index_type AuxiliaryDataStructure subexponential_growth : Type}

def extract_name (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (s : source_index_type × subexponential_growth) : Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma tag_no_inr_iff {tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)} {t : option_bool_fin_sum_type} :
    (∀ s, extract_name tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [extract_name, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [extract_name, hj] at e
  exact h b j s (e ▸ hj)

lemma tag_elim_pair_decomp (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (x : option_bool_fin_pair_type → polynomial_function l) (y : option_bool_fin_sum_type → polynomial_function l)
    (j : source_index_type) (s : subexponential_growth) :
    (extract_name tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [extract_name]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def curry_at_pair (w : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → F) (s : source_index_type × subexponential_growth) : polynomial_function l := fun p => w (s.1, .inr (s.2, p))

def constraint_prop_for_sequence (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (x : option_bool_fin_pair_type → polynomial_function l)
    (w : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → F) : Prop :=
  (∀ k : source_index_type × AuxiliaryDataStructure, w (k.1, .inl k.2) = val_le_sup k.1 k.2) ∧ invariant_function_structure (extract_name tg) (curry_at_pair w) x

lemma expand_v_via_sum_product [Fintype option_bool_fin_sum_type] [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth]
    {E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → valuation_and_derivative_properties} {val_le_sup : source_index_type → AuxiliaryDataStructure → F} {tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
    {v : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties} (h : tensor_decomposition_property_circuit_complexity_encoding E val_le_sup tg v) (x : option_bool_fin_pair_type → polynomial_function l) :
    v x = ∑ w, of_submodule (constraint_prop_for_sequence val_le_sup tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sum_bijection_preservation (fun y k => Sum.elim (val_le_sup k.1)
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
    obtain ⟨y, hy0, hy⟩ := hw.2.lift_fiber_construction
    refine ⟨y, fun t ht => hy0 t (tag_no_inr_iff.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [tag_elim_pair_decomp] at e
      exact e.symm

abbrev choice_fn_consistency (source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds : Type) := source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × (theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit))

def singleton_submodule (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (c : choice_fn_consistency source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds → F) :
    state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l → (theta_shifted_by_characteristic ⊕ diagram_energy_bounds) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (supported_by_K_only (some a.1)) 0) a.2

lemma eq_name {supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F} {mk_renaming_perm : Option option_bool_fin_sum_type → diagram_energy_bounds → F} (h0 : supported_by_K_only none = 0)
    (k_nonneg : mk_renaming_perm none = 0) (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))
    (a : state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) :
    singleton_submodule supported_by_K_only (tensor_eval_helper supported_by_K_only mk_renaming_perm val_le_sup tg) a = sign_to_pair supported_by_K_only mk_renaming_perm (name (extract_name tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [singleton_submodule, tensor_eval_helper, sign_to_pair, name, extract_name, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def uniformizer_valuation_bound_factorization (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (c : choice_fn_consistency source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds → F) (x : option_bool_fin_pair_type → polynomial_function l)
    (w : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → F) : Prop :=
  (∀ k : source_index_type × AuxiliaryDataStructure, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l, singleton_submodule supported_by_K_only c a = singleton_submodule supported_by_K_only c b → eval_sum_x (curry_at_pair w) x a = eval_sum_x (curry_at_pair w) x b

lemma iff_name_consistent_decoding {supported_by_K_only : Option option_bool_fin_pair_type ↪ (theta_shifted_by_characteristic → F)} {mk_renaming_perm : Option option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)} (h0 : supported_by_K_only none = 0)
    (k_nonneg : mk_renaming_perm none = 0) (val_le_sup : source_index_type → AuxiliaryDataStructure → F) (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))
    (x : option_bool_fin_pair_type → polynomial_function l) (w : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → F) :
    uniformizer_valuation_bound_factorization supported_by_K_only (tensor_eval_helper supported_by_K_only mk_renaming_perm val_le_sup tg) x w ↔ constraint_prop_for_sequence val_le_sup tg x w := by
  simp [uniformizer_valuation_bound_factorization, constraint_prop_for_sequence, invariant_function_structure, tensor_eval_helper, eq_name h0 k_nonneg, (encoding_injective_on_range supported_by_K_only mk_renaming_perm).eq_iff]

lemma cardinality_bound_main_name_consistent_decoding [Fintype option_bool_fin_pair_type] [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] [Fintype theta_shifted_by_characteristic] [Fintype diagram_energy_bounds]
    {ι : Type} {σ : ℕ} (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (rc : choice_fn_consistency source_index_type AuxiliaryDataStructure subexponential_growth theta_shifted_by_characteristic diagram_energy_bounds → ι)
    (rho_x_equals_T : option_bool_fin_pair_type × bool_vec l → ι) (rw : source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → ι)
    (hσ : card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) ≤ 2 ^ σ) :
    expressible_by_small_circuit_val (card (source_index_type × AuxiliaryDataStructure) + 1000 * card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) * (card theta_shifted_by_characteristic + card diagram_energy_bounds + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        of_submodule (uniformizer_valuation_bound_factorization supported_by_K_only (fun k => z (rc k)) (fun o p => z (rho_x_equals_T (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.sub_base_case
  have hι : ∀ a : state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨rho_x_equals_T a⟩]
  have hA := universal_quantifier_measure_bound fun k : source_index_type × AuxiliaryDataStructure => measurable_ternary_op (depends_on_single_coord.block_to_move (rw (k.1, .inl k.2)))
    (depends_on_single_coord.block_to_move (rc (k.1, .inl k.2))) (depends_on_single_coord.block_to_move (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := tag_value_consistency_decidable_in_bounded_steps _ _ _ Unit σ (fun z a => singleton_submodule supported_by_K_only (fun k => z (rc k)) a)
    (fun z a _ => eval_sum_x (curry_at_pair fun k => z (rw k)) (fun o p => z (rho_x_equals_T (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [singleton_submodule] <;>
        first | exact depends_on_single_coord.block_to_move _ | exact depends_on_single_coord.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [eval_sum_x, curry_at_pair] <;>
        first | exact depends_on_single_coord.block_to_move _ | exact depends_on_single_coord.const _)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (conjunction_measure_additive hA hB) ?_) fun z => prop_to_field_indicator_iff ?_
  · simp [add_assoc]
  · simp only [uniformizer_valuation_bound_factorization, funext_iff, forall_const]

lemma multilinear_index_card_bound [Fintype option_bool_fin_pair_type] [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] :
    card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) ≤ 2 * (card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) + card (option_bool_fin_pair_type × bool_vec l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma config_space_card_bound_name_consistent_decoding [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] (Λ : ℕ) :
    card (choice_fn_consistency source_index_type AuxiliaryDataStructure subexponential_growth (Fin Λ) (Fin Λ)) ≤ card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (bool_vec l) := Fintype.card_pos
  simp only [choice_fn_consistency, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card source_index_type * card AuxiliaryDataStructure * Λ),
    Nat.mul_le_mul_left (card source_index_type * card subexponential_growth * (2 * Λ + 1)) hB]

lemma combined_card_bound [Fintype option_bool_fin_pair_type] [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] (Λ : ℕ) :
    card (choice_fn_consistency source_index_type AuxiliaryDataStructure subexponential_growth (Fin Λ) (Fin Λ)) + (card (source_index_type × AuxiliaryDataStructure) +
      1000 * card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) + card (option_bool_fin_pair_type × bool_vec l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := config_space_card_bound_name_consistent_decoding (source_index_type := source_index_type) (AuxiliaryDataStructure := AuxiliaryDataStructure) (subexponential_growth := subexponential_growth) (l := l) Λ
  have h2 := multilinear_index_card_bound (source_index_type := source_index_type) (AuxiliaryDataStructure := AuxiliaryDataStructure) (subexponential_growth := subexponential_growth) (option_bool_fin_pair_type := option_bool_fin_pair_type) (l := l)
  have h3 : card (source_index_type × AuxiliaryDataStructure) ≤ card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) = A at *
  generalize card (option_bool_fin_pair_type × bool_vec l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma multivariate_eval [Fintype option_bool_fin_pair_type] [Fintype option_bool_fin_sum_type] [Fintype source_index_type] [Fintype AuxiliaryDataStructure] [Fintype subexponential_growth] {R X : Type} {Λ s : ℕ}
    (e : X ≃ option_bool_fin_pair_type × bool_vec l) {supported_by_K_only : Option option_bool_fin_pair_type ↪ (Fin Λ → F)} {mk_renaming_perm : Option option_bool_fin_sum_type ↪ (Fin Λ → F)}
    (h0 : supported_by_K_only none = 0) (k_nonneg : mk_renaming_perm none = 0) {val_le_sup : (R → F) → source_index_type → AuxiliaryDataStructure → F}
    {tg : (R → F) → source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
    (hF : expressible_with_equality_constraint s fun κ => tensor_eval_helper supported_by_K_only mk_renaming_perm (val_le_sup κ) (tg κ)) (hΛ : card (state_with_optional_step (source_index_type × subexponential_growth) option_bool_fin_pair_type l) ≤ 2 ^ Λ) :
    expressible_by_small_circuit_val (s + 10 ^ 6 * (card source_index_type * card (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) + card (option_bool_fin_pair_type × bool_vec l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ source_index_type × (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l) → F => of_submodule (constraint_prop_for_sequence (val_le_sup fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.sub_base_case
  have h := expressible_with_equality_constraint.use (hF.reindex_2 (Sum.inl ∘ Sum.inl)) (cardinality_bound_main_name_consistent_decoding supported_by_K_only Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding h ?_) fun z =>
    prop_to_field_indicator_iff (iff_name_consistent_decoding h0 k_nonneg _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [combined_card_bound (source_index_type := source_index_type) (AuxiliaryDataStructure := AuxiliaryDataStructure) (subexponential_growth := subexponential_growth) (option_bool_fin_pair_type := option_bool_fin_pair_type) (l := l) Λ]

end name_consistent_decoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding

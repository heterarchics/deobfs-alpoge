module

public import Proofs.circuit_complexity_encoding_8

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma main_data_structure_sieve_bilinear_intersection_axioms_2.lift_equiv_unique {p : approx_params} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → weight_data}
    {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {V : (R → F) → X → weight_data} (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f approximation_step_frobenius_approximation_convergence V) (e : X' ≃ X) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p k (fun x => f (e x)) approximation_step_frobenius_approximation_convergence fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => hermitian_norm p.dual_basis_structure_galois_valuation_descent.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace name_consistent_decoding
variable {delta_integrality_condition mu_bound_def S theta_shifted_by_characteristic compatible_norm_map_structure : Type} {l : ℕ}

abbrev configuration_type_solution_search_encoding (S delta_integrality_condition : Type) (l : ℕ) := Bool × S × bool_vec l ⊕ delta_integrality_condition × bool_vec l

def name (nm : S → Option (delta_integrality_condition ⊕ mu_bound_def)) : configuration_type_solution_search_encoding S delta_integrality_condition l → Option (delta_integrality_condition ⊕ mu_bound_def) × bool_vec l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def eval_sum_x (v : S → galois_setting l) (x : delta_integrality_condition → galois_setting l) : configuration_type_solution_search_encoding S delta_integrality_condition l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def valid_construction (nm : S → Option (delta_integrality_condition ⊕ mu_bound_def)) (v : S → galois_setting l) (x : delta_integrality_condition → galois_setting l) : Prop :=
  ∀ a b : configuration_type_solution_search_encoding S delta_integrality_condition l, name nm a = name nm b → eval_sum_x v x a = eval_sum_x v x b

lemma name_consistent_of_elim (nm : S → Option (delta_integrality_condition ⊕ mu_bound_def)) (x : delta_integrality_condition → galois_setting l) (y : mu_bound_def → galois_setting l) :
    valid_construction nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : configuration_type_solution_search_encoding S delta_integrality_condition l, eval_sum_x (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma valid_construction.local_data_update {nm : S → Option (delta_integrality_condition ⊕ mu_bound_def)} {v : S → galois_setting l} {x : delta_integrality_condition → galois_setting l} (h : valid_construction nm v x) :
    ∃ y : mu_bound_def → galois_setting l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def arith_term_encode (supported_by_K_only : Option delta_integrality_condition → theta_shifted_by_characteristic → F) (card_fin_func_bound : Option mu_bound_def → compatible_norm_map_structure → F) (n : Option (delta_integrality_condition ⊕ mu_bound_def) × bool_vec l) :
    (theta_shifted_by_characteristic ⊕ compatible_norm_map_structure) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (supported_by_K_only (n.1.bind Sum.getLeft?)) (card_fin_func_bound (n.1.bind Sum.getRight?))) n.2

lemma injective_key_galois_stabilizer_arithmetic_3 (supported_by_K_only : Option delta_integrality_condition ↪ (theta_shifted_by_characteristic → F)) (card_fin_func_bound : Option mu_bound_def ↪ (compatible_norm_map_structure → F)) :
    (arith_term_encode (l := l) supported_by_K_only card_fin_func_bound).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := supported_by_K_only.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := card_fin_func_bound.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {source_index_type primrec_family_exists quasi_norm_structure : Type}

def extract_name (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (s : source_index_type × quasi_norm_structure) : Option (delta_integrality_condition ⊕ mu_bound_def) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma extract_name_inr_iff {tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)} {t : mu_bound_def} :
    (∀ s, extract_name tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [extract_name, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [extract_name, hs] at e
  exact h b j s (e ▸ hs)

lemma extract_name_eval_eq (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (x : delta_integrality_condition → galois_setting l) (y : mu_bound_def → galois_setting l) (j : source_index_type) (s : quasi_norm_structure) :
    (extract_name tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold extract_name
  rcases tg j s with _ | _ | _ <;> rfl

def curry_at_pair (w : source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → F) (s : source_index_type × quasi_norm_structure) : galois_setting l := fun p => w (s.1, .inr (s.2, p))

def constraint_prop_for_sequence (val_le_sup : source_index_type → primrec_family_exists → F) (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (x : delta_integrality_condition → galois_setting l)
    (w : source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → F) : Prop :=
  (∀ k : source_index_type × primrec_family_exists, w (k.1, .inl k.2) = val_le_sup k.1 k.2) ∧ valid_construction (extract_name tg) (curry_at_pair w) x

lemma expand_via_constraints [Fintype mu_bound_def] [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] {E : (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l → F) → weight_data}
    {val_le_sup : source_index_type → primrec_family_exists → F} {tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)} {v : (delta_integrality_condition → galois_setting l) → weight_data} (h : consistency_condition_circuit_complexity_encoding E val_le_sup tg v)
    (x : delta_integrality_condition → galois_setting l) : v x = ∑ w, is_unit_of_is_unit_submodule (constraint_prop_for_sequence val_le_sup tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← extract_name_inr_iff, ← extract_name_eval_eq]
  refine sum_bijection_preservation (fun y k => Sum.elim (val_le_sup k.1) (fun p => (extract_name tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, name_consistent_of_elim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, extract_name tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, ratio_le_sum_cross⟩ := hw.2.local_data_update
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (ratio_le_sum_cross (j, s)) p).symm]

abbrev choice_fn_consistency (source_index_type primrec_family_exists quasi_norm_structure theta_shifted_by_characteristic compatible_norm_map_structure : Type) := source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × (theta_shifted_by_characteristic ⊕ compatible_norm_map_structure ⊕ Unit))

def singleton_submodule (supported_by_K_only : Option delta_integrality_condition → theta_shifted_by_characteristic → F) (c : choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure theta_shifted_by_characteristic compatible_norm_map_structure → F) : configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l → (theta_shifted_by_characteristic ⊕ compatible_norm_map_structure) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (supported_by_K_only (some a.1)) 0) a.2

lemma decode_with_context_eq_decode_pair {supported_by_K_only : Option delta_integrality_condition → theta_shifted_by_characteristic → F} {card_fin_func_bound : Option mu_bound_def → compatible_norm_map_structure → F} (h0 : supported_by_K_only none = 0) (k_nonneg_2 : card_fin_func_bound none = 0)
    (val_le_sup : source_index_type → primrec_family_exists → F) (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (a : configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) :
    singleton_submodule supported_by_K_only (eval_weighted_pair supported_by_K_only card_fin_func_bound val_le_sup tg) a = arith_term_encode supported_by_K_only card_fin_func_bound (name (extract_name tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [singleton_submodule, arith_term_encode, name, extract_name, eval_weighted_pair, h0, k_nonneg_2]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def uniformizer_valuation_bound_factorization (supported_by_K_only : Option delta_integrality_condition → theta_shifted_by_characteristic → F) (c : choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure theta_shifted_by_characteristic compatible_norm_map_structure → F) (x : delta_integrality_condition → galois_setting l)
    (w : source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → F) : Prop :=
  (∀ k : source_index_type × primrec_family_exists, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l, singleton_submodule supported_by_K_only c a = singleton_submodule supported_by_K_only c b → eval_sum_x (curry_at_pair w) x a = eval_sum_x (curry_at_pair w) x b

lemma consistency_iff_injectivity {supported_by_K_only : Option delta_integrality_condition ↪ (theta_shifted_by_characteristic → F)} {card_fin_func_bound : Option mu_bound_def ↪ (compatible_norm_map_structure → F)} (h0 : supported_by_K_only none = 0) (k_nonneg_2 : card_fin_func_bound none = 0)
    (val_le_sup : source_index_type → primrec_family_exists → F) (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (x : delta_integrality_condition → galois_setting l)
    (w : source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → F) : uniformizer_valuation_bound_factorization supported_by_K_only (eval_weighted_pair supported_by_K_only card_fin_func_bound val_le_sup tg) x w ↔ constraint_prop_for_sequence val_le_sup tg x w := by
  simp only [uniformizer_valuation_bound_factorization, decode_with_context_eq_decode_pair h0 k_nonneg_2, (injective_key_galois_stabilizer_arithmetic_3 supported_by_K_only card_fin_func_bound).eq_iff]
  rfl

lemma cardinality_bound_with_sigma [Fintype delta_integrality_condition] [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] [Fintype theta_shifted_by_characteristic] [Fintype compatible_norm_map_structure] {ι : Type} {σ : ℕ}
    (supported_by_K_only : Option delta_integrality_condition → theta_shifted_by_characteristic → F) (rc : choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure theta_shifted_by_characteristic compatible_norm_map_structure → ι) (complex_projection_composed_with_inclusion : delta_integrality_condition × bool_vec l → ι)
    (rw : source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → ι) (hσ : card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) ≤ 2 ^ σ) :
    expressible_by_small_circuit_val (card (source_index_type × primrec_family_exists) + 1000 * card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) * (card theta_shifted_by_characteristic + card compatible_norm_map_structure + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => is_unit_of_is_unit_submodule (uniformizer_valuation_bound_factorization supported_by_K_only (fun k => z (rc k)) (fun o p => z (complex_projection_composed_with_inclusion (o, p))) fun k => z (rw k)) := by
  let := Val.nil_list
  have cons := fin_cons_eval_definable ι (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) ((theta_shifted_by_characteristic ⊕ compatible_norm_map_structure) ⊕ Fin l) Unit σ (fun z => singleton_submodule supported_by_K_only fun k => z (rc k))
    (fun z a _ => eval_sum_x (curry_at_pair fun k => z (rw k)) (fun o p => z (complex_projection_composed_with_inclusion (o, p))) a) hσ ?_ ?_
  · refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_and (measurable_forall fun k : source_index_type × primrec_family_exists => measurable_ternary_op (depends_on_single_coord.G_base_variable (rw (k.1, .inl k.2)))
      (depends_on_single_coord.G_base_variable (rc (k.1, .inl k.2))) (depends_on_single_coord.G_base_variable (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => prop_to_field_indicator_iff ?_
    simp only [uniformizer_valuation_bound_factorization, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [depends_on_single_coord.const _, depends_on_single_coord.const _, depends_on_single_coord.G_base_variable _, depends_on_single_coord.const _]
    · have : Nonempty ι := ⟨complex_projection_composed_with_inclusion (o, p)⟩
      exact depends_on_single_coord.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [depends_on_single_coord.const _, depends_on_single_coord.G_base_variable _]
    · exact depends_on_single_coord.G_base_variable _

lemma tree_cardinality_bound [Fintype delta_integrality_condition] [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] :
    card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) ≤ 2 * (card source_index_type * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) + card (delta_integrality_condition × bool_vec l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma state_space_cardinality_bound [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] (Λ : ℕ) :
    card (choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure (Fin Λ) (Fin Λ)) ≤ card source_index_type * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) * (2 * Λ + 1) := by
  have hS : card quasi_norm_structure ≤ card quasi_norm_structure * card (bool_vec l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma polynomial_power_inequality_witt_vector_valuation_filtration_3 [Fintype delta_integrality_condition] [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] (Λ : ℕ) :
    card (choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure (Fin Λ) (Fin Λ)) + (card (source_index_type × primrec_family_exists) +
      1000 * card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card source_index_type * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) + card (delta_integrality_condition × bool_vec l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card source_index_type * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) + card (delta_integrality_condition × bool_vec l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have m_ge_three : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (choice_fn_consistency source_index_type primrec_family_exists quasi_norm_structure (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (state_space_cardinality_bound (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (source_index_type × primrec_family_exists) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := tree_cardinality_bound (delta_integrality_condition := delta_integrality_condition) (source_index_type := source_index_type) (primrec_family_exists := primrec_family_exists) (quasi_norm_structure := quasi_norm_structure) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma multivariate_eval [Fintype delta_integrality_condition] [Fintype mu_bound_def] [Fintype source_index_type] [Fintype primrec_family_exists] [Fintype quasi_norm_structure] {R X : Type} {Λ s : ℕ}
    (e : X ≃ delta_integrality_condition × bool_vec l) {supported_by_K_only : Option delta_integrality_condition ↪ (Fin Λ → F)} {card_fin_func_bound : Option mu_bound_def ↪ (Fin Λ → F)} (h0 : supported_by_K_only none = 0)
    (k_nonneg_2 : card_fin_func_bound none = 0) {val_le_sup : (R → F) → source_index_type → primrec_family_exists → F} {tg : (R → F) → source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)}
    (hF : expressible_with_equality_constraint s fun κ => eval_weighted_pair supported_by_K_only card_fin_func_bound (val_le_sup κ) (tg κ)) (hΛ : card (configuration_type_solution_search_encoding (source_index_type × quasi_norm_structure) delta_integrality_condition l) ≤ 2 ^ Λ) :
    expressible_by_small_circuit_val (s + 10 ^ 6 * (card source_index_type * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) + card (delta_integrality_condition × bool_vec l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) → F => is_unit_of_is_unit_submodule (constraint_prop_for_sequence (val_le_sup fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.nil_list
  have key := expressible_with_equality_constraint.use (hF.multi_poly_index_map (R := (R ⊕ X) ⊕ source_index_type × (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l)) fun r => .inl (.inl r))
    (cardinality_bound_with_sigma supported_by_K_only .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding key ?_) fun z => prop_to_field_indicator_iff (consistency_iff_injectivity h0 k_nonneg_2 ..).symm
  have := polynomial_power_inequality_witt_vector_valuation_filtration_3 (delta_integrality_condition := delta_integrality_condition) (source_index_type := source_index_type) (primrec_family_exists := primrec_family_exists) (quasi_norm_structure := quasi_norm_structure) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end name_consistent_decoding
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence

module
public import Proofs.mono_product_construction
public import Proofs.adic_valuation_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.sign_type_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section

def prop_to_sign (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def sign_to_pair (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma sign_type_reconstruction (s : SignType) : prop_to_sign (sign_to_pair s 0) (sign_to_pair s 1) = s := by
  cases s <;> simp [prop_to_sign, sign_to_pair]

section section_scope_21
variable {J structure_main_conditions Q N : Type}

structure surjective_role_structure (role : Q × N → J ⊕ structure_main_conditions) : Prop where
  holds_for_small_eta : ∀ j, ∃ p, role p = .inl j
  gaussian_sum_modulus : ∀ q t, ∃ n, role (q, n) = .inr t

lemma role_existence_bipartite [Fintype J] [Fintype structure_main_conditions] [Fintype Q] [Fintype N] [Nonempty structure_main_conditions] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card structure_main_conditions + n ≤ card N) : ∃ role : Q × N → J ⊕ structure_main_conditions, surjective_role_structure role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (structure_main_conditions ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty structure_main_conditions›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {hensel_lift_structure Kv : Type} {role : Q × N → J ⊕ (hensel_lift_structure → F)}

def encode_node (role : Q × N → J ⊕ (hensel_lift_structure → F)) (tb : (hensel_lift_structure → F) → Kv → F) (tag : J → hensel_lift_structure → F) (val : J → Kv → F)
    (p : Q × N × (hensel_lift_structure ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma product_expansion_via_role [Fintype J] [Fintype Q] (h : surjective_role_structure role) (tb : (hensel_lift_structure → F) → Kv → F) (tag : J → hensel_lift_structure → F)
    (val : J → Kv → F) : ∏ q, invariant_function_structure (fun p => encode_node role tb tag val (q, p)) = ∏ j, lift_equiv (val j = tb (tag j)) := by
  simp only [invariant_function_structure, indicator_prod_eq_forall]
  refine prop_to_field_indicator_iff ⟨fun hc j => ?_, fun boolean_component_weight q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.holds_for_small_eta j
    obtain ⟨n', hn'⟩ := h.gaussian_sum_modulus q (tag j)
    exact funext (by simpa [encode_node, hn, hn'] using hc q n n' (fun k => by simp [encode_node, hn, hn']))
  · have key : ∀ m, (fun k => encode_node role tb tag val (q, m, .inr k)) =
        tb fun k => encode_node role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [encode_node, hr, boolean_component_weight]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma injectivity_of_role_evaluation {ι : Type} [Nonempty ι] (tb : (hensel_lift_structure → F) → Kv → F) {tag : (ι → F) → J → hensel_lift_structure → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, depends_on_single_coord (tag · j k)) (h2 : ∀ j k, depends_on_single_coord (val · j k)) (p : Q × N × (hensel_lift_structure ⊕ Kv)) :
    depends_on_single_coord fun x => encode_node role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [encode_node]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact depends_on_single_coord.const _
  · exact depends_on_single_coord.const _
end section_scope_21

section multivariate_eval
variable {J index_type_third_coproduct hensel_lift_structure : Type} [Fintype J] {i d : ℕ}

abbrev full_hypotheses_bundle_automorphic_transfer_framework (J : Type) (i d : ℕ) := Unit ⊕ J × (vector_field_and_frame_conditions i d ⊕ Fin 2)

def log_base_ratio (u : vector_field_and_frame_conditions i d ⊕ Fin 2 → F) : p_adic_condition := twist_map (fun a => u (.inl a)) * (prop_to_sign (u (.inr 0)) (u (.inr 1)) : p_adic_condition)

def multivariate_eval (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) : p_adic_condition :=
  lift_equiv (y (.inr (.inl ())) = 0) * ∏ j, log_base_ratio fun a => y (.inr (.inr (j, a)))

lemma valuation_bound_at_level [V : Val] (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_int_pair d)) :
    expressible_by_small_circuit (1 + card J * ((i + 1) * 1 + 1)) (multivariate_eval (J := J) (index_type_third_coproduct := index_type_third_coproduct) (i := i) (d := d)) := by
  have : Nonempty ((J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, expressible_by_small_circuit ((i + 1) * 1 + 1) fun y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F =>
      log_base_ratio fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := product_measure_bound (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      expressible_by_small_circuit.gaussian_sum_modulus (ι := (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => depends_on_single_coord.projection_2 _
    have h2 := expressible_by_small_circuit.val (depends_on_single_coord.projection_2 (ι := (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) (.inr (.inr (j, .inr 0))))
      (depends_on_single_coord.projection_2 (.inr (.inr (j, .inr 1)))) (depends_on_single_coord.projection_2 (.inr (.inr (j, .inr 1)))) fun a b _ => (prop_to_sign a b : p_adic_condition)
    rw [Fintype.card_fin] at h1
    exact (expressible_by_small_circuit.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := expressible_by_small_circuit.one_2 (depends_on_single_coord.projection_2 (ι := (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) (.inr (.inl ()))) (depends_on_single_coord.projection_2 (.inr (.inl ())))
    (depends_on_single_coord.projection_2 (.inr (.inl ()))) fun a _ _ => a = 0
  exact (expressible_by_small_circuit.mul h0 (product_measure_bound hw)).mono le_rfl fun y => rfl

lemma complexity_bound_2_pow_cardJ {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) :
    p_adic_norm_formula D (multivariate_eval y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact multi_step_construction.mul_valuation_add (multi_step_construction.special_element_valuation_bound (is_sign_type_value.lift_equiv _))
    (multi_step_construction.product_bound_by_pow fun j => multi_step_construction.mul_valuation_left_bound (norm_bound_of_poly hD _) (is_sign_type_value.coe _))

lemma flatness_property_of (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) : central_idempotent_structure 0 (i + 1) (multivariate_eval y) := by
  exact (is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun j _ => (flatness_of_poly _).mul (is_sign_type_value.coe _).term_soudpy)

def singleton_submodule (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) (j : J) : hensel_lift_structure → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def sign_type_from_embedding (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (β : (index_type_third_coproduct → F) → (vector_field_and_frame_conditions i d → F) → SignType) (t : hensel_lift_structure → F) : Fin 2 → F :=
  sign_to_pair (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma embedding_component_injective (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (j : J) (k : hensel_lift_structure) : depends_on_single_coord (singleton_submodule e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [singleton_submodule, e.injective.extend_apply]
    rcases w with w | a
    · exact depends_on_single_coord.projection_2 (Sum.inl (j, w))
    · exact depends_on_single_coord.projection_2 (ι := (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) := ⟨.inr (.inl ())⟩
    simp only [singleton_submodule, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact depends_on_single_coord.const 0

omit [Fintype J] in
lemma sign_type_evaluation_decomposition (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (β : (index_type_third_coproduct → F) → (vector_field_and_frame_conditions i d → F) → SignType)
    (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) (j : J) :
    sign_type_from_embedding e β (singleton_submodule e y j) = sign_to_pair (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [sign_type_from_embedding, singleton_submodule, e.injective.extend_apply]

lemma sum_identity_sign_type (β : (vector_field_and_frame_conditions i d → F) → SignType) :
    ∑ u : vector_field_and_frame_conditions i d ⊕ Fin 2 → F, log_base_ratio u * lift_equiv ((fun k => u (.inr k)) = sign_to_pair (β fun a => u (.inl a))) =
      ∑ φ, twist_map φ * (β φ : p_adic_condition) := by
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [log_base_ratio, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, indicator_delta_right, sign_type_reconstruction]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (hensel_lift_structure → F)}

def role_composition_with_sign_type (role : Q × N → J ⊕ (hensel_lift_structure → F)) (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (β : (index_type_third_coproduct → F) → (vector_field_and_frame_conditions i d → F) → SignType)
    (y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F) : Q × N × (hensel_lift_structure ⊕ Fin 2) → F :=
  encode_node role (sign_type_from_embedding e β) (singleton_submodule e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma product_sum_factorization_sign_type_construction_3 (h : surjective_role_structure role) (e : index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ hensel_lift_structure) (β : (index_type_third_coproduct → F) → (vector_field_and_frame_conditions i d → F) → SignType) (x : J × index_type_third_coproduct → F) :
    ∑ u : full_hypotheses_bundle_automorphic_transfer_framework J i d → F, multivariate_eval (Sum.elim x u) * ∏ q, invariant_function_structure (fun p => role_composition_with_sign_type role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, twist_map φ * (β (fun k => x (j, k)) φ : p_adic_condition) := by
  have hc : ∀ y : (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F, ∏ q, invariant_function_structure (fun p => role_composition_with_sign_type role e β y (q, p)) =
      ∏ j, lift_equiv ((fun k => y (.inr (.inr (j, .inr k)))) =
        sign_to_pair (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [role_composition_with_sign_type]
    rw [product_expansion_via_role h]
    simp only [sign_type_evaluation_decomposition]
  let G : J → (vector_field_and_frame_conditions i d ⊕ Fin 2 → F) → p_adic_condition := fun j v =>
    log_base_ratio v * lift_equiv ((fun k => v (.inr k)) = sign_to_pair (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (vector_field_and_frame_conditions i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, twist_map φ * (β (fun k => x (j, k)) φ : p_adic_condition) := by
    rw [sum_curry_pair_type (f := fun w => ∏ j, G j (w j)), sum_prod_distrib_finite]
    exact Finset.prod_congr rfl fun j _ => sum_identity_sign_type _
  have hs : ∑ s : Unit → F, (lift_equiv (s () = 0) : p_adic_condition) = 1 := by
    rw [sum_indicator_unique_exists (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      prop_to_field_indicator_true]
  rw [sum_split_sum_type_circuit_complexity_encoding_2 (U := Unit) (U' := J × (vector_field_and_frame_conditions i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (lift_equiv (s () = 0) : p_adic_condition) *
        ∑ w : J × (vector_field_and_frame_conditions i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [multivariate_eval, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end multivariate_eval

lemma jacobian_u_bound_exp {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {period_domain_seminorm_axiom_bundle : Frame} {T i c h D₁ m d k W : ℕ} {J index_type_third_coproduct : Type} [Fintype J] [Fintype index_type_third_coproduct]
    {E : (index_type_third_coproduct → F) → p_adic_condition} (hE : ∀ x, p_adic_norm_formula D₁ (E x) ≤ 2 ^ m ∧ central_idempotent_structure 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ period_domain_seminorm_axiom_bundle.D) (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_int_pair d)) (h3 : card index_type_third_coproduct + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h) :
    main_hypothesis_bundle_derivation_property_equivalence period_domain_seminorm_axiom_bundle i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (hensel_lift_structure := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_sign_type_decomposition_sign_type_construction h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (index_type_third_coproduct ⊕ vector_field_and_frame_conditions i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := jacobian_u_bound_exp hk h4
  obtain ⟨role, surjective_witness⟩ := role_existence_bipartite (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (structure_main_conditions := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using norm_inv_two_real_le_one)
  have : Nonempty ((J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d) := ⟨.inr (.inl ())⟩
  have hS : card (full_hypotheses_bundle_automorphic_transfer_framework J i d) ≤ card J * k + 1 := by
    simp only [full_hypotheses_bundle_automorphic_transfer_framework, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : bool_vec T → (J × index_type_third_coproduct) ⊕ full_hypotheses_bundle_automorphic_transfer_framework J i d → F,
      p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (∏ g, multivariate_eval (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ central_idempotent_structure 0 (i + 1) (∏ g, multivariate_eval (y g)) := fun y =>
    ⟨multi_step_construction.valuation_monotone_pow (multi_step_construction.product_bound_by_pow fun g => complexity_bound_2_pow_cardJ h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), central_idempotent_structure.height_prod_le fun g _ => flatness_property_of _⟩
  have boolean_component_weight : ∀ z : bool_vec T → J × index_type_third_coproduct → F, ∑ u : bool_vec T → full_hypotheses_bundle_automorphic_transfer_framework J i d → F, (∏ g, multivariate_eval (Sum.elim (z g) (u g))) *
      product_without_bool_split (T := T) (fun g => role_composition_with_sign_type role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, twist_map φ * (β (fun k => z g (j, k)) φ : p_adic_condition) := by
    intro z
    simp only [product_without_bool_split, ← Finset.prod_mul_distrib]
    rw [sum_prod_distrib_finite (fun g (u : full_hypotheses_bundle_automorphic_transfer_framework J i d → F) =>
      multivariate_eval (Sum.elim (z g) u) * ∏ q, invariant_function_structure fun p => role_composition_with_sign_type role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => product_sum_factorization_sign_type_construction_3 surjective_witness e β (z g)
  refine ⟨full_hypotheses_bundle_automorphic_transfer_framework J i d, inferInstance, fun y => ∏ g, multivariate_eval (y g), fun y => role_composition_with_sign_type role e β y, hS,
    (uniformly_expressible_family.unit_avoidance_subset (I := Unit) (T := T) (valuation_bound_at_level (J := J) (index_type_third_coproduct := index_type_third_coproduct) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => injectivity_of_role_evaluation (role := role) (tag := fun y => singleton_submodule e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (sign_type_from_embedding e β) (fun j k => embedding_component_injective e j k) (fun j k => depends_on_single_coord.projection_2 _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine is_morphism_data.mv_polynomial_eval (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [boolean_component_weight z]
    exact equiv_modulo_i.height_prod_le fun g _ => equiv_modulo_i.height_prod_le fun j _ => hβ _
  · exact central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun u _ => (central_idempotent_structure.height_prod_le fun g _ => flatness_property_of _).mul
      (is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _).term_soudpy
  · refine multi_step_construction.valuation_monotone_pow (multi_step_construction.sum_bound_by_pow (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      multi_step_construction.mul_valuation_left_bound (hL _).1 (is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.sign_type_construction

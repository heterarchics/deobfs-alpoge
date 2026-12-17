module

public import Proofs.mono_product_construction

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.sign_type_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section

def prop_to_sign (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def sign_to_pair (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma sign_roundtrip (s : SignType) : prop_to_sign (sign_to_pair s 0) (sign_to_pair s 1) = s := by cases s <;> simp [prop_to_sign, sign_to_pair]

section section_scope_13
variable {J option_bool_fin_sum_type Q N : Type}

structure surjective_role_structure (role : Q × N → J ⊕ option_bool_fin_sum_type) : Prop where
  shift_join : ∀ j, ∃ p, role p = .inl j
  local_factor_poly : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_surjective_role [Fintype J] [Fintype option_bool_fin_sum_type] [Fintype Q] [Fintype N] [Nonempty option_bool_fin_sum_type] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card option_bool_fin_sum_type + n ≤ card N) : ∃ role : Q × N → J ⊕ option_bool_fin_sum_type, surjective_role_structure role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (option_bool_fin_sum_type ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty option_bool_fin_sum_type›
  let build_triple : Q × Fin n → J ⊕ option_bool_fin_sum_type := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ option_bool_fin_sum_type := Function.extend f (Sum.elim .inr fun a => build_triple (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, build_triple, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {coproduct_type Kv : Type} {role : Q × N → J ⊕ (coproduct_type → F)}

def encode_node (role : Q × N → J ⊕ (coproduct_type → F)) (tb : (coproduct_type → F) → Kv → F) (tag : J → coproduct_type → F) (val : J → Kv → F)
    (p : Q × N × (coproduct_type ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma role_product_decomposition [Fintype J] [Fintype Q] (h : surjective_role_structure role) (tb : (coproduct_type → F) → Kv → F) (tag : J → coproduct_type → F)
    (val : J → Kv → F) : ∏ q, valid_construction (fun p => encode_node role tb tag val (q, p)) = ∏ j, is_unit_of_is_unit_submodule (val j = tb (tag j)) := by
  simp only [valid_construction, prod_ite_eq_ite_all]
  refine prop_to_field_indicator_iff ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.shift_join j
    obtain ⟨b, hb⟩ := h.local_factor_poly q (tag j)
    funext k
    simpa [encode_node, ha, hb] using H q a b (fun k => by simp [encode_node, ha, hb]) k
  · have key : ∀ a, encode_node role tb tag val (q, a, .inr k) = tb (fun k => encode_node role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [encode_node]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma role_dispatch_preserves_property {ι : Type} [Nonempty ι] (tb : (coproduct_type → F) → Kv → F) {tag : (ι → F) → J → coproduct_type → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, depends_on_single_coord (tag · j k)) (h2 : ∀ j k, depends_on_single_coord (val · j k)) (p : Q × N × (coproduct_type ⊕ Kv)) :
    depends_on_single_coord fun x => encode_node role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [encode_node]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact depends_on_single_coord.const _
end section_scope_13

section multivariate_eval
variable {J index_type_third_coproduct coproduct_type : Type} [Fintype J] {i d : ℕ}

abbrev main_hypotheses_bundle_transcendence_main_implications (J : Type) (i d : ℕ) := Unit ⊕ J × (alg_indep_finite_dim i d ⊕ Fin 2)

def log_base_ratio (u : alg_indep_finite_dim i d ⊕ Fin 2 → F) : nnreal_weighted_index := mono_product_construction (fun a => u (.inl a)) * (prop_to_sign (u (.inr 0)) (u (.inr 1)) : nnreal_weighted_index)

def multivariate_eval (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (y (.inr (.inl ())) = 0) * ∏ j, log_base_ratio fun a => y (.inr (.inr (j, a)))

lemma nonvanishing_under_val [V : Val] (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_int_pair d)) :
    expressible_by_small_circuit (1 + card J * ((i + 1) * 1 + 1)) (multivariate_eval (J := J) (index_type_third_coproduct := index_type_third_coproduct) (i := i) (d := d)) := by
  have frame_derivative_formula : ∀ a : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d, depends_on_single_coord fun y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F => y a := depends_on_single_coord.block_to_move
  refine (expressible_by_small_circuit.multiset_nil (frame_derivative_formula (.inr (.inl ()))) (frame_derivative_formula (.inr (.inl ()))) (frame_derivative_formula (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (measurable_finprod fun j => expressible_by_small_circuit.mul ?_ ?_)
  · exact degree_monotone_circuit_complexity_encoding (measurable_finprod fun l : Fin (i + 1) => expressible_by_small_circuit.local_factor_poly (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => frame_derivative_formula (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact expressible_by_small_circuit.val (frame_derivative_formula (.inr (.inr (j, .inr 0)))) (frame_derivative_formula (.inr (.inr (j, .inr 1)))) (frame_derivative_formula (.inr (.inl ())))
      fun a b _ => (prop_to_sign a b : nnreal_weighted_index)

lemma univariate_degree_bound_sign_type_construction {D : ℕ} (hD : 2 ^ d ≤ D) (u : alg_indep_finite_dim i d ⊕ Fin 2 → F) : norm_from_origin D (log_base_ratio u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := weight_mul_le_circuit_complexity_encoding
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (mono_product_degree_bound hD _) (is_sign_type_value.coe _).bounded_z_le_R (norm_nonneg_normed_cone_structure_2 _ _) (by positivity)
    _ = _ := mul_one _

lemma multivariate_degree_bound {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) :
    norm_from_origin D (multivariate_eval y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := weight_mul_le_circuit_complexity_encoding
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (weight_valuation_le_one _) ((weight_finset_prod_le_circuit_complexity_encoding _ _).trans
        (prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 _ _) fun _ _ => univariate_degree_bound_sign_type_construction hD _)) (norm_nonneg_normed_cone_structure_2 _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma multivariate_nonvanishing_coefficient (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) : support_in_range 0 (i + 1) (multivariate_eval y) :=
  (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.finprod_2 fun _ _ => (mono_product_vanishing _).mul (is_sign_type_value.coe _).poly_range_in_domain)

def singleton_submodule (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) (j : J) : coproduct_type → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def pivot_count_bound (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (β : (index_type_third_coproduct → F) → (alg_indep_finite_dim i d → F) → SignType) (t : coproduct_type → F) : Fin 2 → F :=
  sign_to_pair (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma embedding_preserves_structure_sign_type_construction (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (j : J) (k : coproduct_type) : depends_on_single_coord (singleton_submodule e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [singleton_submodule, e.injective.extend_apply]
    cases a <;> exact depends_on_single_coord.block_to_move _
  · simp only [singleton_submodule, Function.extend_apply' _ _ _ h]
    exact depends_on_single_coord.const _

omit [Fintype J] in
lemma sign_type_evaluation_expansion (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (β : (index_type_third_coproduct → F) → (alg_indep_finite_dim i d → F) → SignType)
    (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) (j : J) :
    pivot_count_bound e β (singleton_submodule e y j) = sign_to_pair (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [pivot_count_bound, singleton_submodule, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_product_sign_type_identity (β : (alg_indep_finite_dim i d → F) → SignType) :
    ∑ u : alg_indep_finite_dim i d ⊕ Fin 2 → F, log_base_ratio u * is_unit_of_is_unit_submodule ((fun k => u (.inr k)) = sign_to_pair (β fun a => u (.inl a))) =
      ∑ φ, mono_product_construction φ * (β φ : nnreal_weighted_index) := by
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  refine sum_congr rfl fun φ _ => ?_
  simp only [log_base_ratio, Sum.elim_inl, Sum.elim_inr, mul_comm _ (is_unit_of_is_unit_submodule _)]
  rw [sum_ite_eq_right (sign_to_pair (β φ)) fun v => mono_product_construction φ * (prop_to_sign (v 0) (v 1) : nnreal_weighted_index), sign_roundtrip]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (coproduct_type → F)}

def bounded_solution_finset (role : Q × N → J ⊕ (coproduct_type → F)) (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (β : (index_type_third_coproduct → F) → (alg_indep_finite_dim i d → F) → SignType)
    (y : (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F) : Q × N × (coproduct_type ⊕ Fin 2) → F :=
  encode_node role (pivot_count_bound e β) (singleton_submodule e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma product_sum_factorization_sign_type_construction_2 (h : surjective_role_structure role) (e : index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ coproduct_type) (β : (index_type_third_coproduct → F) → (alg_indep_finite_dim i d → F) → SignType) (x : J × index_type_third_coproduct → F) :
    ∑ u : main_hypotheses_bundle_transcendence_main_implications J i d → F, multivariate_eval (Sum.elim x u) * ∏ q, valid_construction (fun p => bounded_solution_finset role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, mono_product_construction φ * (β (fun k => x (j, k)) φ : nnreal_weighted_index) := by
  simp only [bounded_solution_finset, role_product_decomposition h, sign_type_evaluation_expansion, multivariate_eval, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_product_sign_type_identity]
  rw [sum_split_sum_type_circuit_complexity_encoding_2, ← sum_prod_distrib_finite, ← sum_curry_pair_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_indicator_unique_exists (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, prop_to_field_indicator_true, one_mul]
end multivariate_eval

lemma product_degree_bound_sign_type_construction {T D n : ℕ} {f : bool_vec T → nnreal_weighted_index} (h : ∀ g, norm_from_origin D (f g) ≤ 2 ^ n) : norm_from_origin D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := weight_finset_prod_le_circuit_complexity_encoding _ _
    _ ≤ ∏ _g : bool_vec T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma lemma_nat_inequality {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {dual_pair_separation : Frame} {T i c h D₁ m d k W : ℕ} {J index_type_third_coproduct : Type} [Fintype J] [Fintype index_type_third_coproduct]
    {E : (index_type_third_coproduct → F) → nnreal_weighted_index} (hE : ∀ x, norm_from_origin D₁ (E x) ≤ 2 ^ m ∧ support_in_range 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ dual_pair_separation.D) (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_int_pair d)) (h3 : card index_type_third_coproduct + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : dual_pair_separation.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + dual_pair_separation.s ≤ h) :
    localization_hypothesis dual_pair_separation i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (coproduct_type := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => sign_type_existence h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (index_type_third_coproduct ⊕ alg_indep_finite_dim i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := lemma_nat_inequality (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_surjective_role (J := J) (option_bool_fin_sum_type := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card index_type_third_coproduct)]
  have hA : card (main_hypotheses_bundle_transcendence_main_implications J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : bool_vec T → (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F, norm_from_origin dual_pair_separation.D (∏ g, multivariate_eval (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => product_degree_bound_sign_type_construction fun g => (multivariate_degree_bound h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : bool_vec T → (J × index_type_third_coproduct) ⊕ main_hypotheses_bundle_transcendence_main_implications J i d → F, support_in_range 0 (i + 1) (∏ g, multivariate_eval (x g)) :=
    fun x => support_in_range.finprod_2 fun g _ => multivariate_nonvanishing_coefficient _
  have hs : ∀ x : bool_vec T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, is_sign_type_value (product_without_bool_split x) :=
    fun x => is_sign_type_value.finprod_2 fun g => is_sign_type_value.finprod_2 fun q => is_sign_type_value.is_unit_of_is_unit_submodule _
  refine ⟨main_hypotheses_bundle_transcendence_main_implications J i d, inferInstance, fun x => ∏ g, multivariate_eval (x g), bounded_solution_finset role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    role_dispatch_preserves_property _ (embedding_preserves_structure_sign_type_construction e) fun j t => depends_on_single_coord.block_to_move _, fun h' => ?_⟩
  · refine (uniformly_expressible_family.center_subring (nonvanishing_under_val hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine rank_approximation_property.approx_eq_base_case (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => support_in_range.growth_bound_finset_sum fun u _ => (he _).mul (hs _).poly_range_in_domain) (fun z _ _ => ?_) hc
  · simp only [product_without_bool_split, ← prod_mul_distrib]
    rw [sum_prod_distrib_finite fun g u => multivariate_eval (Sum.elim (z g) u) * ∏ q, valid_construction fun p => bounded_solution_finset role e β (Sum.elim (z g) u) (q, p)]
    simp only [product_sum_factorization_sign_type_construction_2 hr]
    exact equiv_modulo_i.finprod_2 fun g _ => equiv_modulo_i.finprod_2 fun j _ => hβ _
  · have hu : (card (bool_vec T → main_hypotheses_bundle_transcendence_main_implications J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (bool_vec T → main_hypotheses_bundle_transcendence_main_implications J i d → F) = 2 ^ (card (main_hypotheses_bundle_transcendence_main_implications J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := weight_finset_sum_le_public _ _
      _ ≤ ∑ _u : bool_vec T → main_hypotheses_bundle_transcendence_main_implications J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          weight_mul_le_circuit_complexity_encoding.trans (mul_le_mul (hn _) (hs _).bounded_z_le_R (norm_nonneg_normed_cone_structure_2 _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.sign_type_construction

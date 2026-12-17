module
public import Proofs.tensor_decomposition_circuit
public import Proofs.bounded_walk_frequency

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

open bounded_approximation_arrays

@[reducible] def Val.mk_interval (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.marginalize (V V' : Val) : Val := ⟨V.a + V'.a, V.taylor_coefficient_matrix ⊕ V'.taylor_coefficient_matrix, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.val_index_in_range (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.mk_interval lo k φ).compatibility_condition_extension_data_boundedness j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.val_bound_widening (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.mk_interval lo k φ).valid_encoding_structure_conditional_midpoint_protocol D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.val_le_self_join : V.Le (V.marginalize V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.val_le_join_right : V'.Le (V.marginalize V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.compatibility_condition_extension_data_boundedness.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.compatibility_condition_extension_data_boundedness j ψ) (h' : V.Le V') : V'.compatibility_condition_extension_data_boundedness j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', h_coeff_eq_5, h2'⟩ := h' t
  exact ⟨t', e.trans e', h_coeff_eq_5 ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.valid_encoding_structure_conditional_midpoint_protocol.marginalize (h : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (h' : V'.valid_encoding_structure_conditional_midpoint_protocol D lo hi) : (V.marginalize V').valid_encoding_structure_conditional_midpoint_protocol D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.valid_encoding_structure_conditional_midpoint_protocol.mono (h : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.valid_encoding_structure_conditional_midpoint_protocol D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma card_formula_circuit_complexity_encoding_3 : card (@circuit_element V) = 6561 + card V.taylor_coefficient_matrix * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

def make_partition_params (K C C' l : ℕ) : parameter_tuple_circuit_complexity_encoding := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * is_pow_of_succ (2 ^ l)⟩

def iterate_bound_arithmetic (a e K n₀ : ℕ) : Prop := ∀ (vector_entries_in_subring : Val) (D₁ i₀ l I C C' n M γ index_degree : ℕ), vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol D₁ 0 i₀ → 1 ≤ I →
  vector_entries_in_subring.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@circuit_element vector_entries_in_subring) + a * I < 2 ^ index_degree →
  ∃ (V : Val) (E : (node_data_type (a * I + 1) M γ index_degree l (vector_entries_in_subring.a + a + 1) ⊕ sigma_pair_index_type (a * I + 1) M × bool_vec l → F) → valuation_and_derivative_properties),
    V.valid_encoding_structure_conditional_midpoint_protocol D₁ 0 (i₀ + e * I) ∧ V.a = vector_entries_in_subring.a + K * n ∧ card V.taylor_coefficient_matrix ≤ card vector_entries_in_subring.taylor_coefficient_matrix + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, norm_from_origin D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((vector_entries_in_subring.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * is_pow_of_succ (2 ^ l)))) ∧
      support_in_range 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@circuit_element vector_entries_in_subring) + a * I + index_degree ≤ q → vector_entries_in_subring.a + a + 1000 ≤ q → l ≤ q →
      @expressible_by_small_circuit V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * is_pow_of_succ (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Pl : Type) [Fintype Pl] (P : approx_params) (idx_2 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T' → (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D → P.i₀ = i₀ → P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * is_pow_of_succ (2 ^ l)) + 3) + P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ P.h →
      (make_partition_params K C C' l).parameter_constraints_modular_lift_approximations P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ idx_2 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ idx_2 true * 2 ^ M →
      ∀ f : (bool_vec T → Pl → F) → valuation_and_derivative_properties, @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f →
        tensor_rank_existence P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + index_degree + (vector_entries_in_subring.a + a + 1) * (l + (a * I + 1))) (2 ^ M) idx_2 E
          fun x : Pl × bool_vec T' → polynomial_function l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma aux_function_lower_bound (w : ℕ) : 1 ≤ is_pow_of_succ w := by
  unfold is_pow_of_succ; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def data_structure_indexed_norm_entropy_fiber {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ₁ → V.compatibility_condition_extension_data_boundedness j φ₂ →
        @exists_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * is_pow_of_succ (2 ^ l)) ∧
          @exists_group_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * is_pow_of_succ (2 ^ l)) _ _ _ _ _ fl β ld

private lemma card_ineq_simple {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma card_ineq_product {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma main_construction_from_partition {rho_lift_mul β K C C' n l D j : ℕ} {φ} (h : sign_type_approximability 4 rho_lift_mul C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (rho_lift_mul + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.compatibility_condition_extension_data_boundedness j φ) :
    @exists_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * is_pow_of_succ (2 ^ l)) := by
  have h_cubic_bound_4 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (card_ineq_simple hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := aux_function_lower_bound (2 ^ l)
  refine exists_bounded_array.mono (extend_2 hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (rho_lift_mul * 2 ^ l * is_pow_of_succ (2 ^ l) + 2 ^ l) ≤ 1000 * (rho_lift_mul + 1) * 2 ^ l * is_pow_of_succ (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * is_pow_of_succ (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := card_ineq_product (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show rho_lift_mul * 2 ^ l * is_pow_of_succ (2 ^ l) ≤ K * 2 ^ l * is_pow_of_succ (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma main_construction_from_group_action {k d β ld bounded_kernel_set b K C C' n l D j : ℕ} {g : Fin d → bool_vec k} {φ}
    (h : phi_bounded_property g β ld bounded_kernel_set C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < bounded_kernel_set) (h1 : bounded_kernel_set ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.compatibility_condition_extension_data_boundedness j φ) :
    @exists_group_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * is_pow_of_succ (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (card_ineq_simple hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine exists_group_bounded_array.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using card_ineq_product (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma existence_of_K_n (h₁ : dyadic_decomposition_complexity_conjecture) {k d β ld galois_topology_filter b bounded_kernel_set : ℕ} {g : Fin d → bool_vec k} (h0 : 0 < bounded_kernel_set)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → bounded_kernel_set * (C + b) ≤ C' → galois_topology_filter * (C + C') ^ 3 ≤ n → ∃ φ, phi_bounded_property g β ld bounded_kernel_set C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ data_structure_indexed_norm_entropy_fiber (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨evaluation_norm_bound, h_approx_bound_4, rho_lift_mul, h_rho_cond_2, hq⟩ := existence_of_approximation_circuit_complexity_encoding_3 h₁ 4
  obtain ⟨K, hK1, hK2, h_one_le_pow_2, residue_ring_hom⟩ : ∃ K, 160 * (1 + h_approx_bound_4) ≤ K ∧ 1000 * (rho_lift_mul + 1) ≤ K ∧ bounded_kernel_set * (1 + b) ≤ K ∧ 16 + bounded_kernel_set ≤ K :=
    ⟨160 * (1 + h_approx_bound_4) + 1000 * (rho_lift_mul + 1) + bounded_kernel_set * (1 + b) + (16 + bounded_kernel_set), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) h_one_le_pow_2
  refine ⟨K, evaluation_norm_bound + galois_topology_filter, by omega, ?_⟩
  intro D l C C' n hC intro_hypothesis_4 hn hl is_min_on_point hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := card_ineq_product (c := 160) (K := K) (b := h_approx_bound_4) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (card_ineq_product hC h_one_le_pow_2 |>.trans intro_hypothesis_4)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, bounded_kernel_set * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (card_ineq_simple hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (card_ineq_simple hC hb hD)), fun V j h1 h2 =>
      ⟨main_construction_from_partition hφ₁ hC hK1 hK2 hl is_min_on_point hD V h1, main_construction_from_group_action hφ₂ hC h0 (by omega) hb hl is_min_on_point hD V h2⟩⟩
  have := Nat.mul_le_mul_right n residue_ring_hom
  nlinarith

private lemma extend_val_with_sign_constraints {vector_entries_in_subring : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.valid_encoding_structure_conditional_midpoint_protocol D 0 (i₀ + m) ∧ V.a = vector_entries_in_subring.a + A ∧ card V.taylor_coefficient_matrix ≤ card vector_entries_in_subring.taylor_coefficient_matrix + 2 * m ∧ vector_entries_in_subring.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.compatibility_condition_extension_data_boundedness j φ₁ ∧ V.compatibility_condition_extension_data_boundedness j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.mk_interval i₀ m φ₁).marginalize (Val.mk_interval i₀ m φ₂)
  refine ⟨vector_entries_in_subring.marginalize (T.marginalize pad), ?_, ?_, ?_, Val.val_le_self_join, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).marginalize
      (((Val.val_bound_widening h₁ (Nat.zero_le _) le_rfl).marginalize (Val.val_bound_widening h₂ (Nat.zero_le _) le_rfl)).marginalize fun t => t.elim)
  · show vector_entries_in_subring.a + (a₁ + a₂ + (A - (a₁ + a₂))) = vector_entries_in_subring.a + A
    omega
  · show card (vector_entries_in_subring.taylor_coefficient_matrix ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.val_index_in_range (k := m) h1 h2).mono (V' := T) Val.val_le_self_join).mono (V' := T.marginalize pad)
      Val.val_le_self_join).mono Val.val_le_join_right
  · exact (((Val.val_index_in_range (k := m) h1 h2).mono (V' := T) Val.val_le_join_right).mono (V' := T.marginalize pad)
      Val.val_le_self_join).mono Val.val_le_join_right

private lemma injective_nonzero_coding_into_fin {A : Type} [Fintype A] {index_degree : ℕ} (h : card A < 2 ^ index_degree) :
    ∃ cd : A → Fin index_degree → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := option_injective_embedding_into_functions (K := Fin index_degree) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma core_implies_circuit_complexity_encoding {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : data_structure_indexed_norm_entropy_fiber fl β ld K n₀) (hc : Core a e fl β ld) : iterate_bound_arithmetic a e K n₀ := by
  intro vector_entries_in_subring D₁ i₀ l I C C' n M γ index_degree v_continuous_on hI hα hC intro_hypothesis_4 hn hl is_min_on_point hD hγ h_intro_var_27 hM diophantine_approximation_property_holds_integral_extension_auto
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC intro_hypothesis_4 hn hl is_min_on_point hD
  obtain ⟨V, witt_vector_property, main_result_instance_witt_vector_weight_filtration, h_tsum_eq, h_measure_bound_4, has_fderiv_series⟩ := extend_val_with_sign_constraints (e * I) v_continuous_on ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := aux_function_lower_bound (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * is_pow_of_succ (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * is_pow_of_succ (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, h_compact_covering, h_twenty_over_r_lt_a, hbase, h_basis_change⟩ := hc vector_entries_in_subring V D₁ i₀ l (K * 2 ^ l * is_pow_of_succ (2 ^ l)) I (make_partition_params K C C' l) hD0 h_measure_bound_4 v_continuous_on hs hI hα
    fun j h1 h2 => hXR V j (has_fderiv_series j h1 h2).1 (has_fderiv_series j h1 h2).2
  obtain ⟨cd, c_injective, hc0⟩ := injective_nonzero_coding_into_fin (A := 𝓜.bool_prod_fin_succ2) (lt_of_le_of_lt h_compact_covering diophantine_approximation_property_holds_integral_extension_auto)
  let emb : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (vector_entries_in_subring.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := h_twenty_over_r_lt_a k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, product_over_sigma_def emb cd (a * I + 1) M γ, witt_vector_property, main_result_instance_witt_vector_weight_filtration, h_tsum_eq, zero_eq_one_circuit_complexity_encoding emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P idx_2 hy hPl hn₁ hT' hσ h_divisor hi₀ h_eval_factor hc' h_main_hypothesis_2 h_remaining_24 h_main_3 f hf => ?_⟩
  · exact degree_and_range_bound emb cd c_injective (fun k x => ⟨(hbase k).ball_bounds witt_vector_property (fun r => x r.1 r.2),
      (hbase k).bounded_complexity_in_range witt_vector_property (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact main_bound_theorem_circuit_complexity_encoding emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := h_basis_change T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ h_divisor hi₀ h_eval_factor (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * is_pow_of_succ (2 ^ l)) + K * 2 ^ l * is_pow_of_succ (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') h_main_hypothesis_2 f hf
    exact sequence_finset emb c_injective hc0 hP rfl hγ h_intro_var_27 hM' idx_2 (by simpa [Fintype.card_prod] using h_remaining_24) h_main_3

theorem threshold_time (h₁ : dyadic_decomposition_complexity_conjecture) (h₂ : spanning_set_decomposition_conjecture) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ iterate_bound_arithmetic a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := existence_of_approximation_data_bounded_approximation_arrays h₂
  obtain ⟨ν, k₀, construction_bound⟩ := core_construction (iterative_update_exists_gamma uniform_bounded_frequency_holds) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, h_degree_eq_3, hβ, h_log_nonneg_49, galois_topology_filter, b, bounded_kernel_set, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := construction_bound k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using h_log_nonneg_49)
  obtain ⟨K, n₀, hK, hT⟩ := existence_of_K_n h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, core_implies_circuit_complexity_encoding hK hT hC⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding

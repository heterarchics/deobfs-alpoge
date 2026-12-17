module

public import Proofs.circuit_complexity_encoding_8
public import Proofs.bounded_walk_dispersion

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

@[reducible] def Val.mk_interval (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.eval_finset_sum_valuation_height_bounds_5 (V V' : Val) : Val := ⟨V.a + V'.a, V.full_partition_conditions ⊕ V'.full_partition_conditions, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.interval_membership (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.mk_interval lo k φ).compatibility_condition_extension_data_boundedness j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.bounded_by (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.mk_interval lo k φ).valid_encoding_structure_conditional_midpoint_protocol D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.le_sum_left : V.Le (V.eval_finset_sum_valuation_height_bounds_5 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.le_sum_right : V'.Le (V.eval_finset_sum_valuation_height_bounds_5 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.compatibility_condition_extension_data_boundedness.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.compatibility_condition_extension_data_boundedness j ψ) (h' : V.Le V') : V'.compatibility_condition_extension_data_boundedness j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.valid_encoding_structure_conditional_midpoint_protocol.eval_finset_sum_valuation_height_bounds_5 (h : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (h' : V'.valid_encoding_structure_conditional_midpoint_protocol D lo hi) : (V.eval_finset_sum_valuation_height_bounds_5 V').valid_encoding_structure_conditional_midpoint_protocol D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.valid_encoding_structure_conditional_midpoint_protocol.mono (h : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.valid_encoding_structure_conditional_midpoint_protocol D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_formula_circuit_complexity_encoding_2 : card (@circuit_element V) = 6561 + card V.full_partition_conditions * (4 * 4 ^ V.a) := by
  have main_existence_with_valuation_bounds_valuation_bounds_existence : card SignType = 3 := rfl
  simp [main_existence_with_valuation_bounds_valuation_bounds_existence]
end

def make_partition_params (K C C' l : ℕ) : parameter_tuple_circuit_complexity_encoding := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * log_cubed_bound (2 ^ l)⟩

def iterate_bound_arithmetic (a e K n₀ : ℕ) : Prop := ∀ (vector_entries_in_subring : Val) (D₁ i₀ l I C C' n M γ index_degree : ℕ), vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol D₁ 0 i₀ → 1 ≤ I →
  vector_entries_in_subring.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@circuit_element vector_entries_in_subring) + a * I < 2 ^ index_degree →
  ∃ (V : Val) (E : (node_data_type (a * I + 1) M γ index_degree l (vector_entries_in_subring.a + a + 1) ⊕ sigma_pair_index_type (a * I + 1) M × bool_vec l → F) → nnreal_weighted_index),
    V.valid_encoding_structure_conditional_midpoint_protocol D₁ 0 (i₀ + e * I) ∧ V.a = vector_entries_in_subring.a + K * n ∧ card V.full_partition_conditions ≤ card vector_entries_in_subring.full_partition_conditions + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, poly_resultant D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((vector_entries_in_subring.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * log_cubed_bound (2 ^ l)))) ∧
      support_in_range 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@circuit_element vector_entries_in_subring) + a * I + index_degree ≤ q → vector_entries_in_subring.a + a + 1000 ≤ q → l ≤ q →
      @expressible_by_small_circuit V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * log_cubed_bound (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Pl : Type) [Fintype Pl] (P : approx_params) (idx_2 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T' → (vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.dual_pair_separation.D → P.i₀ = i₀ → P.dual_pair_separation.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * log_cubed_bound (2 ^ l)) + 3) + P.dual_pair_separation.s ≤ P.h →
      (make_partition_params K C C' l).tendsto_cubic_bound P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ idx_2 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ idx_2 true * 2 ^ M →
      ∀ f : (bool_vec T → Pl → F) → nnreal_weighted_index, @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f →
        displacement_control_property P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + index_degree + (vector_entries_in_subring.a + a + 1) * (l + (a * I + 1))) (2 ^ M) idx_2 E
          fun x : Pl × bool_vec T' → boolean_formula l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma gl_lift_to_subring_positive (w : ℕ) : 1 ≤ log_cubed_bound w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def data_structure_indexed_norm_entropy_fiber {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.compatibility_condition_extension_data_boundedness j φ₁ → V.compatibility_condition_extension_data_boundedness j φ₂ →
        @exists_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * log_cubed_bound (2 ^ l)) ∧
          @exists_group_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * log_cubed_bound (2 ^ l)) _ _ _ _ _ fl β ld

private lemma bound_sum_times_n {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma bound_c_times_sum {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma first_covering_from {rho_lift_mul β K C C' n l D j : ℕ} {φ} (h : sign_type_approximability 4 rho_lift_mul C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (rho_lift_mul + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.compatibility_condition_extension_data_boundedness j φ) :
    @exists_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * log_cubed_bound (2 ^ l)) := by
  have product_upper_set := h.2 V D j (2 ^ l) 4 hV (bound_sum_times_n hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * log_cubed_bound (2 ^ l) := Nat.le_mul_of_pos_right _ (gl_lift_to_subring_positive _)
  refine (array_from_group_bound product_upper_set).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (rho_lift_mul * 2 ^ l * log_cubed_bound (2 ^ l) + 2 ^ l) ≤ 1000 * (rho_lift_mul * 2 ^ l * log_cubed_bound (2 ^ l) + 2 ^ l * log_cubed_bound (2 ^ l)) := by omega
      _ = 1000 * (rho_lift_mul + 1) * 2 ^ l * log_cubed_bound (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * log_cubed_bound (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (bound_c_times_sum hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma second_covering_from {k d β ld bounded_kernel_set b K C C' n l D j : ℕ} {g : Fin d → bool_vec k} {φ}
    (h : phi_bounded_property g β ld bounded_kernel_set C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < bounded_kernel_set) (h1 : bounded_kernel_set ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.compatibility_condition_extension_data_boundedness j φ) :
    @exists_group_bounded_array V D j (make_partition_params K C C' l) l (K * 2 ^ l * log_cubed_bound (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : bounded_kernel_set * 2 ^ l * log_cubed_bound (2 ^ l) ≤ K * 2 ^ l * log_cubed_bound (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (bound_sum_times_n hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using bound_c_times_sum (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma derive_sign_function_existence (h₁ : dyadic_decomposition_complexity_conjecture) {k d β ld galois_topology_filter b bounded_kernel_set : ℕ} {g : Fin d → bool_vec k} (h0 : 0 < bounded_kernel_set)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → bounded_kernel_set * (C + b) ≤ C' → galois_topology_filter * (C + C') ^ 3 ≤ n → ∃ φ, phi_bounded_property g β ld bounded_kernel_set C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ data_structure_indexed_norm_entropy_fiber (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨evaluation_norm_bound, h_approx_bound, rho_lift_mul, -, hq⟩ := existence_of_approximation_circuit_complexity_encoding_2 h₁ 4
  have hb : 1 + b ≤ bounded_kernel_set * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ : ∃ K, 160 * (1 + h_approx_bound) ≤ K ∧ 1000 * (rho_lift_mul + 1) ≤ K ∧ bounded_kernel_set * (1 + b) ≤ K ∧ 16 + bounded_kernel_set ≤ K :=
    ⟨160 * (1 + h_approx_bound) + 1000 * (rho_lift_mul + 1) + bounded_kernel_set * (1 + b) + (16 + bounded_kernel_set), by omega, by omega, by omega, by omega⟩
  refine ⟨K, evaluation_norm_bound + galois_topology_filter, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((bound_c_times_sum hC ceiling_quotient_formula).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((bound_c_times_sum hC unit_shift_lemma).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (bound_sum_times_n hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (bound_sum_times_n hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨first_covering_from q hC ceiling_quotient_formula degree_formula_local_embedding_approximation hl hK hD V v₁, second_covering_from r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + bounded_kernel_set * n ≤ (16 + bounded_kernel_set) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ pair_four_eq_neg_2

private lemma extend_val_with_signs {vector_entries_in_subring : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : vector_entries_in_subring.valid_encoding_structure_conditional_midpoint_protocol D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.valid_encoding_structure_conditional_midpoint_protocol D 0 (i₀ + m) ∧ V.a = vector_entries_in_subring.a + A ∧ card V.full_partition_conditions ≤ card vector_entries_in_subring.full_partition_conditions + 2 * m ∧ vector_entries_in_subring.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.compatibility_condition_extension_data_boundedness j φ₁ ∧ V.compatibility_condition_extension_data_boundedness j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.mk_interval i₀ m φ₁).eval_finset_sum_valuation_height_bounds_5 (Val.mk_interval i₀ m φ₂)).eval_finset_sum_valuation_height_bounds_5 pad
  refine ⟨vector_entries_in_subring.eval_finset_sum_valuation_height_bounds_5 new, ?_, ?_, ?_, Val.le_sum_left, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).eval_finset_sum_valuation_height_bounds_5
      (((Val.bounded_by h₁ zero_le le_rfl).eval_finset_sum_valuation_height_bounds_5 (Val.bounded_by h₂ zero_le le_rfl)).eval_finset_sum_valuation_height_bounds_5 fun t => t.elim)
  · show vector_entries_in_subring.a + (a₁ + a₂ + (A - (a₁ + a₂))) = vector_entries_in_subring.a + A
    omega
  · show card (vector_entries_in_subring.full_partition_conditions ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.interval_membership l r).mono Val.le_sum_left).mono Val.le_sum_left).mono Val.le_sum_right
  · exact (((Val.interval_membership l r).mono Val.le_sum_right).mono Val.le_sum_left).mono Val.le_sum_right

private lemma injective_nonzero_coloring {A : Type} [Fintype A] {index_degree : ℕ} (h : card A < 2 ^ index_degree) :
    ∃ cd : A → Fin index_degree → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := option_injective_embedding_into_functions (A := A) (K := Fin index_degree) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma core_implies_main_property_circuit_complexity_encoding {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : data_structure_indexed_norm_entropy_fiber fl β ld K n₀) (hc : Core a e fl β ld) : iterate_bound_arithmetic a e K n₀ := by
  intro vector_entries_in_subring D i₀ l I C C' n M γ index_degree hV hI hα hC hC' hn hl is_min_on_point hD hγ hγ' hM diophantine_approximation_property_holds_integral_extension_auto
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, h_approximation_3⟩ := hT D l C C' n hC hC' hn hl is_min_on_point hD
  obtain ⟨V, ok, arity, main_construction_lemma, le, map_4⟩ := extend_val_with_signs (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have norm_quotient_bound : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * log_cubed_bound (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (gl_lift_to_subring_positive _))
  obtain ⟨𝓜, kinds, args, section_disjoint, finsupp_from_box⟩ := hc vector_entries_in_subring V D i₀ l _ I (make_partition_params K C C' l) norm_quotient_bound le hV hs hI hα
    fun j l r => h_approximation_3 V j (map_4 j l r).1 (map_4 j l r).2
  obtain ⟨cd, inj, nz⟩ := injective_nonzero_coloring (kinds.trans_lt diophantine_approximation_property_holds_integral_extension_auto)
  have em : ∀ k, 𝓜.height_bound_number_field k ↪ Fin (vector_entries_in_subring.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, product_over_sigma_def em cd (a * I + 1) M γ, ok, arity, main_construction_lemma, product_over_sigma_zero_is_one em cd nz, constructed_element_bound em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => main_bound_existence_circuit_complexity_encoding em cd section_disjoint hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨expressible_by_small_circuit.bounded_z_le_R (section_disjoint k) ok fun p => x p.1 p.2, expressible_by_small_circuit.poly_range_in_domain (section_disjoint k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P idx_2 parameter_y_at_least_one hPl hn₁ hT' hσ h_divisor hi flat lemma_nat_inequality structure_property_gamma h_linear_indep_bound linear_independence_bound_reduction_mod_ideal_transfer f hf
  refine sequence_finset em inj nz (finsupp_from_box T' T y n₁ σ₁ ε Pl P parameter_y_at_least_one hPl hn₁ hT' hσ h_divisor hi flat (le_trans ?_ lemma_nat_inequality) structure_property_gamma f hf)
    rfl hγ hγ' hM idx_2 (by simpa using h_linear_indep_bound) linear_independence_bound_reduction_mod_ideal_transfer
  have : 2 ^ l + 2 * (K * 2 ^ l * log_cubed_bound (2 ^ l)) + (make_partition_params K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * log_cubed_bound (2 ^ l)) + 3 := by
    simp only [make_partition_params]; omega
  gcongr

theorem step_three (h₁ : dyadic_decomposition_complexity_conjecture) (h₂ : spanning_set_decomposition_conjecture) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ iterate_bound_arithmetic a e K n₀ := by
  obtain ⟨K₀, existence_bounded_decomposition⟩ := main_existence_theorem_bounded_approximation_arrays_2 h₂
  obtain ⟨ν, k₀, h_construction⟩ := index_type_constructor (iterate_preserves main_uniform_bounded_frequency) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, h_beta, h_log_nonneg_14, galois_topology_filter, b, bounded_kernel_set, h_bounded_decomp, hr⟩ := existence_bounded_decomposition ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := h_construction k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) h_beta (by simpa using h_log_nonneg_14)
  obtain ⟨K, n₀, K1, hT⟩ := derive_sign_function_existence h₁ h_bounded_decomp hr
  exact ⟨a, e, K, n₀, a1, e1, K1, core_implies_main_property_circuit_complexity_encoding K1 hT hc⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding

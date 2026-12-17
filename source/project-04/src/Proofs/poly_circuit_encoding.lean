module

public import Proofs.circuit_complexity_encoding_9
public import Proofs.coefficient_abs_sum_bounds
import Proofs.partial_sum_periodicity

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma circuit_element.bounded_z_le_R (f : circuit_element) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (v) : norm_from_origin D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (is_sign_type_value.coe _).bounded_z_le_R.trans one_le_two
  · simp only [circuit_element.ev, Sum.elim_inr]
    split_ifs
    exacts [weight_mono_le_two ((hV _).2.2 _), by simp]
lemma circuit_element.poly_range_in_domain (f : circuit_element) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (v) : support_in_range lo hi (f.ev v) := by
  rcases f with f | c
  · exact (is_sign_type_value.coe _).poly_range_in_domain
  · simp only [circuit_element.ev, Sum.elim_inr]
    split_ifs
    exacts [monomial_in_band _ (hV _).1 (hV _).2.1, is_sign_type_value.one_2.poly_range_in_domain]

lemma expressible_by_small_circuit.bounded_z_le_R {Φ : (ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit s Φ) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (x) : norm_from_origin D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, norm_from_origin D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := weight_finset_prod_le_circuit_complexity_encoding ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 ..) fun c _ => (rel c).bounded_z_le_R hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := weight_finset_sum_le_public ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma expressible_by_small_circuit.poly_range_in_domain {Φ : (ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit s Φ) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (x) : support_in_range lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact support_in_range.growth_bound_finset_sum fun a _ => support_in_range.finset_prod_x fun c _ => (rel c).poly_range_in_domain hV _
omit V in
lemma Val.val_domain_valid_circuit_complexity_encoding_2 : Val.valuation_trivial.valid_encoding_structure_conditional_midpoint_protocol D lo hi := fun t => t.elim

lemma poly_eq_check [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, depends_on_single_coord (a · j)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (1000 * (card J + w + 1)) fun x => ite_one_zero (fin_function_fin_equiv_combinatorics (o x) = wt (a x)) :=
  degree_monotone_circuit_complexity_encoding (size_bound_class.fiber_card ha ho) (by omega)
lemma poly_sum_check [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_single_coord (a · j i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (1000 * (card J * (v + 1) + w + 1)) fun x => ite_one_zero (fin_function_fin_equiv_combinatorics (o x) = ∑ j, fin_function_fin_equiv_combinatorics (a x j)) :=
  degree_monotone_circuit_complexity_encoding (size_bound_class.sum_encoding_bound_weight_encoding_bounds ha ho) (by omega)
lemma poly_count_leq {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (σ : ℕ)
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) : expressible_by_small_shifted_circuit (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      ite_one_zero (∑ g, wt (a (x g)) ≤ σ) := frobenius_power_apply.mono (size_bound_class.probabilistic_bound_universal_sigma ha σ left_kernel_of_one_minus_eps) (by omega)
lemma poly_lt_check [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (ho : ∀ i, depends_on_single_coord (o · i)) : expressible_by_small_circuit (1000 * (n + w + 1)) fun x => ite_one_zero (∀ j, o x j = ite_one_zero (j.1 < fin_function_fin_equiv_combinatorics (a x))) :=
  degree_monotone_circuit_complexity_encoding (size_bound_class.threshold_encoding_bound ha ho) (by omega)

namespace uniformly_expressible_family
variable {Φ Ψ : I → (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2}
lemma of_fintype_sum {Θ : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_shifted_circuit s Θ) : uniformly_expressible_family s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, frobenius_power_apply.comp (f := fun x i => x (.inr i)) h fun _ => .block_to_move _, fun _ _ => rfl⟩
lemma implies_loc {f : (ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit s f) : uniformly_expressible_family s 0 fun (_ : I) (x : bool_vec T → ι → F) => ∏ g, f (x g) := of_fintype_sum (frobenius_power_apply.loc h)
lemma mono (h : uniformly_expressible_family s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : uniformly_expressible_family s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, frobenius_power_apply.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma fg_implies_finite_span {I' : Type} (h : uniformly_expressible_family s α Φ) (r : I' → I) : uniformly_expressible_family s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : uniformly_expressible_family s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, depends_on_single_coord (f · i)) :
    uniformly_expressible_family s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, frobenius_power_apply.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.block_to_move _, (hf i).multi_poly_index_map _]), fun _ _ => by exact r _ _⟩
lemma multi_poly_index_map (h : uniformly_expressible_family s α Φ) (r : ι → κ) : uniformly_expressible_family s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .block_to_move _
lemma mul (h : uniformly_expressible_family s α Φ) (h' : uniformly_expressible_family s' α' Ψ) : uniformly_expressible_family (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, frobenius_power_apply.mul
    (frobenius_power_apply.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .block_to_move _))
    (frobenius_power_apply.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .block_to_move _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma finset_prod_x {J : Type} [Fintype J] {Φ : J → I → (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} (h : ∀ j, uniformly_expressible_family s α (Φ j)) :
    uniformly_expressible_family (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, uniformly_expressible_family (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (implies_loc (s := 0) constant_one_is_low_complexity).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma growth_bound_finset_sum [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → main_structure_valuation_derivation_bounds_2} (h : uniformly_expressible_family s α Φ) :
    uniformly_expressible_family (card κ + s) α fun i x => ∑ b : bool_vec T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, frobenius_power_apply.sum (frobenius_power_apply.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .block_to_move _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma sum_inl_extension [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → main_structure_valuation_derivation_bounds_2} (h : uniformly_expressible_family s α Φ) (c : I → bool_vec T → κ → F) :
    uniformly_expressible_family s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    frobenius_power_apply.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .block_to_move _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @uniformly_expressible_family V _ _ _ s α Φ) : @uniformly_expressible_family V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @expressible_by_small_shifted_circuit.lift' V _ _ _ V V' h Θ q, r⟩
lemma delta_family [Fintype κ] (valuation_subring_integral : 10 ^ 8 ≤ T) {f : I → (bool_vec T × κ → F) → main_structure_valuation_derivation_bounds_2} (h : ∀ i, expressible_by_small_circuit_val (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    uniformly_expressible_family (x * T ^ 4) (x * T ^ 2) fun i (y : bool_vec T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := sum_checking_with_auxiliary_exists κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, frobenius_power_apply.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) valuation_subring_integral]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) valuation_subring_integral]
lemma over_of_apply [Fintype κ] (valuation_subring_integral : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → main_structure_valuation_derivation_bounds_2} (H : uniformly_expressible_family s α Φ)
    (r : μ → ι) (G : I → (bool_vec T × μ → F) → bool_vec T × κ → F) (h : ∀ i, transcendence_cone_data (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : uniformly_expressible_family (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((delta_family valuation_subring_integral (fun i => @measurable_precompose Val.valuation_trivial _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).multi_poly_index_map
    (Sum.map r id)).mul H).growth_bound_finset_sum.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (prop_to_field_indicator_iff (by simp [funext_iff]))).trans
      (sum_ite_eq_right (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end uniformly_expressible_family

end
end entropy_decomposition_determinant.circuit_complexity_encoding

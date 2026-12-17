module
public import Proofs.circuit_complexity_encoding_10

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
variable {ι : Type} {s b T : ℕ}

def complexity_bound_formula_circuit_complexity_encoding (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma bounded_fiber_partition (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma cardinality_bound_with_functional [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (left_kernel_of_one_minus_eps : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, depends_on_single_coord (a · j k)) (ho : ∀ j k, depends_on_single_coord (o · j k)) :
    expressible_by_small_circuit (complexity_bound_formula_circuit_complexity_encoding s b) fun x => of_submodule (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := bounded_fiber_partition J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, expressible_by_small_circuit (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => of_submodule (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine degree_monotone_circuit_complexity_encoding (function_composition_bound hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine expressible_by_small_circuit.mono (universal_quantifier_measure_bound hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = complexity_bound_formula_circuit_complexity_encoding s b := by unfold complexity_bound_formula_circuit_complexity_encoding; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

structure Val.Val_valid_encoding_pair (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  over_preserves_membership : ∀ t, W.compatibility_condition_extension_data_boundedness (V.var t) dec
  decode_encode_roundtrip_list_encoding_and_primrec_closure : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def eval_elim_helper (nm : V.taylor_coefficient_matrix → N → F) (f : @circuit_element V) (v : @height_bound_number_field V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def encode_via_invFun [Nonempty V.taylor_coefficient_matrix] (nm : V.taylor_coefficient_matrix → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def decode_with_fallback (dec : (K → F) → SignType × ℤ) (f : @circuit_element V) (v : @height_bound_number_field V → F) (o : K → F) : valuation_and_derivative_properties :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma evaluation_compatibility_circuit_complexity_encoding [Nonempty V.taylor_coefficient_matrix] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.taylor_coefficient_matrix → N → F} (hn : nm.Injective)
    (f : @circuit_element V) (v : @height_bound_number_field V → F) : decode_with_fallback dec f v (encode_via_invFun nm enc (eval_elim_helper nm f v)) = @circuit_element.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [decode_with_fallback, encode_via_invFun, eval_elim_helper, circuit_element.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.decode_encode_roundtrip_list_encoding_and_primrec_closure]

lemma of_composed_function_circuit_complexity_encoding [Nonempty ι] (nm : V.taylor_coefficient_matrix → N → F) (f : @circuit_element V) (arg : @height_bound_number_field V → ι) (k) :
    depends_on_single_coord fun x : ι → F => eval_elim_helper nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma of_composed_evaluation (h : W.Val_valid_encoding_pair V dec enc) (f : @circuit_element V) (arg : @height_bound_number_field V → ι) (o : K → ι) :
    @expressible_by_small_circuit W ι 10 fun x => decode_with_fallback dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, depends_on_single_coord fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : valuation_and_derivative_properties)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [decode_with_fallback, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact support_restriction_preserves_condition ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (expressible_by_small_circuit.lift_sign_type_complexity (h.over_preserves_membership c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma product_evaluation_cardinality_bound [Fintype K] [Fintype N] [Nonempty V.taylor_coefficient_matrix] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.taylor_coefficient_matrix → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @height_bound_number_field V → ι) (rel : C → @circuit_element V) :
    @expressible_by_small_circuit W ι (s * (b + 12) + complexity_bound_formula_circuit_complexity_encoding s b) fun x => ∏ c, @circuit_element.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with valuation_compat_3 | ⟨⟨c0⟩⟩
  · exact measurable_congr_circuit_complexity_encoding constant_one_complexity fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := cardinality_bound_with_functional (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => eval_elim_helper nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (encode_via_invFun nm enc) (fun c k => of_composed_function_circuit_complexity_encoding nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := measurable_sum_elim (B := C × K) (expressible_by_small_circuit.prod_complexity (J := Option C) (s := fun j => Option.elim j (complexity_bound_formula_circuit_complexity_encoding s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (of_submodule (∀ c, (fun k => y (.inr (c, k))) =
        encode_via_invFun nm enc fun k => eval_elim_helper nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => decode_with_fallback dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact of_composed_evaluation h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine expressible_by_small_circuit.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let residual_vector : C × K → F := fun p => encode_via_invFun nm enc (eval_elim_helper nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, of_submodule (y = residual_vector) *
          ∏ c, decode_with_fallback dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply prop_to_field_indicator_iff; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [indicator_delta_right]; exact Finset.prod_congr rfl fun c _ => evaluation_compatibility_circuit_complexity_encoding h hn _ _

lemma lifting_opaque_property_complexity [Fintype K] [Fintype N] [Nonempty V.taylor_coefficient_matrix] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.taylor_coefficient_matrix → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties}
    (H : @expressible_by_small_shifted_circuit V _ _ s Θ) : @expressible_by_small_shifted_circuit W _ _ (s * (b + 13) + complexity_bound_formula_circuit_complexity_encoding s b) Θ := by
  let _ : Val := W
  obtain ⟨A, residue_norm_map, _, _, arg, rel, hA, hc_le_n, hΘ⟩ := H
  exact approx_monotone_increasing (approx_sum_type_extend (B := A) (approx_product_shift (product_evaluation_cardinality_bound h hn h1 h2 hc_le_n arg rel))) (by nlinarith) hΘ

lemma cardinality_injection_bound [Nonempty V.taylor_coefficient_matrix] (h : card V.taylor_coefficient_matrix * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.taylor_coefficient_matrix → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.taylor_coefficient_matrix ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem uniformly_expressible_family.main_complexity_bound_uniformly_expressible [Fintype K] (h : W.Val_valid_encoding_pair V dec enc) (h1 : card V.taylor_coefficient_matrix * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (H : @uniformly_expressible_family V _ _ _ s α Φ) :
    @uniformly_expressible_family W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.taylor_coefficient_matrix with hT | hT
  · refine approx_monotone_increasing (expressible_by_small_shifted_circuit.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := cardinality_injection_bound h1
  refine approx_monotone_increasing (lifting_opaque_property_complexity h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + complexity_bound_formula_circuit_complexity_encoding s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + complexity_bound_formula_circuit_complexity_encoding s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold complexity_bound_formula_circuit_complexity_encoding; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def encode_sign_int_pair (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (inv_fun_decode b (p.2 + D).toNat))

lemma sign_encoding_inverse {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if encode_sign_int_pair b D p 0 = 0 then 0 else if encode_sign_int_pair b D p 1 = 0 then 1 else -1 : SignType),
      (fin_function_fin_equiv_combinatorics (fun k : Fin b => encode_sign_int_pair b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => encode_sign_int_pair b D (σ, h) k.succ.succ) = inv_fun_decode b (h + D).toNat := by
    funext k; simp [encode_sign_int_pair]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, binary_inverse_left hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [encode_sign_int_pair]
  · simp only; omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding

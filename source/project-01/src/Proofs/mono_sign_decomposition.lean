module

public import Proofs.circuit_approximation_scheme

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

lemma mono_eq_product_powers (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : weight_data) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma mono_sign_zero_exponent (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : weight_data) := by
  rw [mono_eq_product_powers, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_zero_pair (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_conditional_state_machine_mono_2 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = is_unit_of_is_unit_submodule p * mono i a := by
  by_cases h : p <;> simp [h, mono_zero_pair]

def key_structure_pseudorandom_weight_compression (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, depends_on_single_coord (g · k)) → is_pi_partial_homeomorph 1 fun x => mono i (ψ (g x))

structure mono_data where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] mono_data.fin

lemma exists_reduced_psi {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → mono_data) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.compatibility_condition_extension_data_boundedness i φ → ∀ m, key_structure_pseudorandom_weight_compression V i (T m).ψ := by
  obtain ⟨if_then_pick⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (if_then_pick m) = m := ⟨_, Function.leftInverse_invFun if_then_pick.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine measurable_congr_circuit_complexity_encoding (is_pi_partial_homeomorph.local_factor_poly hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (if_then_pick m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact depends_on_single_coord.depends_on_single_coord_if (fun _ => hg _) fun _ => depends_on_single_coord.const _
    · exact depends_on_single_coord.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (if_then_pick m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def unit_graph_submodule {construction_data_bounded_families_cusp_forms E : Type} (f : (construction_data_bounded_families_cusp_forms → F) → E → F) (y : construction_data_bounded_families_cusp_forms ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma eq_indicator_second_component_zero {construction_data_bounded_families_cusp_forms E : Type} (f : (construction_data_bounded_families_cusp_forms → F) → E → F) (y : construction_data_bounded_families_cusp_forms ⊕ E → F) : (unit_graph_submodule f y).2 = 0 := by
  unfold unit_graph_submodule; split_ifs <;> rfl
lemma mono_eq_indicator_sum_elim {construction_data_bounded_families_cusp_forms E : Type} (i : ℕ) (f : (construction_data_bounded_families_cusp_forms → F) → E → F) (c : construction_data_bounded_families_cusp_forms → F) (a : E → F) :
    mono i (unit_graph_submodule f (Sum.elim c a)) = is_unit_of_is_unit_submodule (a = f c) :=
  (mono_conditional_state_machine_mono_2 ..).trans (by rw [mono_sign_zero_exponent]; exact mul_one _)

variable [V : Val] {ι construction_data_bounded_families_cusp_forms E closed_ball_in_X J : Type} {s i : ℕ}

lemma extend_mono_to_sum [Nonempty ι] [Fintype closed_ball_in_X] [Fintype E] {f : (construction_data_bounded_families_cusp_forms → F) → E → F} (hf : key_structure_pseudorandom_weight_compression V i (unit_graph_submodule f))
    {cd : (ι → F) → closed_ball_in_X → construction_data_bounded_families_cusp_forms → F} (hc : ∀ b k, depends_on_single_coord (cd · b k)) {Φ : (ι ⊕ closed_ball_in_X × E → F) → weight_data} (h : is_pi_partial_homeomorph s Φ) :
    is_pi_partial_homeomorph (card (closed_ball_in_X × E) + (card closed_ball_in_X + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := measurable_finprod fun b : closed_ball_in_X => hf (ι ⊕ closed_ball_in_X × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).multi_poly_index_map Sum.inl, depends_on_single_coord.G_base_variable _])
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono_eq_indicator_sum_elim, Sum.elim_inl, Sum.elim_inr, prod_ite_eq_ite_all]
  rw [← sum_ite_eq_right (fun p : closed_ball_in_X × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma compress_boolean_predicate [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (Q : ℕ → Prop) :
    is_pi_partial_homeomorph (4000 * (card J + 1)) fun x => is_unit_of_is_unit_submodule (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (poly_eq_check (w := l + 1) (fun j => (ha j).multi_poly_index_map Sum.inl) fun k => depends_on_single_coord.G_base_variable (.inr k))
    (low_degree_composition_bound (fun k => depends_on_single_coord.G_base_variable (.inr k)) fun o => is_unit_of_is_unit_submodule (Q (fin_function_fin_equiv_combinatorics o)))) (fun x => inv_fun_decode (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨encode_injective_circuit_complexity_encoding_2 h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : fin_function_fin_equiv_combinatorics (inv_fun_decode (l + 1) (wt (a x))) = wt (a x) := encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma compress_evaluation_check [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, depends_on_single_coord (act · j)) (ratio_le_sum_cross : ∀ j, depends_on_single_coord (val · j))
    (ho : ∀ j, depends_on_single_coord (out · j)) : is_pi_partial_homeomorph (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      is_unit_of_is_unit_submodule (∀ o, out x o = nth_element (act x · = 1) (val x) (ε o)) := by
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (action_value_output_checker_exists_circuit_complexity_encoding_3 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => ratio_le_sum_cross j) fun j _ => ho _) ?_) fun x => prop_to_field_indicator_iff ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, sectional_currying, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma zero_beyond_weight [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : nth_element (a · = 1) v n = 0 :=
  @nth_out_of_range Val.nil_list _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma agrees_iff_agrees_on_support [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, nth_element (a · = 1) v (ε o) = nth_element (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@sectional_congruence Val.nil_list _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨rank_in_subset (a · = 1) j, (@rank_lt_card Val.nil_list _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @nth_at_rank Val.nil_list _ _ _ _ (a · = 1) _ _ hj] using this

end state_machine_mono
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence

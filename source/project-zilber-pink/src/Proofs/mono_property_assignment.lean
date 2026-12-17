module
public import Proofs.circuit_approximation_scheme

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

lemma mono_eq_product_powers (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : p_adic_condition) * mono i (1, h) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma mono_zero_shift (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : p_adic_condition) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma mono_zero_sign (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma mono_conditional_state_machine_mono_3 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = lift_equiv p * mono i a := by
  by_cases hp : p <;> simp [hp, positive_eq_one, negative_eq_zero, mono_zero_sign]

def key_structure_pseudorandom_weight_compression (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, depends_on_single_coord (g · k)) → expressible_by_small_circuit 1 fun x => mono i (ψ (g x))

structure mono_data where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] mono_data.fin

lemma exists_bounded_assignment {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → mono_data) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.compatibility_condition_extension_data_boundedness i φ → ∀ m, key_structure_pseudorandom_weight_compression V i (T m).ψ := by
  obtain ⟨ite_choice⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun ite_choice fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun ite_choice fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.gaussian_sum_modulus (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (ite_choice m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact depends_on_single_coord.const 0
    | right j => simpa [Fin.append_right] using depends_on_single_coord.const (ι := ι) (ite_choice m j)
  · have hd : (Function.invFun ite_choice fun j => Fin.append (Function.extend (e m) (g x) 0) (ite_choice m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun ite_choice.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (ite_choice m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def section_agrees_on_neighborhood {local_chart_structure_nonvanishing_interpolation E : Type} (f : (local_chart_structure_nonvanishing_interpolation → F) → E → F) (y : local_chart_structure_nonvanishing_interpolation ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma eq_indicator_second_component_zero {local_chart_structure_nonvanishing_interpolation E : Type} (f : (local_chart_structure_nonvanishing_interpolation → F) → E → F) (y : local_chart_structure_nonvanishing_interpolation ⊕ E → F) : (section_agrees_on_neighborhood f y).2 = 0 := by
  unfold section_agrees_on_neighborhood; split_ifs <;> rfl
lemma mono_sum_elim {local_chart_structure_nonvanishing_interpolation E : Type} (i : ℕ) (f : (local_chart_structure_nonvanishing_interpolation → F) → E → F) (c : local_chart_structure_nonvanishing_interpolation → F) (a : E → F) :
    mono i (section_agrees_on_neighborhood f (Sum.elim c a)) = lift_equiv (a = f c) := by
  by_cases h : a = f c <;> simp [section_agrees_on_neighborhood, h, positive_eq_one, negative_eq_zero, mono_zero_shift]

variable [V : Val] {ι local_chart_structure_nonvanishing_interpolation E closed_ball_in_X J : Type} {s i : ℕ}

lemma extend_satisfying_assignment [Nonempty ι] [Fintype closed_ball_in_X] [Fintype E] {f : (local_chart_structure_nonvanishing_interpolation → F) → E → F} (hf : key_structure_pseudorandom_weight_compression V i (section_agrees_on_neighborhood f))
    {cd : (ι → F) → closed_ball_in_X → local_chart_structure_nonvanishing_interpolation → F} (hc : ∀ b k, depends_on_single_coord (cd · b k)) {Φ : (ι ⊕ closed_ball_in_X × E → F) → p_adic_condition} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (card (closed_ball_in_X × E) + (card closed_ball_in_X + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : closed_ball_in_X, expressible_by_small_circuit 1 fun y : ι ⊕ closed_ball_in_X × E → F =>
      mono i (section_agrees_on_neighborhood f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).project_all Sum.inl
      · simpa using depends_on_single_coord.projection_2 (Sum.inr (b, e) : ι ⊕ closed_ball_in_X × E))
  refine expressible_by_small_circuit.mono (measurable_sum_elim ((product_measure_bound hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => lift_equiv (u = fun p : closed_ball_in_X × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (indicator_delta_right (fun p : closed_ball_in_X × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, mono_sum_elim, indicator_prod_eq_forall]
  congr 1
  exact prop_to_field_indicator_iff ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma exists_assignment_detecting_property [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (Q : ℕ → Prop) :
    expressible_by_small_circuit (4000 * (card J + 1)) fun x => lift_equiv (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, depends_on_single_coord fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).project_all Sum.inl
  have hO : ∀ k : Fin (l + 1), depends_on_single_coord fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => depends_on_single_coord.projection_2 _
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive (equality_decoding_complexity hA hO) (composition_of_bounded_functions hO fun z => lift_equiv (Q (approx_norm z))))
    (fun x => inv_fun_decode (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨encode_injective_circuit_complexity_encoding_4 e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [binary_inverse_left hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma exists_assignment_matching_output [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, depends_on_single_coord (act · j)) (boolean_component_weight : ∀ j, depends_on_single_coord (val · j))
    (ho : ∀ j, depends_on_single_coord (out · j)) : expressible_by_small_circuit (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      lift_equiv (∀ o, out x o = nth_element (act x · = 1) (val x) (ε o)) := by
  refine expressible_by_small_circuit.mono (main_result_action_value_checker ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => boolean_component_weight j) (fun i _ => ho _)) ?_ fun x => prop_to_field_indicator_iff ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [sectional_currying] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [sectional_currying] using H (ε.symm i)

omit V in
lemma conditional_eval_zero_beyond_weight [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : nth_element (a · = 1) v n = 0 := by
  exact enumeration_out_of_range_zero (V₀ := Val.multiplicative_map_preserves_nilpotent) (by unfold wt at h; convert h)

omit V in
lemma conditional_eval_agreement_iff [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, nth_element (a · = 1) v (ε o) = nth_element (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@extend_congr_on_support Val.multiplicative_map_preserves_nilpotent _ _ _ _ _ H]⟩
  have hr : rank_in_subset (a · = 1) j < N :=
    lt_of_lt_of_le (enumeration_index_lt_card (V₀ := Val.multiplicative_map_preserves_nilpotent) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [enumeration_lookup_at_index (V₀ := Val.multiplicative_map_preserves_nilpotent) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding

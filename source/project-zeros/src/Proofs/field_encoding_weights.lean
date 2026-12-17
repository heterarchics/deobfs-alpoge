module
public import Proofs.boolean_multilinear_witness
public import Proofs.boolean_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma prop_indicator_eq_one_iff {p : Prop} : (of_submodule p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [of_submodule, h]
lemma prop_indicator_eq_zero_iff {p : Prop} : (of_submodule p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [of_submodule, h]

def encode_pair_to_field (t : optional_bool) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => of_submodule (t = some c)) fun r => of_submodule (∃ j, e j = r)

lemma pair_eq_iff_conditional_gate_encoding {t t' : optional_bool} {e : J → R} : boolean_component_spec (encode_pair_to_field t e) t' ↔ t = t' := by
  simp only [boolean_component_spec, encode_pair_to_field, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [of_submodule]
lemma pair_first_component_injective {J' : Type} {t t' : optional_bool} {e : J → R} {e' : J' → R} (h : encode_pair_to_field t e = encode_pair_to_field t' e') : t = t' := by
  exact (pair_eq_iff_conditional_gate_encoding.1 (h ▸ (pair_eq_iff_conditional_gate_encoding.2 rfl : boolean_component_spec (encode_pair_to_field t e) t))).symm
lemma pair_none_weight_zero (e : J → R) : boolean_component_weight (encode_pair_to_field none e) = 0 := by
  simp [boolean_component_weight, wt, encode_pair_to_field, of_submodule]
lemma pair_some_weight_one (b : Bool) (e : J → R) : boolean_component_weight (encode_pair_to_field (some b) e) = 1 := by
  simp only [boolean_component_weight, wt, encode_pair_to_field, Sum.elim_inl, prop_indicator_eq_one_iff, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma pair_type_weight_formula [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) :
    wt (encode_pair_to_field t e) = boolean_component_weight (encode_pair_to_field t e) + card J := by
  simp only [wt, boolean_component_weight, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [encode_pair_to_field, Sum.elim_inr, prop_indicator_eq_one_iff, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def vanishing_condition_conditional_gate_encoding (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma indicator_composition_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, depends_on_single_coord (a · k))
    (hθ : ∀ k, depends_on_single_coord (θ · k)) : sigma_decomposition_and_lattice D i ((2 + card R) * w) fun z => of_submodule (vanishing_condition_conditional_gate_encoding (a z) (θ z)) := by
  unfold vanishing_condition_conditional_gate_encoding
  exact sigma_decomposition_and_lattice.build_mf_scaled_t (degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun q => measurable_ternary_op (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def restrict_theta_to_j (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma pair_sum_identity [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → valuation_and_derivative_properties) :
    ∑ θ, of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field t e) θ) * H (restrict_theta_to_j e θ) = ∑ z, H z := by
  rw [← sum_extend_by_default (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (restrict_theta_to_j e θ)) (prop_to_field_indicator_iff (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [encode_pair_to_field, prop_indicator_eq_zero_iff]

def matrix_selector [Fintype M] (global_mask : M → K → F) (a : K → F) (B : M → valuation_and_derivative_properties) : valuation_and_derivative_properties := ∑ m, of_submodule (a = global_mask m) * B m

section
variable [Fintype M] {global_mask : M → K → F} {a : K → F} {B : M → valuation_and_derivative_properties}
lemma indicator_sum_at_image (h : global_mask.Injective) (m : M) : matrix_selector global_mask (global_mask m) B = B m := by
  simp only [matrix_selector, h.eq_iff, indicator_delta_left]
lemma nonzero_implies_power (h : matrix_selector global_mask a B ≠ 0) : ∃ m, a = global_mask m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul hm)⟩
lemma degree_bound_composite [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → valuation_and_derivative_properties} (ha : ∀ k, depends_on_single_coord (a · k))
    (h : ∀ m, sigma_decomposition_and_lattice D i s (B · m)) :
    sigma_decomposition_and_lattice D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => matrix_selector global_mask (a z) (B z) := by
  refine sigma_decomposition_and_lattice.pair_compat fun m => sigma_decomposition_and_lattice.mul (s := card K) ?_ (h m)
  refine sigma_decomposition_and_lattice.build_mf_scaled_t (p := fun z => a z = global_mask m) (measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun k =>
    measurable_ternary_op (ha k) (ha k) (ha k) fun u _ _ => u = global_mask m k) (by simp)) fun z => prop_to_field_indicator_iff funext_iff)
lemma sum_reindex_injective [Fintype K] (h : global_mask.Injective) {f : (K → F) → valuation_and_derivative_properties} (hf : ∀ a, f a ≠ 0 → ∃ m, a = global_mask m) :
    ∑ a, f a = ∑ m, f (global_mask m) := by
  refine (Fintype.sum_of_injective global_mask h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra kernel_nonzero_2
  obtain ⟨m, rfl⟩ := hf a kernel_nonzero_2
  exact ha ⟨m, rfl⟩
end

lemma sum_indicator_lemma {n : ℕ} (t : optional_bool) (f : Fin n → valuation_and_derivative_properties) (g : Bool → valuation_and_derivative_properties) :
    ∑ c, of_submodule (none = t) * f c + ∑ b, of_submodule (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma sd_add_card_bound [Fintype A] {T : (A → F) → (Λ → F) → valuation_and_derivative_properties} (h : ∀ u, main_sieve_estimate sd b (T u)) :
    main_sieve_estimate sd (b + card A) fun x => ∑ u, T u x := by
  exact main_sieve_estimate.sum_finite_index (by simp) h
lemma sd_zero_single_restriction (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → valuation_and_derivative_properties) :
    main_sieve_estimate sd 0 fun x => T fun a => x (r a) := by
  exact main_sieve_estimate.depends_on p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma sd_zero_two_restriction {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → valuation_and_derivative_properties) : main_sieve_estimate sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact main_sieve_estimate.depends_on p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma sd_zero_three_restriction {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (phi_sum_le_r : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → valuation_and_derivative_properties) :
    main_sieve_estimate sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine main_sieve_estimate.depends_on p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' phi_sum_le_r]
lemma sd_card_restriction [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → valuation_and_derivative_properties}
    (h : ∀ u, main_sieve_estimate sd 0 (T u)) : main_sieve_estimate sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((sd_add_card_bound fun u => (sd_zero_single_restriction r p hr fun v => of_submodule (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (indicator_delta_right _ fun u => T u x).symm
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding

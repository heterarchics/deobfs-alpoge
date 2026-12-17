module

public import Proofs.boolean_multilinear_witness
public import Proofs.good_function_indicator

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma prop_to_field_eq_one_iff {p : Prop} : (is_unit_of_is_unit_submodule p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma prop_to_field_eq_zero_iff {p : Prop} : (is_unit_of_is_unit_submodule p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def encode_pair_to_field (t : optional_bool) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => is_unit_of_is_unit_submodule (t = some c)) fun r => is_unit_of_is_unit_submodule (∃ j, e j = r)

lemma encode_injective_on_t {t t' : optional_bool} {e : J → R} : boolean_component_spec (encode_pair_to_field t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← prop_to_field_eq_one_iff (p := t = some c), ← prop_to_field_eq_one_iff (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma encode_determines_t {J' : Type} {t t' : optional_bool} {e : J → R} {e' : J' → R} (h : encode_pair_to_field t e = encode_pair_to_field t' e') : t = t' :=
  (encode_injective_on_t (e := e)).1 (by rw [h]; exact encode_injective_on_t.2 rfl)
lemma encode_none_is_zero (e : J → R) : frame_derivative_formula (encode_pair_to_field none e) = 0 := by simp [frame_derivative_formula, wt, encode_pair_to_field]
lemma eval_some_eq_one (b : Bool) (e : J → R) : frame_derivative_formula (encode_pair_to_field (some b) e) = 1 := by
  simp [frame_derivative_formula, wt, encode_pair_to_field, prop_to_field_eq_one_iff, filter_eq]
lemma weight_degree_formula [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) :
    wt (encode_pair_to_field t e) = frame_derivative_formula (encode_pair_to_field t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [frame_derivative_formula, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [encode_pair_to_field, Sum.elim_inr, prop_to_field_eq_one_iff]

def product_weighted_pair (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma vanishing_degree_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, depends_on_single_coord (a · k))
    (hθ : ∀ k, depends_on_single_coord (θ · k)) : sigma_decomposition_and_lattice D i ((2 + card R) * w) fun z => is_unit_of_is_unit_submodule (product_weighted_pair (a z) (θ z)) :=
  .indicator_is_good ((measurable_forall fun q => measurable_ternary_op (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def restrict_theta_to_j (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_over_theta_identity [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → nnreal_weighted_index) :
    ∑ θ, is_unit_of_is_unit_submodule (product_weighted_pair (encode_pair_to_field t e) θ) * H (restrict_theta_to_j e θ) = ∑ z, H z := by
  rw [← sum_extend_by_default 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (prop_to_field_indicator_iff (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [encode_pair_to_field, prop_to_field_eq_zero_iff]

def indicator_one [Fintype M] (global_mask : M → K → F) (a : K → F) (B : M → nnreal_weighted_index) : nnreal_weighted_index := ∑ m, is_unit_of_is_unit_submodule (a = global_mask m) * B m

section
variable [Fintype M] {global_mask : M → K → F} {a : K → F} {B : M → nnreal_weighted_index}
lemma indicator_sum_at_image (h : global_mask.Injective) (m : M) : indicator_one global_mask (global_mask m) B = B m := by
  simp only [indicator_one, h.eq_iff, sum_ite_eq_left]
lemma nonzero_indicator_implies_in_image (h : indicator_one global_mask a B ≠ 0) : ∃ m, a = global_mask m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul k.2)
lemma indicator_degree_bound [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → nnreal_weighted_index} (ha : ∀ k, depends_on_single_coord (a · k))
    (h : ∀ m, sigma_decomposition_and_lattice D i s (B · m)) :
    sigma_decomposition_and_lattice D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => indicator_one global_mask (a z) (B z) :=
  .binary_sum fun m => (sigma_decomposition_and_lattice.indicator_is_good ((measurable_forall fun k => measurable_ternary_op (ha k) (ha k) (ha k) fun u _ _ => u = global_mask m k).mono (by simp)
    fun _ => prop_to_field_indicator_iff funext_iff.symm)).mul (h m)
lemma sum_reindex_by_injection [Fintype K] (h : global_mask.Injective) {f : (K → F) → nnreal_weighted_index} (hf : ∀ a, f a ≠ 0 → ∃ m, a = global_mask m) :
    ∑ a, f a = ∑ m, f (global_mask m) :=
  (Fintype.sum_of_injective global_mask h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma optional_elimination_sum {n : ℕ} (t : optional_bool) (f : Fin n → nnreal_weighted_index) (g : Bool → nnreal_weighted_index) :
    ∑ c, is_unit_of_is_unit_submodule (none = t) * f c + ∑ b, is_unit_of_is_unit_submodule (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma sum_degree_additivity [Fintype A] {T : (A → F) → (Λ → F) → nnreal_weighted_index} (h : ∀ u, is_data_bundle sd b (T u)) :
    is_data_bundle sd (b + card A) fun x => ∑ u, T u x := is_data_bundle.eval_sum_or_single (by simp) h
lemma single_restriction_degree_zero (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → nnreal_weighted_index) :
    is_data_bundle sd 0 fun x => T fun a => x (r a) := .center_subring p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma double_restriction_degree_zero {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → nnreal_weighted_index) : is_data_bundle sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .center_subring p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma triple_restriction_degree_zero {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (phi_sum_le_r : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → nnreal_weighted_index) :
    is_data_bundle sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .center_subring p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (phi_sum_le_r a))
lemma uniform_sd_cardinality_lift [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → nnreal_weighted_index}
    (h : ∀ u, is_data_bundle sd 0 (T u)) : is_data_bundle sd (card A) fun x => T (fun a => x (r a)) x :=
  ((sum_degree_additivity fun u => (single_restriction_degree_zero r p hr fun v => is_unit_of_is_unit_submodule (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_ite_eq_right _ (T · x)).symm
end

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding

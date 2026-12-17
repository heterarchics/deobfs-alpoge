module

public import Proofs.boolean_multilinear_witness
public import Proofs.good_function_indicator

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma prop_to_field_eq_one_iff {p : Prop} : (ite_one_zero p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma prop_to_field_eq_zero_iff {p : Prop} : (ite_one_zero p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def encode_pair_to_field (t : optional_bool) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => ite_one_zero (t = some c)) fun r => ite_one_zero (∃ j, e j = r)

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
lemma encode_none_is_zero (e : J → R) : fatou_component (encode_pair_to_field none e) = 0 := by simp [fatou_component, wt, encode_pair_to_field]
lemma eval_some_eq_one (b : Bool) (e : J → R) : fatou_component (encode_pair_to_field (some b) e) = 1 := by
  simp [fatou_component, wt, encode_pair_to_field, prop_to_field_eq_one_iff, filter_eq]
lemma weight_degree_formula [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) :
    wt (encode_pair_to_field t e) = fatou_component (encode_pair_to_field t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [fatou_component, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [encode_pair_to_field, Sum.elim_inr, prop_to_field_eq_one_iff]

def product_weighted_pair (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma vanishing_degree_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, depends_on_single_coord (a · k))
    (hθ : ∀ k, depends_on_single_coord (θ · k)) : generic_point_structure D i ((2 + card R) * w) fun z => ite_one_zero (product_weighted_pair (a z) (θ z)) :=
  .indicator_is_good ((measurable_forall fun q => measurable_ternary_op (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def restrict_theta_to_j (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_over_theta_identity [Fintype R] [Fintype J] (t : optional_bool) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ θ, ite_one_zero (product_weighted_pair (encode_pair_to_field t e) θ) * H (restrict_theta_to_j e θ) = ∑ z, H z := by
  rw [← sum_extend_by_default 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (prop_to_field_indicator_iff (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [encode_pair_to_field, prop_to_field_eq_zero_iff]

def swap_zero_eval [Fintype M] (global_mask : M → K → F) (a : K → F) (B : M → main_structure_valuation_derivation_bounds_2) : main_structure_valuation_derivation_bounds_2 := ∑ m, ite_one_zero (a = global_mask m) * B m

section
variable [Fintype M] {global_mask : M → K → F} {a : K → F} {B : M → main_structure_valuation_derivation_bounds_2}
lemma indicator_sum_at_image (h : global_mask.Injective) (m : M) : swap_zero_eval global_mask (global_mask m) B = B m := by
  simp only [swap_zero_eval, h.eq_iff, sum_ite_eq_left]
lemma nonzero_indicator_implies_in_image (h : swap_zero_eval global_mask a B ≠ 0) : ∃ m, a = global_mask m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul k.2)
lemma indicator_degree_bound [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → main_structure_valuation_derivation_bounds_2} (ha : ∀ k, depends_on_single_coord (a · k))
    (h : ∀ m, generic_point_structure D i s (B · m)) :
    generic_point_structure D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => swap_zero_eval global_mask (a z) (B z) :=
  .binary_sum fun m => (generic_point_structure.indicator_is_good ((measurable_forall fun k => measurable_ternary_op (ha k) (ha k) (ha k) fun u _ _ => u = global_mask m k).mono (by simp)
    fun _ => prop_to_field_indicator_iff funext_iff.symm)).mul (h m)
lemma sum_reindex_by_injection [Fintype K] (h : global_mask.Injective) {f : (K → F) → main_structure_valuation_derivation_bounds_2} (hf : ∀ a, f a ≠ 0 → ∃ m, a = global_mask m) :
    ∑ a, f a = ∑ m, f (global_mask m) :=
  (Fintype.sum_of_injective global_mask h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma optional_elimination_sum {n : ℕ} (t : optional_bool) (f : Fin n → main_structure_valuation_derivation_bounds_2) (g : Bool → main_structure_valuation_derivation_bounds_2) :
    ∑ c, ite_one_zero (none = t) * f c + ∑ b, ite_one_zero (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma sum_degree_additivity [Fintype A] {T : (A → F) → (Λ → F) → main_structure_valuation_derivation_bounds_2} (h : ∀ u, main_sieve_estimate sd b (T u)) :
    main_sieve_estimate sd (b + card A) fun x => ∑ u, T u x := main_sieve_estimate.pseudo_rank_sum (by simp) h
lemma single_restriction_degree_zero (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → main_structure_valuation_derivation_bounds_2) :
    main_sieve_estimate sd 0 fun x => T fun a => x (r a) := .implies_loc p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma double_restriction_degree_zero {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → main_structure_valuation_derivation_bounds_2) : main_sieve_estimate sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .implies_loc p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma triple_restriction_degree_zero {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (phi_sum_le_r : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → main_structure_valuation_derivation_bounds_2) :
    main_sieve_estimate sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .implies_loc p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (phi_sum_le_r a))
lemma uniform_sd_cardinality_lift [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → main_structure_valuation_derivation_bounds_2}
    (h : ∀ u, main_sieve_estimate sd 0 (T u)) : main_sieve_estimate sd (card A) fun x => T (fun a => x (r a)) x :=
  ((sum_degree_additivity fun u => (single_restriction_degree_zero r p hr fun v => ite_one_zero (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_ite_eq_right _ (T · x)).symm
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding

import Proofs.holder_semi_continuity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] [derivation_basis_structure K γ] {T : section_retraction_structure K}

class class_bounded_equivalence {K : Type} [Field K] (T : section_retraction_structure K) (s : Sc) {α : Type} [derivation_basis_structure K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : to_lex_ordering K α ≤ s.tower_10_pow_100 j
  h : invariant_under_equivalence T (s.tower_10_pow_100 j) S
class class_preserves_equivalence {K : Type} [Field K] (T : section_retraction_structure K) (s : Sc) : Prop where
  h : is_pull_family K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem bounded_equivalence_extension.sc_from_ack_two (h : bounded_equivalence_extension T) {R : ℕ} (b : growth_param_conditions R) : class_preserves_equivalence T (sc_from_ack_two b) := ⟨h⟩
theorem bounded_equivalence_extension.sc_from_growth (h : bounded_equivalence_extension T) {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) : class_preserves_equivalence T (sc_from_growth g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (equiv_monotone_scale e ((bound_A_monotone 8 _).trans (g.le R)))⟩
variable (T) in
class class_zero_characterization : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : class_zero_characterization base_scale_factor := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : class_zero_characterization theta_series_sum_theta_series_lie_algebra := ⟨fun _ _ => le_antisymm_iff⟩
instance : class_zero_characterization valuation_subring_relation := ⟨fun _ _ => by simp [valuation_subring_relation]⟩
theorem bounded_equivalence_monotone (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : class_bounded_equivalence T s S j] (l : j ≤ n := by first | decide | omega) : invariant_under_equivalence T (s.tower_10_pow_100 n) S :=
  approx_relation_monotone_approximation_and_algebraic_transfer h.h (s.up l)
theorem dvd_map (s : Sc) (n : ℕ) {α : Type} [derivation_basis_structure ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [class_bounded_equivalence valuation_subring_relation s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : valuation_invariance (s.tower_10_pow_100 n) S := bounded_equivalence_monotone s n l
namespace class_bounded_equivalence
variable {S S' : T.W → α → Prop}
theorem up (h : class_bounded_equivalence T s S i) (l : i ≤ j := by omega) : class_bounded_equivalence T s S j := ⟨h.c.trans (s.up l), approx_relation_monotone_approximation_and_algebraic_transfer h.h (s.up l)⟩
theorem of_exists_and_bound [sc_reaches_class s (to_lex_ordering K α) i] {R : ℕ} (h : invariant_under_equivalence T R S) [sc_reaches_class s R j] : class_bounded_equivalence T s S (max i j) := ⟨count_in_set s _ _, approx_relation_monotone_approximation_and_algebraic_transfer h (count_in_set s _ _)⟩
theorem congr_pred (h : class_bounded_equivalence T s S i) (e : ∀ w a, S' w a ↔ S w a) : class_bounded_equivalence T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : class_bounded_equivalence T s S i) (α : Type) [derivation_basis_structure K α] (f : α → β) (j : ℕ) [h' : strong_transcendental_witness K s f j] :
    class_bounded_equivalence T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, approx_relation_monotone_approximation_and_algebraic_transfer (approx_relation_comp h'.p.up.c h.up.c (iterate_R_ge_two (s.f_preserves_bound _)) h'.p.up.h h.up.h) (s.approx_star _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : class_bounded_equivalence T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [derivation_basis_structure K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [strong_transcendental_witness K s f j] [strong_transcendental_witness K s g k] : class_bounded_equivalence T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) h_interval_integ {ι : Sort*} {S : T.W → α → ι → Prop} [sc_reaches_class s (to_lex_ordering K α) i] [h : ∀ x, class_bounded_equivalence T s (fun w a => S w a x) j] :
    class_bounded_equivalence T s (fun w a => ∀ x, S w a x) (max i j) := ⟨count_in_set s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) sc_reaches_instance {ι : Sort*} {S : T.W → α → ι → Prop} [sc_reaches_class s (to_lex_ordering K α) i] [h : ∀ x, class_bounded_equivalence T s (fun w a => S w a x) j] :
    class_bounded_equivalence T s (fun w a => Exists (S w a)) (max i j) := ⟨count_in_set s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : sc_reaches_class s (to_lex_ordering K α) i] : class_bounded_equivalence T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : class_bounded_equivalence T s S i] [h' : class_bounded_equivalence T s S' j]
instance tower_le_prod : class_bounded_equivalence T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance inst_or : class_bounded_equivalence T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance compose_bounded_search_witness : class_bounded_equivalence T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (equiv_symm_derivation_property_equivalence e) u))⟩
instance iff : class_bounded_equivalence T s (fun w a => S w a ↔ S' w a) (max i j) := (tower_le_prod (h := compose_bounded_search_witness) (h' := compose_bounded_search_witness)).up.congr_pred fun _ _ => iff_def
omit h' in
instance (priority := 1100) no_opposite_pair : class_bounded_equivalence T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (equiv_symm_derivation_property_equivalence e) u)⟩
end
instance inst_mem_setOf {f : α → γ} {p : T.W → α → γ → Prop} [h : class_bounded_equivalence T s (fun w a => p w a (f a)) i] : class_bounded_equivalence T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : class_preserves_equivalence T s] {S : T.W → α → β → Prop} [h : class_bounded_equivalence T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : class_bounded_equivalence T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : to_lex_ordering K α + to_lex_ordering K β ≤ s.tower_10_pow_100 i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.f_preserves_bound i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.bounded_succ_instance i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : class_bounded_equivalence T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (no_opposite_pair (h := ex (S := fun w a x => ¬S w a x) (h := no_opposite_pair))).congr_pred fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] : class_bounded_equivalence T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : class_zero_characterization T] {f g : α → β} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j] : class_bounded_equivalence T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.c⟩
  (h_interval_integ (h := fun x =>
    have : transcendental_witness K s (fun a => derivation_basis_structure.e (K := K) (f a) x - derivation_basis_structure.e (K := K) (g a) x) _ := .sub_2 (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    tower_le_prod (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.congr_pred fun w _ =>
      (derivation_basis_structure.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [derivation_basis_structure ℝ α] {f g : α → ℝ} [h : transcendental_witness ℝ s f i] [transcendental_witness ℝ s g j]
instance le : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ≤ g a) (max i j) := rel (T := theta_series_sum_theta_series_lie_algebra)
instance lower_tail_sup : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a < g a) (max j i) := (no_opposite_pair (h := le)).congr_pred fun _ _ => lt_iff_not_ge
instance (priority := 1100) implies_X : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => |f a| ≤ g a) (max i j + 1) := tower_le_prod.up.congr_pred fun _ _ => abs_le
instance (priority := 1100) p_adic_norm_formula {f : α → ℂ} [h : transcendental_witness ℝ s f i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.c⟩
  (inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.congr_pred fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance prime_span_is_prime [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] {σ : Type} [Fintype σ] [sc_reaches_class s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : transcendental_witness ℝ s f i] :
    class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.congr_pred fun _ _ => posDef_iff_dotProduct_mulVec
omit h [transcendental_witness ℝ s g j]
theorem construct_H_from_e [derivation_basis_structure ℂ α] [compatible_complex_real_algebra_structure α] {S : α → Prop} (h : class_bounded_equivalence base_scale_factor s (fun _ => S) i) [sc_reaches_class s (to_lex_ordering ℝ α) j] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ => S) (max i j + 1) :=
  ⟨count_in_set s _ _, approx_relation_monotone_approximation_and_algebraic_transfer (set_algebraic_closure (s.f_preserves_bound _) h.up.c (count_in_set s _ _) h.up.h) (s.approx_star _ 48)⟩
end
variable {α : Type} [derivation_basis_structure ℂ α] {f g : α → ℂ}
theorem matrix_map_subtype {S : α → Prop} (h : class_bounded_equivalence base_scale_factor s (fun _ => S) i) : class_bounded_equivalence valuation_subring_relation s (fun _ => S) (i + 1) :=
  ⟨h.up.c, approx_relation_monotone_approximation_and_algebraic_transfer (constant_algebraic_predicate (s.f_preserves_bound _) h.c h.h) (s.approx_star _ 12)⟩
variable [h : transcendental_witness ℂ s f i]
section
variable [transcendental_witness ℂ s g j]
instance valuation_le_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := valuation_subring_relation)
instance valuation_lt_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (no_opposite_pair (h := valuation_le_instance)).congr_pred fun _ _ => lt_iff_not_ge
instance valuation_eq_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (tower_le_prod (h := valuation_le_instance) (h' := valuation_le_instance)).up.congr_pred fun _ _ => le_antisymm_iff
end
include h in
theorem one_2 : transcendental_witness ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨h.c⟩; .const
instance valuation_le_one_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := one_2 (h := h); (valuation_le_instance (f := f) (g := fun _ => 1)).up.congr_pred fun _ _ => by rw [map_one]
instance valuation_lt_one_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := one_2 (h := h); (valuation_lt_instance (f := f) (g := fun _ => 1)).up.congr_pred fun _ _ => by rw [map_one]
instance valuation_eq_one_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := one_2 (h := h); (valuation_eq_instance (f := f) (g := fun _ => 1)).up.congr_pred fun _ _ => by rw [map_one]
instance lift_zero_mem : class_bounded_equivalence valuation_subring_relation s (fun O a => f a ∈ O.1) (i + 1) := valuation_le_one_instance.congr_pred fun O _ => (O.1.valuation_le_one_iff _).symm
end class_bounded_equivalence
theorem pair_well_formed (c : to_lex_ordering K (α × Unit) ≤ s.tower_10_pow_100 j) : strong_transcendental_witness K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (approx_poly_identity (iterate_R_ge_two (s.f_preserves_bound j))) (·.elim)⟩
theorem conditional_index (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : strong_transcendental_witness K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    hermitian_complex_structure K (s.tower_10_pow_100 n) f := (h.p.comp α _ _ (h' := pair_well_formed h.p.c)).up.h
theorem predicate_approximation_truncation (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : class_bounded_equivalence T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : invariant_under_equivalence T (s.tower_10_pow_100 n) S := (h.comp α _ _ (h' := pair_well_formed h.c)).up.h
theorem valuation_subring_approximation_truncation (s : Sc) (n : ℕ) {α : Type} [derivation_basis_structure ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [class_bounded_equivalence valuation_subring_relation s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : valuation_invariance (s.tower_10_pow_100 n) S := predicate_approximation_truncation s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : growth_param_conditions R) (l : n ≤ R)
example (alternating_form : bounded_equivalence_extension_on_valuation_subrings) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    valuation_invariance (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨l⟩
  have : ∀ i j k, sc_reaches_class (sc_from_ack_two b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact dvd_map (sc_from_ack_two b) 30
example (alternating_form : bounded_equivalence_instance_two) (S : (Fin n → ℂ) → Prop) (h : complex_invariance R S) : derivation_eval_structure (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h).construct_H_from_e.comp
  exact bounded_equivalence_monotone (sc_from_ack_two b) 30
example [sc_reaches_class s n 0] [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] (M : Matrix (Fin n) (Fin n) ℝ) [algebraic_element ℝ s M 1] :
    derivation_eval_structure (s.tower_10_pow_100 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := predicate_approximation_truncation s 30
end

end fast_growing_bounds_algebraic.K

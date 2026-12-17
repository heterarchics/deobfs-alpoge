import Proofs.bounded_equivalence_classes

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] [derivation_basis_structure K γ] [derivation_basis_structure K δ] [derivation_basis_structure K E] {T : section_retraction_structure K}

class bracket_structure {K : Type} [Field K] (T : section_retraction_structure K) (s : Sc) {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : class_bounded_equivalence T s (fun _ (p : α × β) => p.2 = f p.1) j
class function_definable {K : Type} [Field K] (T : section_retraction_structure K) (s : Sc) {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : bracket_structure T s f j
class function_definable_alt {K : Type} [Field K] (T : section_retraction_structure K) (s : Sc) {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : bracket_structure T s f j
theorem sc_reaches_class.b_matrix_equality_from_gamma (c : to_lex_ordering K (α × β) ≤ s.tower_10_pow_100 i) : sc_reaches_class s (to_lex_ordering K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem sc_reaches_class.r (c : to_lex_ordering K (α × β) ≤ s.tower_10_pow_100 i) : sc_reaches_class s (to_lex_ordering K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance function_definable.of_exists_and_bound {f : α → β} [h : bracket_structure T s f i] : function_definable T s f i := ⟨h⟩
instance (priority := 20) function_definable.iInf_mem_x [Fintype σ] {f : α → σ → β} [sc_reaches_class s (to_lex_ordering K (α × (σ → β))) i] [h : ∀ x, function_definable T s (fun a => f a x) j] :
    function_definable T s f (max i j + 1) :=
  ⟨⟨(class_bounded_equivalence.h_interval_integ (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.congr_pred fun _ _ => funext_iff⟩⟩
namespace bracket_structure
variable {f : α → β}
theorem up (h : bracket_structure T s f i) (l : i ≤ j := by omega) : bracket_structure T s f j := ⟨h.g.up l⟩
theorem congr_pred {g : α → β} (h : bracket_structure T s f i) (e : ∀ a, g a = f a) : bracket_structure T s g i := funext e ▸ h
instance (priority := 2000) of_symm_c [class_zero_characterization T] [h : strong_transcendental_witness K s f i] [sc_reaches_class s (to_lex_ordering K β) j] : bracket_structure T s f (max i j + 4) :=
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨class_bounded_equivalence.eq.up⟩
variable [class_preserves_equivalence T s]
theorem relation_monotone_zero_level (h : bracket_structure T s f i) {S : T.W → α → β → Prop} (h' : class_bounded_equivalence T s (fun w (p : α × β) => S w p.1 p.2) j) :
    class_bounded_equivalence T s (fun w a => S w a (f a)) (max i j + 1) :=
  (class_bounded_equivalence.ex (S := fun w a b => b = f a ∧ S w a b) (h := .tower_le_prod (h := h.g) (h' := h'))).congr_pred fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : bracket_structure T s g i) (α : Type) [derivation_basis_structure K α] (f : α → β) (j : ℕ) [h' : function_definable T s f j] :
    bracket_structure T s (fun a => g (f a)) (max i j + 4) :=
  have := sc_reaches_class.b_matrix_equality_from_gamma h'.p.g.c; have := sc_reaches_class.b_matrix_equality_from_gamma h.g.c; have := sc_reaches_class.r h.g.c
  ⟨(relation_monotone_zero_level (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [class_preserves_equivalence T s] in
theorem mk' {g : α → γ} (h : bracket_structure T s f i) (h' : bracket_structure T s g j) : bracket_structure T s (fun a => (f a, g a)) (max i j + 3) :=
  have := sc_reaches_class.b_matrix_equality_from_gamma h.g.c; have := sc_reaches_class.r h.g.c; have := sc_reaches_class.r h'.g.c
  ⟨(class_bounded_equivalence.tower_le_prod (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.congr_pred fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : bracket_structure T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [derivation_basis_structure K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : function_definable T s f j] [v : function_definable T s f' k] : bracket_structure T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) sign_type_int_pair {g : β → γ → δ} {f' : α → γ} [h : function_definable_alt T s (fun p : β × γ => g p.1 p.2) i] [function_definable T s f j] [function_definable T s f' k] :
    bracket_structure T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) pair_well_formed {g : β → γ} [h : function_definable_alt T s g i] [function_definable T s f j] : bracket_structure T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) complement_mul_mu {ι : Type} {g : β → ι → γ} {c : ι} [h : function_definable_alt T s (fun b => g b c) i] [function_definable T s f j] :
    bracket_structure T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) primrec_fst_of_tuple [Fintype σ] {f : α → σ → β} {x : σ} [h : function_definable_alt T s (fun b : σ → β => b x) i] [bracket_structure T s f j] :
    bracket_structure T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : function_definable_alt T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [bracket_structure T s f j] : bracket_structure T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end bracket_structure
namespace class_bounded_equivalence
variable [class_preserves_equivalence T s]
theorem compose_single {S : T.W → β → Prop} (h : class_bounded_equivalence T s S i) (α : Type) [derivation_basis_structure K α] (f : α → β) (j : ℕ) [h' : function_definable T s f j] :
    class_bounded_equivalence T s (fun w a => S w (f a)) (max i j + 2) :=
  have : sc_reaches_class s (to_lex_ordering K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.relation_monotone_zero_level (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem compose_two {S : T.W → β → γ → Prop} (h : class_bounded_equivalence T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [derivation_basis_structure K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : function_definable T s f j] [v : function_definable T s g k] : class_bounded_equivalence T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.compose_single α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) bool_eq_definable {f g : α → β} [h : function_definable T s f i] [h' : function_definable T s g j] : class_bounded_equivalence T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.relation_monotone_zero_level (S := fun _ a b => b = g a) h'.p.g
end class_bounded_equivalence
namespace function_definable_alt
variable [class_zero_characterization T]
instance (priority := 100) filter_add_step {g : β → γ} [h : strong_transcendental_witness K s (fun p : β × Unit => g p.1) i] [sc_reaches_class s (to_lex_ordering K γ) j] : function_definable_alt T s g (max i j + 5) :=
  ⟨(bracket_structure.of_symm_c (h := ⟨h.p.comp β _ _ (h' := pair_well_formed h.p.c)⟩)).up⟩
variable [Field E] [PerfectoidData K E] [sc_reaches_class s (to_lex_ordering K E) i]
instance bounded_div_instance : function_definable_alt T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : class_bounded_equivalence T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.congr_pred fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance action_preserves_membership : function_definable_alt T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : class_bounded_equivalence T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.congr_pred fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance matrix_inv [Fintype σ] [DecidableEq σ] [sc_reaches_class s (Fintype.card σ) k] : function_definable_alt T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : class_bounded_equivalence T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.congr_pred fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end function_definable_alt
instance class_bounded_equivalence.lift_mul_invariance [Field E] [PerfectoidData K E] {f : α → E} [h : class_bounded_equivalence T s (fun _ a => f a = 0) i] : class_bounded_equivalence T s (fun _ a => IsUnit (f a)) i :=
  (class_bounded_equivalence.no_opposite_pair (h := h)).congr_pred fun _ _ => isUnit_iff_ne_zero
instance algebraic_element.int_matrix_cast_bounded_complex_field_properties [CommRing E] [PerfectoidData K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, sc_reaches_class s (A x y).natAbs i] :
    algebraic_element K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (algebraic_element.int (c := A y.1 y.2.1)).al y.2.2⟩
instance algebraic_element.proportional_entries_from [Field E] [CharZero E] [PerfectoidData K E] {q : ℚ} [h : algebraic_element ℚ s q i] : algebraic_element K s (q : E) (i + 1) := .of_exists_and_bound (algebraic_element_preserved_forward (Rat.castHom E) (h.al ()))
instance algebraic_element.rat_matrix_cast [Field E] [CharZero E] [PerfectoidData K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [algebraic_element ℚ s A i] :
    algebraic_element K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (algebraic_element.proportional_entries_from (q := A y.1 y.2.1)).al y.2.2⟩

instance function_definable_alt.implies_X : function_definable_alt theta_series_sum_theta_series_lie_algebra s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.congr_pred fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance function_definable_alt.fiber_norm_scaling : function_definable_alt theta_series_sum_theta_series_lie_algebra s (norm : ℝ → ℝ) 4 := function_definable_alt.implies_X
instance function_definable_alt.implies_E : function_definable_alt theta_series_sum_theta_series_lie_algebra s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.congr_pred fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance function_definable_alt.approx_sqrt : function_definable_alt theta_series_sum_theta_series_lie_algebra s Real.sqrt 4 :=
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.congr_pred fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance function_definable_alt.max_bound_bounded_arithmetic_instances_3_2 : function_definable_alt theta_series_sum_theta_series_lie_algebra s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.congr_pred fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance function_definable_alt.basis_product : function_definable_alt theta_series_sum_theta_series_lie_algebra s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.congr_pred fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [derivation_basis_structure ℝ α] [derivation_basis_structure ℝ β] [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] {f g : α → ℝ}
instance (priority := 40) class_bounded_equivalence.tower_self_domination [function_definable theta_series_sum_theta_series_lie_algebra s f i] [function_definable theta_series_sum_theta_series_lie_algebra s g j] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (class_bounded_equivalence.compose_two (S := fun _ x y => x ≤ y) class_bounded_equivalence.le α f g i j).up
instance (priority := 40) class_bounded_equivalence.growth_rate_ordering [function_definable theta_series_sum_theta_series_lie_algebra s f i] [function_definable theta_series_sum_theta_series_lie_algebra s g j] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a < g a) (max i j + 5) :=
  (class_bounded_equivalence.compose_two (S := fun _ x y => x < y) class_bounded_equivalence.lower_tail_sup α f g i j).up
instance (priority := 40) class_bounded_equivalence.class_bounded_equivalence_inst [Fintype σ] [sc_reaches_class s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] :
    class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => (f a).PosDef) (max i k + 13) := ((class_bounded_equivalence.prime_span_is_prime (f := fun a => a)).compose_single α f i).up
instance function_definable_alt.p_is_nonunit [Fintype σ] [SeminormedAddCommGroup β] [h : function_definable_alt theta_series_sum_theta_series_lie_algebra s (norm : β → ℝ) i] [sc_reaches_class s (Fintype.card σ) k] :
    function_definable_alt theta_series_sum_theta_series_lie_algebra s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := sc_reaches_class.b_matrix_equality_from_gamma h.p.g.c
  ⟨⟨(inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.congr_pred fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance function_definable_alt.full_step [SeminormedAddCommGroup β] [linear_constraints ℝ β] [h : function_definable_alt theta_series_sum_theta_series_lie_algebra s (norm : β → ℝ) i] : function_definable_alt theta_series_sum_theta_series_lie_algebra s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := sc_reaches_class.b_matrix_equality_from_gamma h.p.g.c
  ⟨(inferInstance : bracket_structure theta_series_sum_theta_series_lie_algebra s (fun p : β × β => ‖p.1 - p.2‖) _).up.congr_pred fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [derivation_basis_structure ℂ α] [class_preserves_equivalence valuation_subring_relation s] {f g : α → ℂ} [function_definable valuation_subring_relation s f i]
instance (priority := 40) class_bounded_equivalence.isderm_implies_vanishing : class_bounded_equivalence valuation_subring_relation s (fun O a => f a ∈ O.1) (i + 3) := ((class_bounded_equivalence.lift_zero_mem (f := fun a => a)).compose_single α f i).up
instance (priority := 40) class_bounded_equivalence.bounded_equiv_inst : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((class_bounded_equivalence.valuation_lt_one_instance (f := fun a => a)).compose_single α f i).up
instance (priority := 40) class_bounded_equivalence.bounded_equiv_instance : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((class_bounded_equivalence.valuation_eq_one_instance (f := fun a => a)).compose_single α f i).up
variable [function_definable valuation_subring_relation s g j]
instance (priority := 40) class_bounded_equivalence.bounded_equiv_inst_2 : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (class_bounded_equivalence.compose_two (T := valuation_subring_relation) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) class_bounded_equivalence.valuation_le_instance α f g i j).up
instance (priority := 40) class_bounded_equivalence.bounded_equiv_instance_2 : class_bounded_equivalence valuation_subring_relation s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (class_bounded_equivalence.compose_two (T := valuation_subring_relation) (S := fun O x y => O.1.valuation x < O.1.valuation y) class_bounded_equivalence.valuation_lt_instance α f g i j).up
end

theorem max_add_le_iff {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem transcendental_witness.up' {f : α → β} (h : transcendental_witness K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : transcendental_witness K s f j := h.up l
theorem bracket_structure.up' {f : α → β} (h : bracket_structure T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : bracket_structure T s f j := h.up l
theorem class_bounded_equivalence.up' {S : T.W → α → Prop} (h : class_bounded_equivalence T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : class_bounded_equivalence T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [sc_reaches_class s n j] [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] : bracket_structure theta_series_sum_theta_series_lie_algebra s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := bracket_structure.up' inferInstance
example [sc_reaches_class s n 0] [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] : derivation_eval_structure (s.tower_10_pow_100 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := predicate_approximation_truncation s 99
example [sc_reaches_class s n 0] [class_preserves_equivalence valuation_subring_relation s] : valuation_invariance (s.tower_10_pow_100 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := valuation_subring_approximation_truncation s 99

end fast_growing_bounds_algebraic.K

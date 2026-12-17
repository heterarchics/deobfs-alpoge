import Proofs.diophantine_approximation_bounds_3
import Proofs.bounded_complex_properties_2
import Proofs.bounded_equivalence_classes
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter K
variable {D : data_bundle_almost_complex_lattice_automorphic} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem valuation_bound_monotone_in_radius {K β : Type} [Field K] [derivation_basis_structure K β] {x : β} (h : coordinate_integrality K a x) (l : a ≤ b) : coordinate_integrality K b x := fun j => tower_exp_and_integral_bounds.denominator_monotone (h j) l
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D a) (l : a ≤ b) : bounded_integral_element_bounded_integrality D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, valuation_bound_monotone_in_radius h.2.2 l⟩
theorem square_upper_bound {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure a α) (l : a ≤ b) : neighborhood_structure b α := fun i j => tower_exp_and_integral_bounds.denominator_monotone (h i j) l
theorem integer_poly_predicate_monotone {γ : gl_int n} (h : pure_shimura_bounds_composite_structure a γ) (l : a ≤ b) : pure_shimura_bounds_composite_structure b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem vector_predicate_monotone_in_bound {α : sq_matrix D.n ℚ} (h : bounded_rational_scaling D a α) (l : a ≤ b) : bounded_rational_scaling D b α := ⟨h.1, square_upper_bound h.2 l⟩
theorem set_monotone_in_bound (l : a ≤ b) : closed_ball_in_X D a ⊆ closed_ball_in_X D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem weight_space_monotone {c : D.cone_data_approximation_admissibility} (h : algebraic_element a c) (l : a ≤ b) : algebraic_element b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.to_onnf_abbrev.imp fun _ k => ⟨fun i => square_upper_bound (k.1 i) l, k.2⟩⟩

theorem iterate_preserves_domain (g : fast_growing_structure F) (h : bounded_integral_element_bounded_integrality D R) (j : ℕ) : bounded_integral_element_bounded_integrality D (F^[j] R) := monotone_in_rank_bound h (J.iterated_ack5_le_ack6 g j.zero_le R)
theorem A_9i_le_iterated_F (g : fast_growing_structure F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact infl_bound_via_A g (by omega) _
theorem iterate_bound_by_threshold (g : fast_growing_structure F) (l : iterate_99 F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.iterated_ack5_le_ack6 g h R).trans l
theorem uniform_property_wrapper.at {P} (h : uniform_property_wrapper F P) (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (iterate_preserves_domain g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.iterated_ack5_le_ack6 g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem one_leq_product_norm (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem opaque_function_lower_bound_diophantine_approximation_and_covering : 1 ≤ filter_add_step b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (one_leq_product_norm h)
theorem tower_positive_diophantine_approximation_and_covering : 0 < filter_add_step b y := one_pos.trans_le opaque_function_lower_bound_diophantine_approximation_and_covering
theorem tower_lower_bound_pow (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ filter_add_step b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (one_leq_product_norm h) l
theorem tower_upper_bound_pow (l : a ≤ b) : filter_add_step a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold filter_add_step; gcongr
theorem tower_monotone_in_base_diophantine_approximation_and_covering (l : a ≤ b) : filter_add_step a y ≤ filter_add_step b y := (tower_upper_bound_pow l).trans (tower_lower_bound_pow l)
theorem tower_lower_bound_linear (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ filter_add_step b y := (pow_one _).ge.trans (tower_lower_bound_pow h)
theorem tower_lower_bound_base (h : 1 ≤ b) : b ≤ filter_add_step b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (tower_lower_bound_linear h)
theorem tower_mul_le_tower (l : a + a' ≤ b) : filter_add_step a y * filter_add_step a' y ≤ filter_add_step b y :=
  (mul_le_mul (tower_upper_bound_pow (by omega)) (tower_upper_bound_pow (by omega)) tower_positive_diophantine_approximation_and_covering.le (by positivity)).trans ((pow_add _ _ _).ge.trans (tower_lower_bound_pow l))
theorem tower_pow_le_tower (l : a * (k + 1) ≤ b) : filter_add_step a y ^ k ≤ filter_add_step b y :=
  (pow_le_pow_left₀ tower_positive_diophantine_approximation_and_covering.le (tower_upper_bound_pow (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (tower_lower_bound_pow (by nlinarith)))
theorem tower_monotone_in_norm (h : ‖y'‖ ≤ ‖y‖) : filter_add_step b y' ≤ filter_add_step b y := by unfold filter_add_step; gcongr
theorem tower_nested_bound (h : ‖y'‖ ≤ filter_add_step a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : filter_add_step a' y' ≤ filter_add_step b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (tower_mul_le_tower (a := 2 * a' + 1) (a' := a) (by omega))) a') (tower_pow_le_tower l)
  have := tower_lower_bound_base (y := y) (b := 2 * a' + 1) (by omega)
  have u := opaque_function_lower_bound_diophantine_approximation_and_covering (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem tower_bounded_by_base_diophantine_approximation_and_covering (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : filter_add_step a' y ≤ b :=
  le_trans (by unfold filter_add_step; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : growth_param_conditions R)
include B
theorem asymptotic_relation_real_one_dim {S : ℝ → Prop} (h : derivation_eval_structure R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (holds_free_lattice_evaluation.zero_t R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem asymptotic_relation_real_two_dim {S : ℝ × ℝ → Prop} (h : derivation_eval_structure R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have bound_iterated : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((holds_free_lattice_evaluation.zero_t R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem fiber_relation_step_up {K β : Type} [Field K] [derivation_basis_structure K β] {T : section_retraction_structure K} (w : loc_global_hypotheses T) (v : T.W) (c : to_lex_ordering K β ≤ R) {S : β → Prop} (h : invariant_under_equivalence T R fun _ => S)
    (r : ∀ x : β, triangular_group_structure K (A 4 R) () x → coordinate_integrality K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ coordinate_integrality K (A 5 R) x') ∧ ({x | S x}.Countable → coordinate_integrality K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : sc_reaches_class (sc_from_ack_two B) (to_lex_ordering K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 2) (count_in_set (sc_from_ack_two B) _ 2) (fun _ p => S p.2)
    ((class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, gl_scaling_invariance.up (j := 4) (u k).2⟩⟩
theorem cardinality_bound_real {β : Type} [derivation_basis_structure ℝ β] (c : to_lex_ordering ℝ β ≤ R) {S : β → Prop} (h : derivation_eval_structure R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ coordinate_integrality ℝ (A 5 R) x') ∧ ({x | S x}.Countable → coordinate_integrality ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  fiber_relation_step_up B holds_free_lattice_evaluation.tensor_ranking_instance_2_holds () c h (fun x => holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.1 Unit β _ (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 4) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) () x (·.elim)) m
theorem cardinality_bound_complex {β : Type} [derivation_basis_structure ℂ β] (c : to_lex_ordering ℂ β ≤ R) {S : β → Prop} (h : complex_invariance R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ coordinate_integrality ℂ (A 5 R) x') ∧ ({x | S x}.Countable → coordinate_integrality ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  fiber_relation_step_up B holds_free_lattice_evaluation.main_K_tensor_ranking_instance () c h (fun x => holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit β _ (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 4) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) () x (·.elim)) m

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering

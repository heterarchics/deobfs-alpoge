import Proofs.valuation_conditions
import Proofs.bounded_complex_properties_2
import Proofs.ackermann_growth_bounds
import Proofs.prime_predicate_lift

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic
open tower_exp_and_integral_bounds Matrix
variable {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ}
include g
theorem fast_growing_structure.inverse_right_mul_eq_one (R : ℕ) : R ≤ F R := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
theorem fast_growing_structure.A_j_le_F {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds h).trans (g.le R)
theorem fast_growing_structure.max_bound_bounded_arithmetic_instances_3_2 (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ iterate_99 F R := Function.monotone_iterate_of_id_le g.inverse_right_mul_eq_one h R
theorem fast_growing_structure.prod_pow_units (b : growth_param_conditions R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ iterate_99 F R :=
  ⟨b, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.inverse_right_mul_eq_one _, g.max_bound_bounded_arithmetic_instances_3_2 8⟩
variable (R) {a c : ℕ}
theorem fast_growing_structure.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (gl_scaling_invariance.filter_mul_step (j := 0) b x y).trans g.A_j_le_F
theorem fast_growing_structure.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) b x y).trans g.A_j_le_F
theorem fast_growing_structure.bounded_factorial_instance (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (gl_scaling_invariance.A_factorial_bound (j := 0) b x).trans g.A_j_le_F
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem vanishing_ideal_cone_geometry.up (h : vanishing_ideal_cone_geometry R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : vanishing_ideal_cone_geometry R' x := denominator_monotone h l
theorem M.hasDeriv_mul_eventuallyEq (b : growth_param_conditions R) (h : vanishing_ideal_cone_geometry R x) (k : vanishing_ideal_cone_geometry R y) : vanishing_ideal_cone_geometry (A 1 R) (x * y) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom h k (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)) (iterated_map_bound_bounded_k b)
theorem M.sum_k_n_le_F_R (b : growth_param_conditions R) (h : vanishing_ideal_cone_geometry R x) (k : vanishing_ideal_cone_geometry R y) : vanishing_ideal_cone_geometry (A 1 R) (x + y) := denominator_monotone (bounded_add_tower_exp_and_integral_bounds h k (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)) (iterated_map_bound_bounded_k b)
theorem M.bounded_small_int (b : growth_param_conditions R) {c : ℤ} (h : |c| ≤ 1) : vanishing_ideal_cone_geometry R (c : K) := alpha_k_is_integer (h.trans (by exact_mod_cast fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)) (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)
theorem M.bounded_det (b : growth_param_conditions R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, vanishing_ideal_cone_geometry R (E i j)) : vanishing_ideal_cone_geometry (A 3 R) E.det := by
  rw [det_apply']
  have bound_iterated := gl_scaling_invariance.tower_one_lower_bound (j := 1) b
  refine denominator_monotone (bounded_finsum (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact gl_scaling_invariance.up (gl_scaling_invariance.A_factorial_bound (j := 0) b c)) fun σ _ => ?_)
    ((iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound b)).trans gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le)
  exact gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 1) ▸ M.hasDeriv_mul_eventuallyEq bound_iterated (M.bounded_small_int bound_iterated (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (denominator_monotone (bounded_finprod c fun i _ => h _ _) (iterated_map_bound_bounded_k b))
include g
theorem fast_growing_structure.bounded_mul_F (h : vanishing_ideal_cone_geometry R x) (k : vanishing_ideal_cone_geometry R y) (b : 65536 ≤ R := by omega) : vanishing_ideal_cone_geometry (F R) (x * y) := denominator_monotone (M.hasDeriv_mul_eventuallyEq b h k) g.A_j_le_F
theorem fast_growing_structure.bounded_div_F (h : vanishing_ideal_cone_geometry R x) (k : vanishing_ideal_cone_geometry R y) (b : 65536 ≤ R := by omega) : vanishing_ideal_cone_geometry (F R) (x / y) := div_eq_mul_inv x y ▸ g.bounded_mul_F h (property_preserved_under_inverse k)
theorem fast_growing_structure.bounded_sub_F (h : vanishing_ideal_cone_geometry R x) (k : vanishing_ideal_cone_geometry R y) (b : 65536 ≤ R := by omega) : vanishing_ideal_cone_geometry (F R) (x - y) := by
  have := M.sum_k_n_le_F_R (gl_scaling_invariance.tower_one_lower_bound (j := 1) b) (denominator_monotone h (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (M.hasDeriv_mul_eventuallyEq b (M.bounded_small_int (c := -1) b (by simp)) k)
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at this
  simpa [sub_eq_add_neg] using denominator_monotone this g.A_j_le_F
theorem fast_growing_structure.bounded_det_F {E : Matrix n n K} (h : ∀ i j, vanishing_ideal_cone_geometry R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : vanishing_ideal_cone_geometry (F R) E.det :=
  denominator_monotone (M.bounded_det b c h) g.A_j_le_F
theorem fast_growing_structure.bounded_mat_mul {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, vanishing_ideal_cone_geometry R (E i j)) (k : ∀ i j, vanishing_ideal_cone_geometry R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, vanishing_ideal_cone_geometry (F R) ((E * E') i j) := fun i j =>
  denominator_monotone (bounded_finsum (R := A 1 R) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) fun _ _ => M.hasDeriv_mul_eventuallyEq b (h _ _) (k _ _)) (((iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound b)).trans gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le).trans g.A_j_le_F)
theorem fast_growing_structure.matrix_inv {E E' : Matrix n n K} (h : ∀ i j, vanishing_ideal_cone_geometry R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, vanishing_ideal_cone_geometry (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine denominator_monotone (M.hasDeriv_mul_eventuallyEq (gl_scaling_invariance.tower_one_lower_bound b) (property_preserved_under_inverse (M.bounded_det b c h)) (M.bounded_det b c fun s t => ?_)) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans g.A_j_le_F)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.bounded_small_int (K := K) (c := 1) b (by simp), zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b), h s t]
end fast_growing_bounds_algebraic

namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix tower_exp_and_integral_bounds
open matrix_degree_bounded (transcendental_witness multiplier_structure map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {a b R R' N : ℕ} {c : ℂ}
theorem prop_implies_succ {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : vanishing_ideal_cone_geometry R (q : ℂ) := fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) h
theorem integer_to_ring_algebraic {K : Type} [CommRing K] {q : ℤ} (h : vanishing_ideal_cone_geometry R q) : vanishing_ideal_cone_geometry R (q : K) := fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (Int.castRingHom K) h
theorem algebraic_from_coplurality (h : vanishing_ideal_cone_geometry R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem algebraic_in_algebraic_closure (h : vanishing_ideal_cone_geometry R c) : c ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff.2 (algebraic_from_coplurality h)
theorem algebraic_in_bounded_set (h : vanishing_ideal_cone_geometry R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ adjoin_set_from_b b := IntermediateField.subset_adjoin _ _ (denominator_monotone h l)
theorem bounded_set_monotone_bounded_integer_matrix_constructions (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : adjoin_set_from_b a ≤ adjoin_set_from_b b := IntermediateField.adjoin.mono _ _ _ fun _ h => denominator_monotone h l
instance bounded_set_finite_dimensional (b : ℕ) : FiniteDimensional ℚ (adjoin_set_from_b b) :=
  have := (fast_growing_bounds_algebraic.K.bounded_integral_element_bounds.root_set_finite_in_char_zero b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (algebraic_from_coplurality h).isIntegral
theorem ring_equiv_fixes_bounded_set {σ : ℂ ≃+* ℂ} (h : ∀ z, vanishing_ideal_cone_geometry b z → σ z = z) : ∀ z ∈ adjoin_set_from_b b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem valuation_subring_monotone_bounded_integer_matrix_constructions {V p} (h : weight_data_structure_analytic_structural_axioms (adjoin_set_from_b b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : weight_data_structure_analytic_structural_axioms (adjoin_set_from_b a) V p := fun z k => h z (bounded_set_monotone_bounded_integer_matrix_constructions l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem predicate_implication_power_series_valuation_galois (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem ab_monotone (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := predicate_implication_power_series_valuation_galois h (fun _ _ _ _ => id) l
theorem universal_implies_predicate (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem predicate_conjunction_power_series_valuation_galois (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem finite_intersection_preserves_property {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem ab_implies (h : Ab b P) : holds_for_all_large_primes_def P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem ab_iff_val_membership (h : Ab b P) : positive_dot_set b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem valuation_from_predicate (h : Ab b P) : cartan_matrix_condition b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem ab_prime_gt_n (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem ab_coprime_n (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem ab_not_dvd_n (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem ab_membership_in_valuations (h : vanishing_ideal_cone_geometry b c) : Ab b fun _ V => c ∈ V := (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b c h).2.2.2.2.2.1
theorem ab_valuation_eq_one (h : vanishing_ideal_cone_geometry b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (ab_membership_in_valuations h) (ab_membership_in_valuations (property_preserved_under_inverse h))) fun _ V _ _ k =>
  (cell_lifting_data.T.unit_mul_mem_iff V k.1).2 fun l => ((cell_lifting_data.T.normed_field_ideal_divisibility V).1 l).elim z fun n => n k.2
theorem constant_positive_in_set (g : fast_growing_structure F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ admissible_moduli n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (gl_scaling_invariance.filter_mul_step (j := 2) B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer lR) (this.trans (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) B lR x) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer x)))).trans g.A_j_le_F⟩
end
section
variable {P Q : ∀ p, transcendental_witness p → Prop} {ι : Sort _}
theorem ab_monotone_implication (h : positive_dot_set a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : positive_dot_set b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem ab_monotone_bound (h : positive_dot_set a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : positive_dot_set b P := ab_monotone_implication h (fun _ _ _ => id) l
theorem dense_intersection (h : positive_dot_set a P) (k : positive_dot_set b Q) : positive_dot_set (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem ab_bindall {P : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, positive_dot_set b (P i)) : positive_dot_set b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem unit_predicate_implies_finite_dim_field_lift (h : positive_dot_set b P) : cartan_matrix_condition b P := fun p hp t V v w _ => h p hp t V v w
theorem prime_predicate_of (h : positive_dot_set b P) : cartan_matrix_condition b P := unit_predicate_implies_finite_dim_field_lift h
theorem ab_apply_lt_bound (h : positive_dot_set b P) {p} (hp : p.Prime) (v : transcendental_witness p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem isUnit'_monotone (h : cartan_matrix_condition a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : cartan_matrix_condition b Q :=
  ab_monotone_implication h (fun p v hp x s => k p v hp (x (valuation_subring_monotone_bounded_integer_matrix_constructions s l))) l
theorem monotone_up_bounded_integer_matrix_constructions (h : cartan_matrix_condition a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : cartan_matrix_condition b P := isUnit'_monotone h (fun _ _ _ => id) l
theorem transfer_bounded_integer_matrix_constructions (h : cartan_matrix_condition a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : cartan_matrix_condition b Q :=
  fun p hp t V v w s => k p _ hp t (monotone_up_bounded_integer_matrix_constructions h l p hp t V v w s)
theorem isUnit'_conj (h : cartan_matrix_condition a P) (k : cartan_matrix_condition b Q) : cartan_matrix_condition (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨monotone_up_bounded_integer_matrix_constructions h (le_max_left a b) p hp t V v w s, monotone_up_bounded_integer_matrix_constructions k (le_max_right a b) p hp t V v w s⟩
theorem finite_index_pi {P : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, cartan_matrix_condition b (P i)) : cartan_matrix_condition b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem finite_dim_number_field_valuation (b : ℕ) : cartan_matrix_condition b fun p v => weight_data_structure_analytic_structural_axioms (adjoin_set_from_b b) v.V p := fun _ _ _ _ _ _ s => s
theorem large_prime_predicate (N : ℕ) : positive_dot_set N fun p _ => N < p := ab_iff_val_membership (ab_prime_gt_n N)
theorem prime_predicate_bounded (N : ℕ) : cartan_matrix_condition N fun p _ => N < p := valuation_from_predicate (ab_prime_gt_n N)
theorem three_ne : positive_dot_set 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem dense_coprime_condition (h : 0 < N) : positive_dot_set N fun p _ => N.Coprime p := ab_iff_val_membership (ab_coprime_n h)
theorem not_dvd (h : 0 < N) : cartan_matrix_condition N fun p _ => ¬ p ∣ N := valuation_from_predicate (ab_not_dvd_n h)
theorem dense_algebraic_membership (h : vanishing_ideal_cone_geometry b c) : positive_dot_set b fun _ v => c ∈ v.V := ab_iff_val_membership (ab_membership_in_valuations h)
theorem finite_index_valuation_eq_one (h : vanishing_ideal_cone_geometry b c) (z : c ≠ 0) : cartan_matrix_condition b fun _ v => v.V.valuation c = 1 := valuation_from_predicate (ab_valuation_eq_one h z)
theorem matrix_subring_condition_predicate {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, vanishing_ideal_cone_geometry b (E i j)) : positive_dot_set b fun _ v => valuation_integral_closure_convergence.differential_matrix_data.matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E :=
  ab_bindall fun i => ab_bindall fun j => dense_algebraic_membership (h i j)
theorem finite_index_pow_mem (g : fast_growing_structure F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    cartan_matrix_condition (F R) fun p _ => ∀ j, N ^ j ∈ admissible_moduli n p :=
  isUnit'_monotone (valuation_from_predicate (constant_positive_in_set g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem valuation_and_prime.ex (derive_transcendence_axioms_from_chain : valuation_and_prime F) (h : cartan_matrix_condition a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : transcendental_witness r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (derive_transcendence_axioms_from_chain R B).2; ⟨r, w, hr, x, y, monotone_up_bounded_integer_matrix_constructions h l r hr x w.V w.lt w.lt s⟩
theorem valuation_and_prime.of_lb_and (derive_transcendence_axioms_from_chain : valuation_and_prime F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    positive_dot_set (F R) fun p v => ∀ σ, function_definable v.V 1 σ ∨ (weight_data_structure_analytic_structural_axioms (adjoin_set_from_b R) v.V p ∧ function_definable v.V p σ) → ∀ a ∈ adjoin_set_from_b R, σ a = a := ab_monotone_implication (derive_transcendence_axioms_from_chain R B).1 fun _ _ _ k => k.2
theorem valuation_and_prime.matrix_int_to_zmod (derive_transcendence_axioms_from_chain : valuation_and_prime F) (R : ℕ) (B : 65536 ≤ R := by omega) : cartan_matrix_condition (max R (F R)) fun _ v => ∀ c ∈ adjoin_set_from_b R, c ∈ v.V → c ∈ valuation_integral_closure_convergence.differential_matrix_data.algebraic_conditions v :=
  isUnit'_monotone (isUnit'_conj (finite_dim_number_field_valuation R) (unit_predicate_implies_finite_dim_field_lift (derive_transcendence_axioms_from_chain R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := integral_extension_automorphism.zeta_theta_valuation_subring.approximation_by_integer_mod_prime hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem valuation_and_prime.single_coeff_in_valuation_ring (derive_transcendence_axioms_from_chain : valuation_and_prime F) (h : vanishing_ideal_cone_geometry R c) (B : 65536 ≤ R := by omega) : cartan_matrix_condition (max R (F R)) fun _ v => c ∈ valuation_integral_closure_convergence.differential_matrix_data.algebraic_conditions v :=
  isUnit'_monotone (isUnit'_conj (derive_transcendence_axioms_from_chain.matrix_int_to_zmod R) (unit_predicate_implies_finite_dim_field_lift (dense_algebraic_membership h))) fun _ _ _ k => k.1 c (algebraic_in_bounded_set h) k.2
theorem closedness_under_twist (al : is_valid_section F S) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (e : C = S.C D) (s : bounded_integral_element_bounded_integrality D R) :
    positive_dot_set (F R) fun _ v => ∀ d α y, multiplier_structure D D d α → has_good_index v C y → has_good_index v C (transpose_2 α y) := e ▸ ab_monotone_implication (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {M r : ℕ} {y : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {x : T.X} {f : T.R}
theorem predicate_monotone_bounded_integer_matrix_constructions_2 {n} {L : structure_alt_jac n} (h : choice_admissibility L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : choice_admissibility L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem valuation_bound_monotone_in_radius {K α : Type} [Field K] [derivation_basis_structure K α] {z : α} (h : coordinate_integrality K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : coordinate_integrality K R' z := fun j => denominator_monotone (h j) l
theorem square_upper_bound {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : neighborhood_structure R' α := fun i j => denominator_monotone (h i j) l
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : bounded_integral_element_bounded_integrality D R' := ⟨h.1.trans l, predicate_monotone_bounded_integer_matrix_constructions_2 h.2.1 l, valuation_bound_monotone_in_radius h.2.2 l⟩
theorem norm_bound_vector_galois (h : OpSubgroupStructure M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : OpSubgroupStructure M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem compatible_structure_from_base (h : 65536 ≤ R := by omega) : OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem predicate_monotone_bounded_integer_matrix_constructions_7 {n} {U : nat_le_mul_class n} (h : transfer_structure_congruence.bounded_rational_submodule U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : transfer_structure_congruence.bounded_rational_submodule U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem dc_condition.up (h : dc_condition D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : dc_condition D y 𝔱 R' := ⟨monotone_in_rank_bound h.1 l, h.2.1, valuation_bound_monotone_in_radius h.2.2.1 l, predicate_monotone_bounded_integer_matrix_constructions_7 h.2.2.2 l⟩
theorem eigendecomposition_data.up {ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱} (h : eigendecomposition_data ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : eigendecomposition_data ρ R' :=
  ⟨h.1, predicate_monotone_bounded_integer_matrix_constructions_7 h.2.1 l, fun i => valuation_bound_monotone_in_radius (h.2.2.1 i) l, square_upper_bound h.2.2.2 l⟩
theorem eigendecomposition_data.f_preserves_bound {ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱} (h : eigendecomposition_data ρ R) (s : bounded_integral_element_bounded_integrality D R) : dc_condition D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem multiplicative_submultiplicative.up (h : multiplicative_submultiplicative m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : multiplicative_submultiplicative m R' f := h.imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩
theorem bounded_moment_condition.up (h : bounded_moment_condition m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : bounded_moment_condition m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem galois_analytic_division_framework.up (h : galois_analytic_division_framework m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : galois_analytic_division_framework m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem bounded_integral_matrix.up (h : bounded_integral_matrix m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : bounded_integral_matrix m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem is_bounded_element_bounded_integer_matrix_constructions.up (h : is_bounded_element_bounded_integer_matrix_constructions m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : is_bounded_element_bounded_integer_matrix_constructions m R' x := valuation_bound_monotone_in_radius h l
theorem quadratic_form_bound_span.up {m' : T.main_structure_graded_algebra_evaluation_complex} {γ} (h : quadratic_form_bound_span m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : quadratic_form_bound_span m R' m' γ := fun j => (h j).up l
theorem AuxiliaryDataStructure.up {T₀ : structure_equiv_lift} {m₀ : T₀.main_structure_graded_algebra_evaluation_complex} {L} (h : AuxiliaryDataStructure m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxiliaryDataStructure m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem monotone_predicate_le.up {α} {C : D'.galois_descent_data_approximation_admissibility} (h : monotone_predicate_le R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : monotone_predicate_le R' o α C M m :=
  ⟨⟨monotone_in_rank_bound h.sz.1 l, monotone_in_rank_bound h.sz.2.1 l, norm_bound_vector_galois h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.property_under_scaling σ y y' u fun z t => k z (bounded_set_monotone_bounded_integer_matrix_constructions l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.tomonotone_predicate_le.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : bounded_integral_element_bounded_integrality D R := h.sz.1
theorem Z.tower_10_pow_100 (h : Z S R o C M m) : OpSubgroupStructure M R := h.sz.2.2.1
theorem Z.block_diag (h : Z S R o C M m) : bounded_integral_matrix m R := h.sz.2.2.2.1
theorem Z.property_downward (h : Z S R o C M m) : monotone_predicate_le R o 1 (S.C D) M m := h.eq ▸ h.tomonotone_predicate_le
theorem Z.exists_witness_bounded_search_witness (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.tower_10_pow_100.1, h.tower_10_pow_100.2.1, h.is, h.tower_10_pow_100.2.2, h.sd.2.1.1⟩
theorem strong_valuation_condition.up (h : strong_valuation_condition R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : strong_valuation_condition R' C y 𝔱 := ⟨⟨ab_monotone_bound h.1.1 l, monotone_up_bounded_integer_matrix_constructions h.1.2 l⟩, monotone_up_bounded_integer_matrix_constructions h.2 l⟩
theorem valuation_divisibility_property_bounded_integer_matrix_constructions.up (h : valuation_divisibility_property_bounded_integer_matrix_constructions R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : valuation_divisibility_property_bounded_integer_matrix_constructions R' y o m M r := monotone_up_bounded_integer_matrix_constructions h l
theorem is_bounded_element_bounded_integer_matrix_constructions.property_z_monotone_in_R (h : is_bounded_element_bounded_integer_matrix_constructions m R x) (i : m.κ) : vanishing_ideal_cone_geometry R (T.ev x (m.z i)) := h (i, ())
theorem is_bounded_element_bounded_integer_matrix_constructions.of_exists_and_bound (h : ∀ i, vanishing_ideal_cone_geometry R (T.ev x (m.z i))) : is_bounded_element_bounded_integer_matrix_constructions m R x := fun j => h j.1
theorem is_bounded_element_bounded_integer_matrix_constructions.proportional_entries_from (h : is_bounded_element_bounded_integer_matrix_constructions m R x) : m.rational_point_def algebraic_closure_Q_in_C x := fun i => algebraic_in_algebraic_closure (h.property_z_monotone_in_R i)
theorem is_bounded_element_bounded_integer_matrix_constructions.bound_composed (h : is_bounded_element_bounded_integer_matrix_constructions m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.rational_point_def (adjoin_set_from_b b) x := fun i => algebraic_in_bounded_set (h.property_z_monotone_in_R i) l
theorem is_bounded_element_bounded_integer_matrix_constructions.scaled_y0 (h : is_bounded_element_bounded_integer_matrix_constructions m R x) : Ab R fun _ V => m.triplet_structure V x := by
  obtain ⟨c, hc, n⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => ab_membership_in_valuations (h.property_z_monotone_in_R i) p hp t V v, c, hc, ?_⟩
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [ab_valuation_eq_one (h.property_z_monotone_in_R i) (n i q) p hp t V v, one_pow]
theorem existence_claim_2.iterated_power_tower_bounded_height_finiteness (inverse_determinant_scalar : existence_claim_2 F S) (e : C = S.C D) (s : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) : ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := inverse_determinant_scalar D M R s l; ⟨T, o, m, e ▸ z⟩
theorem galois_symmetry.at (A_factorial_bound : galois_symmetry F S) (e : C = S.C D) (s : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) (cm : D.matrix_entrywise_bounded_analytic y) (k : coordinate_integrality ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ adjoin_set_from_b (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.is_Galois_equivariant_pair σ y y u) ∧ ∀ u, C.is_Galois_equivariant_pair σ y y u → congruent_mod_n M (u M) 1 :=
  e ▸ A_factorial_bound D y M R s l cm k σ h
theorem factorial_times_rational_is_integer {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R _ (prop_implies_succ h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem factorial_divisibility_preservation (g : fast_growing_structure F) {α d} (s : bounded_integral_element_bounded_integrality D R) (q : neighborhood_structure R α) (h : multiplier_structure D D d α) : multiplier_structure D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨factorial_times_rational_is_integer (denominator_monotone (q i j) (g.inverse_right_mul_eq_one R)),
    factorial_times_rational_is_integer (g.matrix_inv q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end fast_growing_bounds_algebraic.M

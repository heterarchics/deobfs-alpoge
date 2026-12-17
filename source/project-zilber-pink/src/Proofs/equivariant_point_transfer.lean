import Proofs.bounded_resolution
import Proofs.bounded_equivalence_classes
import Proofs.integral_dependence
import Proofs.galois_descent_vanishing_transfer

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.U.minimal_idempotent_structure
open MvPolynomial fast_growing_bounds_algebraic.K Set
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization filtered_module_data)
open almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers (homogeneous_eval_scalar_mul)
variable {B κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}

theorem row_at_label {α : Type} [Fintype α] (s : Set (α → ℂ)) : ∃ a : α → α → ℂ, ∀ x : α → ℂ,
    (∀ k, ∑ i, a k i * x i = 0) ↔ ∀ v ∈ s, ∑ i, v i * x i = 0 := by
  classical
  obtain ⟨p, hp⟩ := (Submodule.span ℂ s).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨fun k => p (Pi.single k 1), fun x => ⟨fun h v u => ?_, fun h k =>
    (Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination ℂ x))).2 h (p _).2⟩⟩
  have e : (Fintype.linearCombination ℂ x).comp ((Submodule.subtype _).comp p) = 0 := (Pi.basisFun ℂ α).ext fun k => by
    rw [Pi.basisFun_apply]; exact h k
  exact (congrArg (fun w : Submodule.span ℂ s => Fintype.linearCombination ℂ x w)
    (LinearMap.congr_fun hp ⟨v, Submodule.subset_span u⟩)).symm.trans (LinearMap.congr_fun e v)
theorem spectrum_is_finite [DecidableEq κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ R) (x : κ → ℂ) : eval x P =
    ∑ m : κ → Fin (R + 1), P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i) * ∏ i, x i ^ (m i : ℕ) := by
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image fun m : κ → Fin (R + 1) => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    (fun d u => Finset.mem_image.2 ⟨fun i => ⟨d i, Nat.lt_succ_of_le (((monomial_le_degreeOf i u).trans
      (degreeOf_le_totalDegree P i)).trans h)⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    fun d _ u => by rw [notMem_support_iff.1 u, zero_mul], Finset.sum_image fun m _ m' _ e =>
      funext fun i => Fin.ext (DFunLike.congr_fun e i)]
  rfl
theorem homogeneous_component_vanishes_on_scaling {f : MvPolynomial κ ℂ} {u : κ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • u) f = 0) {k : ℕ} (l : k < f.totalDegree + 1) :
    eval u (homogeneousComponent k f) = 0 := by
  have := Polynomial.eq_zero_of_infinite_isRoot (∑ k ∈ Finset.range (f.totalDegree + 1),
    Polynomial.monomial k (eval u (homogeneousComponent k f))) ((finite_singleton 0).infinite_compl.mono fun s t => by
      have := h s t
      rw [← sum_homogeneousComponent f, map_sum] at this
      simpa only [mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm,
        homogeneous_eval_scalar_mul (homogeneousComponent_isHomogeneous _ f)] using this)
  simpa [Polynomial.coeff_monomial, l] using congrArg (Polynomial.coeff · k) this
omit [Fintype κ] in
theorem degree_bound_monotone_field_reduction_and_iterate_bounds {K : Set ℂ} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : complex_structure_matrix K a P) (l : a ≤ b) : complex_structure_matrix K b P :=
  ⟨h.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.2⟩
omit [Fintype κ] in
theorem restrict_field_and_universe {K : Set ℂ} (h : definable_set_via_polynomials X θ K R V) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) V ∧ definable_set_via_polynomials X θ univ R V := let ⟨T, a, e⟩ := h
  ⟨⟨(fun P x => eval (θ x) P) '' T, forall_mem_image.2 fun P m => (a P m).1.elim fun k u => ⟨k, P, u.2, fun _ => trivial, rfl⟩,
    by simp only [e, forall_mem_image]⟩, T, fun P m => ⟨(a P m).1, fun _ => trivial⟩, e⟩
theorem equivariant_point_transfer (g : complex_invariance R (pair_in_scaled_fiber_product X θ θ')) {σ : ℂ ≃+* ℂ} (h : ∀ z, vanishing_ideal_cone_geometry R z → σ z = z) {y} (u : y ∈ X) :
    ∃ y', filtered_module_data X θ σ y y' ∧ filtered_module_data X θ' σ y y' := by
  have k : ∀ P, analytic_path_structure R P → ev (fun i => σ (θ y i), fun i => σ (θ' y i)) P = σ (ev (θ y, θ' y) P) := fun P p =>
    ((map_eval σ.toRingHom _ P).trans (congrArg₂ (eval · ·) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
      (MvPolynomial.ext _ _ fun m => (coeff_map _ _ _).trans (h _ (p.2 m))))).symm
  obtain ⟨y', a, s, t, s0, t0, e⟩ := g () (θ y, θ' y) () (fun i => σ (θ y i), fun i => σ (θ' y i))
    (fun P Q p q => by rw [k P p, k Q q]; exact σ.injective.eq_iff.symm) ⟨y, u, 1, 1, one_ne_zero, one_ne_zero, by simp⟩
  exact ⟨y', ⟨u, a, s⁻¹, inv_ne_zero s0, ((inv_smul_eq_iff₀ s0).2 (congrArg Prod.fst e)).symm⟩,
    u, a, t⁻¹, inv_ne_zero t0, ((inv_smul_eq_iff₀ t0).2 (congrArg Prod.snd e)).symm⟩
theorem field_reduction_countable_subfield (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) {K : Subfield ℂ} (c : Countable K) (h : definable_set_via_polynomials X θ univ R V)
    (k : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ V, ∃ p', filtered_module_data V θ σ p p') : definable_set_via_polynomials X θ K R V := by
  obtain ⟨T, a, e⟩ := h
  refine ⟨{P | complex_structure_matrix K R P ∧ ∀ y ∈ V, eval (θ y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, w⟩, -⟩ := a P p
  exact (Submodule.span_le (p := LinearMap.ker (aeval (θ y)).toLinearMap)).2 (fun Q q => u.2 Q ⟨⟨⟨n, l, q.1⟩, q.2.1⟩, q.2.2⟩)
    (dq B κ V θ K c k n P w fun x m => (e.le m).2 P p)
theorem exists_countable_field_containing_elements (fl : bounded_set_finiteness) (b : growth_param_conditions R) : ∃ K, graded_finite_generation (A 1 R) K ∧ Countable K.toSubfield ∧ ∀ z, vanishing_ideal_cone_geometry R z → z ∈ K := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | vanishing_ideal_cone_geometry R z} b fun _ => id
  have j : IsIntegral (IntermediateField.adjoin ℚ (range (Fin.elim0 : Fin 0 → ℂ))) ζ := i.tower_top
  refine ⟨_, ⟨0, Fin.elim0, IntermediateField.adjoin _ {ζ}, algebraicIndependent_empty_type,
    IntermediateField.adjoin.finiteDimensional j, (IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)),
    IntermediateField.adjoin_adjoin_left ℚ _ _⟩, ((Algebraic.countable ℚ ℂ).mono fun z u => mem_algebraicClosure_iff.1
      (IntermediateField.adjoin_le_iff.2 ?_ u)).to_subtype, fun z u => IntermediateField.adjoin.mono ℚ _ _ subset_union_right
        (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
  rintro _ (⟨k, -⟩ | rfl)
  exacts [k.elim0, mem_algebraicClosure_iff.2 (i.tower_top (A := ℚ)).isAlgebraic]
theorem iterated_bound_succ (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have := Nat.pow_le_pow_right two_pos ih
    have := Nat.one_le_two_pow (n := ack 4 (x + k))
    rw [← add_assoc, show ack 4 (x + k + 1) = ack 3 (ack 4 (x + k)) from ack_succ_succ 3 _, ack_three, pow_add, iterated_power_tower_bounded_height_finiteness]
    omega

variable (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include b c c'
theorem chart_symmetry (g : complex_invariance R (pair_in_scaled_fiber_product X θ θ')) : complex_invariance (A 9 R) (pair_in_scaled_fiber_product X θ' θ) := by
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
  have := ((class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp _ (fun p : (κ' → ℂ) × (κ → ℂ) => (p.2, p.1)) _).congr_pred (S' := fun _ => pair_in_scaled_fiber_product X θ' θ) fun _ p =>
    ⟨fun ⟨y, u, s, t, s0, t0, e⟩ => ⟨y, u, t, s, t0, s0, by rw [e]⟩, fun ⟨y, u, s, t, s0, t0, e⟩ =>
      ⟨y, u, t, s, t0, s0, congrArg Prod.swap e⟩⟩
  exact bounded_equivalence_monotone (sc_from_ack_two b) 9
theorem product_factorization_from_chart_relation (alternating_form : bounded_equivalence_instance_one) {j : ℕ} (l : j ≤ R) {G : Fin j → (κ → ℂ) × (κ' → ℂ) → Prop} (g : ∀ i, complex_invariance R (G i)) :
    complex_invariance (A 27 R) fun p : (κ → ℂ) × ((Fin j → κ') → ℂ) => ∃ t : ℂ, ¬ t = 0 ∧ ∃ u : Fin j → κ' → ℂ, (∀ i, G i (p.1, u i)) ∧
      ∀ c, p.2 c = t * ∏ i, u i (c i) := by
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
  have : sc_reaches_class (sc_from_ack_two b) j 0 := ⟨l⟩
  have := fun i => (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) (g i)).comp
  exact bounded_equivalence_monotone (sc_from_ack_two b) 27
variable (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) (g : complex_invariance R (pair_in_scaled_fiber_product X θ θ'))
include witt_ideal alternating_form g
theorem homogeneous_vanishing_extension_field_reduction_and_iterate_bounds (v : definable_set_via_polynomials X θ univ R V) {x : κ' → ℂ} (h : ∀ P, complex_structure_matrix univ (A 27 R) P → (∀ y ∈ V, eval (θ' y) P = 0) → eval x P = 0)
    {f : MvPolynomial κ' ℂ} {k : ℕ} (f1 : f.IsHomogeneous k) (f2 : ∀ y ∈ V, eval (θ' y) f = 0) : eval x f = 0 := by
  classical
  obtain ⟨T, t, e⟩ := v
  obtain ⟨a, r⟩ := row_at_label ((fun (P : MvPolynomial κ ℂ) (m : κ → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) '' T)
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ') 0 := ⟨c'⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) g).comp
  have i := ((witt_ideal ((κ → Fin (R + 1)) → (κ → Fin (R + 1)) → ℂ) κ' _ (fun p => ∃ z : κ → ℂ, pair_in_scaled_fiber_product X θ θ' (z, p.2) ∧
    ∀ l, ∑ m, p.1 l m * ∏ i, z i ^ (m i : ℕ) = 0) a ((sc_from_ack_two b).f_preserves_bound 23) (count_in_set _ _ _) (count_in_set _ _ _) (bounded_equivalence_monotone (sc_from_ack_two b) 23)).2 _ (mem_insert _ _)).1
  have q : ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ((∀ l, ∑ m, a l m * ∏ i, (s • θ y) i ^ (m i : ℕ) = 0) ↔ y ∈ V) := fun y u s s0 => by
    rw [r, forall_mem_image, e]
    refine (forall₂_congr fun P p => ?_).trans (and_iff_right u).symm
    obtain ⟨⟨n, l, w⟩, -⟩ := t P p
    rw [← spectrum_is_finite (w.totalDegree_le.trans l), homogeneous_eval_scalar_mul w, mul_eq_zero, or_iff_right (pow_ne_zero n s0)]
  refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun P p => ?_) (i.le fun z ⟨_, ⟨y, u, s, t, s0, _, o⟩, w⟩ => ?_)
  · change eval x P = 0
    rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun n l => h _ ⟨⟨n, (Finset.mem_range_succ_iff.1 l).trans (p.2.trans_eq
      (Function.iterate_add_apply _ 4 23 R).symm), homogeneousComponent_isHomogeneous n P⟩, fun _ => trivial⟩ fun y u =>
      homogeneous_component_vanishes_on_scaling (fun s s0 => p.1 _ ⟨_, ⟨y, (e.le u).1, 1, s, one_ne_zero, s0, rfl⟩, (q y (e.le u).1 1 one_ne_zero).2 u⟩)
        (Finset.mem_range.1 l)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 o
    exact (homogeneous_eval_scalar_mul f1 t _).trans (mul_eq_zero_of_right _ (f2 y ((q y u s s0).1 w)))
theorem main_result_step_one (v : definable_set_via_polynomials X θ univ R V) (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ') V) : definable_set_via_polynomials X θ' univ (A 27 R) V := by
  obtain ⟨T, t, e⟩ := w
  refine ⟨{P | complex_structure_matrix univ (A 27 R) P ∧ ∀ y ∈ V, eval (θ' y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f p => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t p
  exact homogeneous_vanishing_extension_field_reduction_and_iterate_bounds b c c' witt_ideal alternating_form g v (fun P i j => u.2 P ⟨i, j⟩) a fun x m => (e.le m).2 _ p
theorem lt_def_2 {𝒯} (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ' 𝒯) : approximation_growth_bounds.U.iterate_covering_property.bezout_coprime_data X θ' 𝒯 (A 27 R) := fun c₀ => by
  refine ⟨insert (MvPolynomial.X c₀ - 1) {P | complex_structure_matrix univ (A 27 R) P ∧ ∀ y ∈ X, eval (θ' y) P = 0}, ?_, fun T t x h z => ?_⟩
  · rintro _ (rfl | ⟨⟨⟨k, l, w⟩, -⟩, p⟩)
    · exact ⟨(totalDegree_sub _ _).trans (by simpa using show 1 ≤ A 27 R from le_trans (by decide) ((sc_from_ack_two b).f_preserves_bound 27)), by
        rintro _ ⟨y, u, rfl⟩; simp [matrix_quadratic_form_bounds.F.proportional_entries_from, u.2]⟩
    · refine ⟨w.totalDegree_le.trans l, ?_⟩
      rintro _ ⟨y, u, rfl⟩
      rw [show matrix_quadratic_form_bounds.F.proportional_entries_from θ' c₀ y = (θ' y c₀)⁻¹ • θ' y from funext fun _ => div_eq_inv_mul _ _]
      exact (homogeneous_eval_scalar_mul w _ _).trans (mul_eq_zero_of_right _ (p y u.1))
  · have o : x c₀ = 1 := by simpa [sub_eq_zero] using h _ (.inl rfl)
    obtain ⟨y, u, s, s0, rfl⟩ := m.image x (fun e => one_ne_zero (o.symm.trans (congrFun e c₀))) ⟨T, t, z⟩ fun k P w p =>
      homogeneous_vanishing_extension_field_reduction_and_iterate_bounds b c c' witt_ideal alternating_form g ⟨∅, nofun, by simp⟩ (fun Q i j => h Q (.inr ⟨i, j⟩)) w p
    exact ⟨y, u, right_ne_zero_of_mul_eq_one o, funext fun i => ((mul_div_mul_left _ _ s0).symm.trans (congrArg _ o)).trans (div_one _)⟩

end fast_growing_bounds_algebraic.U.minimal_idempotent_structure

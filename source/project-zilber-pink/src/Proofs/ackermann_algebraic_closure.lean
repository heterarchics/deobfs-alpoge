import Proofs.bounded_equiv_instance
import Proofs.tensor_ranking_lift
import Proofs.field_relation_propagation
import Proofs.bounded_equivalence_classes

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.K.R
open MvPolynomial Matrix Function tower_exp_and_integral_bounds P
abbrev algebraic_closure_Q_in_C := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℂ γ]
instance {b : growth_param_conditions R} : class_preserves_equivalence base_scale_factor (sc_from_ack_two b) := arithmetical_definability.K_satisfies_bounded_equivalence_instance.sc_from_ack_two b
theorem localization_at_prime_derivation_existence_localization (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem R_le_A_j_R (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem ack_monotone_in_first_arg (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance instance_ack_shift {b : growth_param_conditions R} [h : sc_reaches_class (sc_from_ack_two b) n j] : sc_reaches_class (sc_from_ack_two b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (localization_at_prime_derivation_existence_localization k j R)⟩
theorem function_finite_dimensional_bound [Fintype σ] (h : Fintype.card σ ≤ n) : to_lex_ordering ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable algebraic_closure_Q_in_C := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem algebraic_in_algebraic_closure {z : ℂ} (h : vanishing_ideal_cone_geometry n z) : z ∈ algebraic_closure_Q_in_C :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem preserved_under_complex_map {Q : MvPolynomial σ algebraic_closure_Q_in_C} : analytic_path_structure n (map (algebraMap algebraic_closure_Q_in_C ℂ) Q) ↔ analytic_path_structure n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap algebraic_closure_Q_in_C ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨height_of_map_injective _, algebraic_element_preserved_forward _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : analytic_path_structure n P) : ∃ Q : MvPolynomial σ algebraic_closure_Q_in_C, analytic_path_structure n Q ∧ map (algebraMap algebraic_closure_Q_in_C ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, algebraic_in_algebraic_closure (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, preserved_under_complex_map.1 h, rfl⟩
theorem rename_preserves_coeff_bound {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : analytic_path_structure n P) : analytic_path_structure n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem algebraic_degree_monotone_algebraic_closure_and_lie_algebra {a : α} {c : β} (h : triangular_group_structure ℂ n a c) (l : n ≤ R) : triangular_group_structure ℂ R a c := fun x => (h x).imp fun _ q => ⟨mv_poly_height_bound_mono q.1 l, q.2⟩
theorem finsupp_of_tuple (a : α) : {c : β | triangular_group_structure ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (derivation_basis_structure.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (derivation_basis_structure.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (derivation_basis_structure.ι ℂ (α × ℂ)) algebraic_closure_Q_in_C) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap algebraic_closure_Q_in_C ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (derivation_basis_structure.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def lie_algebra_data (n : ℕ) {B : Type} [CommRing B] [Algebra algebraic_closure_Q_in_C B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ algebraic_closure_Q_in_C), p.natDegree ≤ n ∧
  (∀ i, analytic_path_structure n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[algebraic_closure_Q_in_C] B) c = 0 ∧ p.map (aeval a : _ →ₐ[algebraic_closure_Q_in_C] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem aeval_coeff_bounded_is_algebraic {P : MvPolynomial σ algebraic_closure_Q_in_C} (h : analytic_path_structure n P) : hermitian_complex_structure ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap algebraic_closure_Q_in_C ℂ) P), rename_preserves_coeff_bound (fun _ _ => congrArg Prod.fst) (preserved_under_complex_map.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : growth_param_conditions R)
include b
theorem A_j_is_valid_bound (j : ℕ) : growth_param_conditions (A j R) := R_le_A_j_R j b
theorem eval2_coeff_bounded_algebraic (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ algebraic_closure_Q_in_C)} (d : p.natDegree ≤ R) (h : ∀ i, analytic_path_structure R (p.coeff i)) :
    hermitian_complex_structure ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[algebraic_closure_Q_in_C] ℂ) w.2 := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨s⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨d⟩
  have := fun l => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (aeval_coeff_bounded_is_algebraic (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact filter_add_step (sc_from_ack_two b) 6
variable (p : to_lex_ordering ℂ α ≤ R) (q : to_lex_ordering ℂ β ≤ R)
include p q
theorem relation_holds_algebraic_closure_and_lie_algebra : complex_invariance (A 9 R) fun x : α × β => triangular_group_structure ℂ R x.1 x.2 := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨p⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (derivation_basis_structure.ι ℂ (α × ℂ)) ℂ // analytic_path_structure R P} => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (show hermitian_complex_structure ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (co (approx_poly_identity (K := ℂ) (α := β) (iterate_R_ge_two b)) l)).comp
  have : complex_invariance (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (derivation_basis_structure.ι ℂ (α × ℂ)) ℂ // analytic_path_structure R P}, ev (x.1, derivation_basis_structure.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    bounded_equivalence_monotone (sc_from_ack_two b) 9
  simpa only [Subtype.exists, exists_prop, triangular_group_structure, ne_eq] using this
theorem leaf_2 {S : α × β → Prop} (h : complex_invariance (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ triangular_group_structure ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → triangular_group_structure ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  localization_at_prime_derivation_existence_localization 2 j R ▸ arithmetical_definability.main_K_tensor_ranking_instance α β _ (A_j_is_valid_bound b j) (R_le_A_j_R j p) (R_le_A_j_R j q) _ h () a c m
theorem algebraic_transitivity_step {a : α} {c : β} (h : coordinate_integrality ℂ (A j R) a) (r : triangular_group_structure ℂ (A j R) a c) : coordinate_integrality ℂ (A (j + 1) R) c :=
  localization_at_prime_derivation_existence_localization 1 j R ▸ dependence_transfer.bounded_field_operations_property_holds.1 α β _ (A_j_is_valid_bound b j) (R_le_A_j_R j p) (R_le_A_j_R j q) a c h r
omit p in
theorem fiber_relation_step_up {S : β → Prop} (h : complex_invariance (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ coordinate_integrality ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → coordinate_integrality ℂ (A (j + 5) R) c) := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨q⟩
  have u : to_lex_ordering ℂ Unit ≤ R := count_in_set (sc_from_ack_two b) _ 0
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h).comp
  have := leaf_2 b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (bounded_equivalence_monotone (sc_from_ack_two b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, algebraic_transitivity_step b u q nofun r.2⟩, fun r => algebraic_transitivity_step b u q nofun (this.2 r).1⟩
variable (r : to_lex_ordering ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem triple_relation_algebraic {S : (α × β) × γ → Prop} (h : complex_invariance (A 12 R) S) (u : triangular_group_structure ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    triangular_group_structure ℂ (A 18 R) a d := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨p⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨q⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨r⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) (relation_holds_algebraic_closure_and_lie_algebra b p q)).comp₂ (S := fun _ (a : α) (c : β) => triangular_group_structure ℂ R a c)
  exact ((leaf_2 b p r (j := 16) (S := fun x => ∃ c' : β, triangular_group_structure ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (bounded_equivalence_monotone (sc_from_ack_two b) 16) ⟨c, u, m⟩).2
    (((finsupp_of_tuple a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem compose_algebraic_relations (u : triangular_group_structure ℂ R a c) (v : triangular_group_structure ℂ R (a, c) d) : triangular_group_structure ℂ (A 18 R) a d :=
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨p⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨q⟩
  triple_relation_algebraic b p q r (approx_relation_monotone_approximation_and_algebraic_transfer (relation_holds_algebraic_closure_and_lie_algebra (A_j_is_valid_bound b 1) (count_in_set (sc_from_ack_two b) _ 1) (R_le_A_j_R 1 r)) ((localization_at_prime_derivation_existence_localization 9 1 R).trans_le ack_monotone_in_first_arg)) u (algebraic_degree_monotone_algebraic_closure_and_lie_algebra v (R_le_A_j_R 1 le_rfl)) fun _ => finsupp_of_tuple _
theorem sc_step_preservation {f : α × β → γ} (h : hermitian_complex_structure ℂ (A 8 R) f) (u : triangular_group_structure ℂ R a c) : triangular_group_structure ℂ (A 18 R) a (f (a, c)) := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨p⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨q⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨r⟩
  have := (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) h).comp
  exact triple_relation_algebraic b p q r (S := fun x => x.2 = f x.1) (bounded_equivalence_monotone (sc_from_ack_two b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem bounded_algebraic_implies_algebraic {a : σ → ℂ} {c : ℂ} (h : lie_algebra_data R a c) : triangular_group_structure ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨s⟩
  have := transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (eval2_coeff_bounded_algebraic b s d q)
  exact ((leaf_2 b (function_finite_dimensional_bound s) (count_in_set (sc_from_ack_two b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[algebraic_closure_Q_in_C] ℂ) w.2 = 0) (bounded_equivalence_monotone (sc_from_ack_two b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end fast_growing_bounds_algebraic.K.R

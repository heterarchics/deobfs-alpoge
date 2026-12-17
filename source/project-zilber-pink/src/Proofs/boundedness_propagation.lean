import Proofs.algebraic_transfer_localization
import Proofs.derivation_etale_descent
import Proofs.ackermann_valuation_transfer
import Proofs.diophantine_approx_bounds_2
import Proofs.matrix_eval_composition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobson_ring_boundedness
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds fast_growing_bounds_algebraic.K.P
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData le_pow_base_bound)
open M (variable_radius_two galois_analytic_division_framework closure_under_transitivity multiplicative_submultiplicative field_data h_prime_avoidance_finite_basis main_conclusion_algebraic_characterization)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem boundedness_monotone_in_radius (h : triangular_group_structure ℂ R a u) (l : R ≤ R') : triangular_group_structure ℂ R' a u := fun x => (h x).imp fun _ p => ⟨mv_poly_height_bound_mono p.1 l, p.2⟩
theorem boundedness_monotone_in_index (h : triangular_group_structure ℂ (s.tower_10_pow_100 i) a u) (l : i ≤ j := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 j) a u := boundedness_monotone_in_radius h (s.up l)
theorem sparse_quadratic_pointwise_iff {f : σ → β} (h : ∀ i, triangular_group_structure ℂ R a (f i)) : triangular_group_structure ℂ R a f := fun x => h x.1 x.2
theorem approximable_pair {v : γ} (h : triangular_group_structure ℂ R a u) (h' : triangular_group_structure ℂ R a v) : triangular_group_structure ℂ R a (u, v) := Sum.rec h h'
theorem boundedness_of_matrix {G : sq_matrix N ℂ} (h : ∀ i j, triangular_group_structure ℂ R a (G i j)) : triangular_group_structure ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : closure_under_transitivity s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem definable_x (φ : β → ℂ → ℂ) [h : transcendental_witness ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : triangular_group_structure ℂ (s.tower_10_pow_100 k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (sc_reaches_class.b_matrix_equality_from_gamma h'.c).le
  rw [s.bounded_succ_instance]
  exact r1 α β _ (s.f_preserves_bound k) (sc_reaches_class.b_matrix_equality_from_gamma c1).le (sc_reaches_class.r c1).le a u c hu (bounded_polynomial_root_bound h'.h e o)
theorem predicate_from_base_condition (φ : β → ℂ) [h : transcendental_witness ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : triangular_group_structure ℂ (s.tower_10_pow_100 k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a (φ u) :=
  definable_x r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem dvd_map [sc_reaches_class s (to_lex_ordering ℂ α) 1] [sc_reaches_class s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : triangular_group_structure ℂ (s.tower_10_pow_100 k) a y) (hz : triangular_group_structure ℂ (s.tower_10_pow_100 k) a z)
    (l : 20 ≤ k) : (triangular_group_structure ℂ (s.tower_10_pow_100 k) a w → triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a x) ∧ (triangular_group_structure ℂ (s.tower_10_pow_100 k) a x → triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => definable_x r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (approximable_pair h (approximable_pair hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := predicate_from_base_condition r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (approximable_pair h (approximable_pair hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : class_bounded_equivalence base_scale_factor s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : triangular_group_structure ℂ (s.tower_10_pow_100 k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : triangular_group_structure ℂ (s.tower_10_pow_100 (k + 2)) a c := by
  have h' := h.up l
  have c1 := (sc_reaches_class.b_matrix_equality_from_gamma h'.c).le
  have w := ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance (α × β) ℂ _ (s.f_preserves_bound k) c1 (sc_reaches_class.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.bounded_succ_instance]
  exact r1 α β _ (s.f_preserves_bound _) (sc_reaches_class.b_matrix_equality_from_gamma c2).le (sc_reaches_class.r c2).le a u c (boundedness_monotone_in_index hu) (boundedness_monotone_in_radius w ((a2 _).trans (s.bounded_succ_instance k).ge))
variable [class_preserves_equivalence base_scale_factor s] [sc_reaches_class s (to_lex_ordering ℂ α) 1] [sc_reaches_class s N 0]
theorem unique_solution_bound {G Y : sq_matrix N ℂ} {r v : vec_2 N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, triangular_group_structure ℂ (s.tower_10_pow_100 30) a (G i j))
    (boolean_component_weight : ∀ i, triangular_group_structure ℂ (s.tower_10_pow_100 30) a (v i)) (i : Fin N) : triangular_group_structure ℂ (s.tower_10_pow_100 32) a (r i) :=
  fin r1 a2 (fun (u : sq_matrix N ℂ × vec_2 N ℂ) t => ∃ r : vec_2 N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (approximable_pair (boundedness_of_matrix hG) (sparse_quadratic_pointwise_iff boolean_component_weight)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : structure_alt_jac N} [bounded_by_s_class s L 0] [sc_reaches_class s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : spectral_gap_data R Q) (o : 1 ≤ R) {cc : Fin N → sq_matrix N ℂ} {G g : sq_matrix N ℂ}
    (𝒟 : Finset (sq_matrix N ℚ)) (d : ∀ h, Lie.is_good_transform L h → ∃ δ ∈ 𝒟, ∃ k, block_extract_lower_right (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * le_pow_base_bound δ) (unit_determinant_in_group : IsUnit g) (shifted_finsupp_construction : ∀ x, g * ad_equivariance cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, triangular_group_structure ℂ (s.tower_10_pow_100 60) a (cc j i k))
    (hG : ∀ i j, triangular_group_structure ℂ (s.tower_10_pow_100 60) a (G i j)) (e) : triangular_group_structure ℂ (s.tower_10_pow_100 62) a ((block_extract_lower_right (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := truncation_inverse_of_bounded_degree ((linear_polynomials_totalDegree (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 unit_determinant_in_group
  by_cases m : e ∈ Set.range (monomial_to_poly : monic_weighted_homogeneous_structure (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : analytic_path_structure R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact alpha_k_is_integer (q.2 m) o⟩
    have := transcendental_witness.mv_polynomial_eval (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → sq_matrix N ℂ) × sq_matrix N ℂ) t => ∃ (g : sq_matrix N ℂ) (f : monic_weighted_homogeneous_structure (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : vec_2 N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : vec_2 N ℂ, eval x (perm_cond_apply f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (approximable_pair (sparse_quadratic_pointwise_iff fun j => boundedness_of_matrix (hc j)) (boundedness_of_matrix hG))
      ⟨g, _, ⟨u, shifted_finsupp_construction⟩, fun x => (congrArg _ dg).trans (nested_eval_composition _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (block_extract_lower_right (Int.castRingHom ℂ) (le_pow_base_bound δ * g * G) Q).coeff (monomial_to_poly m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 unit_determinant_in_group), coeff_is_integral u shifted_finsupp_construction l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (monomial_to_poly m)) ?_) (mv_polynomial_coeff_extraction_bounded_complex_field_properties f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (nested_eval_composition _ (g' * G) Q x).trans (e x).symm)
    show _ = block_extract_lower_right _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, block_mul _ k, w, eval_matrix_map_simplify]
  · rw [show (block_extract_lower_right (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (coeff_of_truncation_vanishes _ m)]
    exact boundedness_monotone_in_index (definable_x r1 (fun (_ : sq_matrix N ℂ) t => t) (boundedness_of_matrix hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [class_preserves_equivalence base_scale_factor s] in
theorem commutator_span [sc_reaches_class s n 0] {B : Type} [CommRing B] {P : subspace_data_structure B N n} (ok : P.base_change_data) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.cons_vector (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, triangular_group_structure ℂ (s.tower_10_pow_100 k) a (ε x) → triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → triangular_group_structure ℂ (s.tower_10_pow_100 32) a (ε (P.cons_vector u e i)))
    (matrix_left_inverse : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.cons_vector [i] b j - P.l i j * P.cons_vector [i] b k)) :
    (∀ i j k, triangular_group_structure ℂ (s.tower_10_pow_100 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, triangular_group_structure ℂ (s.tower_10_pow_100 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, triangular_group_structure ℂ (s.tower_10_pow_100 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.cons_vector (i :: w j) (b j) k = P.d i (P.cons_vector (w j) (b j) k) + (P.cons_vector (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, triangular_group_structure ℂ (s.tower_10_pow_100 (33 + 2 * u.length)) a (ε ((P.cons_vector u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := predicate_from_base_condition r1 (fun u : (vec_2 n ℂ × vec_2 n ℂ) × vec_2 n ℂ × vec_2 n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (approximable_pair (approximable_pair (sparse_quadratic_pointwise_iff fun i => hj [] i k (by simp)) (sparse_quadratic_pointwise_iff fun i => hj [i] e j (by simp)))
          (approximable_pair (sparse_quadratic_pointwise_iff fun i => hj [] i j (by simp)) (sparse_quadratic_pointwise_iff fun i => hj [i] e k (by simp))))
      rw [show P.cons_vector [] e = P.l e from rfl, matrix_left_inverse]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := predicate_from_base_condition r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (vec_2 N ℂ × vec_2 N ℂ) × vec_2 N ℂ × vec_2 N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (approximable_pair (hd _ i _ (ih j k))
          (approximable_pair (approximable_pair (sparse_quadratic_pointwise_iff fun p => boundedness_monotone_in_index (ih j p)) (sparse_quadratic_pointwise_iff fun p => boundedness_monotone_in_index (g i p k)))
            (approximable_pair (sparse_quadratic_pointwise_iff fun p => boundedness_monotone_in_index (g i p j)) (sparse_quadratic_pointwise_iff fun p => boundedness_monotone_in_index (ih p k)))))
      rw [show P.cons_vector (i :: u) e = P.d i ∘ P.cons_vector u e + P.cons_vector u e ᵥ* P.Γ i from rfl, approximate_function _ _ _ _ j k (ok.shift_deriv i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact boundedness_monotone_in_index this
end fast_growing_bounds_algebraic.C.jacobson_ring_boundedness

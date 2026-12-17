module
public import Proofs.poly_shift_algebra_hom
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.coefficient_bound_shift

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

section approximation_condition_weighted_triple_approximation
variable {σ τ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem height_C_polynomial_l1_norm_height {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m h

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 h

theorem degree_add_height_degree_bounds_2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) :
    bounded_height_number_field_conditions (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem height_rename_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (f : σ → τ) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem height_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, bounded_height_number_field_conditions g' (f i)) : bounded_height_number_field_conditions (g + g * g') (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : bounded_univariate_poly_of_mv g p) (h : g ≤ g') :
    bounded_univariate_poly_of_mv g' p :=
  ⟨hp.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hp.2 k)⟩

theorem height_bound_constant_mv_poly {g : ℕ} {a : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g a) : bounded_univariate_poly_of_mv g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact coeff_bound_zero_coefficient_bound_shift g

theorem monic_X_sub_var {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    bounded_univariate_poly_of_mv g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using poly_degree_monotone_algebraic_independence_bounding hg (degree_neg_height_degree_bounds_2 (coeff_bound_variable_coefficient_bound_shift (σ := σ) i))
  · simpa using height_C_polynomial_l1_norm_height (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact coeff_bound_zero_coefficient_bound_shift g

theorem nat_le_two_pow_algebraic_independence_bounding (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end approximation_condition_weighted_triple_approximation

variable {n : ℕ}

theorem coeff_bound_shift {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine height_aeval hP _ fun i => ?_
  have h1 : bounded_height_number_field_conditions (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_variable_coefficient_bound_shift i)
  have h2 : bounded_height_number_field_conditions (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height _ (by simpa using hc i)) (poly_degree_monotone_algebraic_independence_bounding hg (coeff_bound_variable_coefficient_bound_shift 0))
  have h3 := degree_add_height_degree_bounds_2 h1 h2
  rwa [← two_mul] at h3

theorem shift_preserves_height_bound {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : bounded_univariate_poly_of_mv g p) :
    bounded_univariate_poly_of_mv (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact coeff_bound_shift hg c hc (hp.2 k)⟩

theorem shift_divisibility_adjunction (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shift_comp_shift_neg_right c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shift_comp_shift_neg_left c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem shift_eval_commute_coefficient_bound_shift {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [shift_neg_eval_move]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem aeval_nonzero_below_degree {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem move_preserves_algebraic_independence (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift_neg_eval_move]
  rw [e]
  exact h.comp (integer_shift_injective (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def adjusted_linear_form (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem shift_commutes_with_evaluation (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : triple_from_pair (adjusted_linear_form c ℓ) ρ θ u x = move c (triple_from_pair ℓ ρ θ u x) := by
  funext j
  simp only [triple_from_pair, adjusted_linear_form, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def shifted_weighted_polynomials (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.coeff_invert_map k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def shifted_equations (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def linear_map_preserves_reduction (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def extended_relation (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (linear_map_preserves_reduction M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem base_evaluation_identity (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.pullback_section_to_ring (M.base j) = triple_from_pair M.ℓ ρ θ u (cone_target_map T w) j := by
  have hΔ := aeval_nonzero_below_degree M.indep M.ne_zero.2.2.1
  rw [cone_data_transcendence_cone_existence.pullback_section_to_ring, M.poly_eval_vanish.1 j, mul_div_cancel_left₀ _ hΔ]

theorem shifted_relations_factorization (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (shifted_weighted_polynomials M c k).eval₂ (aeval (triple_from_pair (adjusted_linear_form c M.ℓ) ρ θ u (cone_target_map T w))).toRingHom M.y /
      aeval (triple_from_pair (adjusted_linear_form c M.ℓ) ρ θ u (cone_target_map T w)) (shift ℤ c M.Δ)) =
      embedding_difference_extension M.pullback_section_to_ring fun j => map (Int.castRingHom ℚ) (linear_map_preserves_reduction M c j) := by
  have hΔ := aeval_nonzero_below_degree M.indep M.ne_zero.2.2.1
  funext k
  rw [shift_commutes_with_evaluation, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [extend_point_agrees_on_original]
    simp only [shifted_weighted_polynomials, Fin.addCases_left]
    rw [shift_move_eval_identity_coefficient_bound_shift_3 c hc]
    rfl
  | right j =>
    rw [eval_extended_gen_eq_aeval, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [shifted_weighted_polynomials, Fin.addCases_right, Polynomial.eval₂_C]
    simp [linear_map_preserves_reduction, move, shift_move_eval_identity_coefficient_bound_shift_2 c hc, base_evaluation_identity, hΔ]

def change (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : cone_data_transcendence_cone_existence s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := adjusted_linear_form c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  coeff_invert_map := shifted_weighted_polynomials M c
  eqn := shifted_equations M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := extended_relation M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, independent_on_Z, hrel, h_rel_bound_3⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (nat_le_two_pow_algebraic_independence_bounding s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have delta_ne_zero_3 := coeff_bound_shift hs0 c h2 hΔ
    have h_linear_map : ∀ j, bounded_height_number_field_conditions (s + 2) (linear_map_preserves_reduction M c j) := fun j => by
      rw [linear_map_preserves_reduction, sub_eq_add_neg]
      exact degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_variable_coefficient_bound_shift _))
        (degree_neg_height_degree_bounds_2 (coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height _ (h2 j)) (coeff_bound_variable_coefficient_bound_shift _)))
    refine ⟨by omega, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (shift_preserves_height_bound hs0 c h2 hF) hB, poly_degree_monotone_algebraic_independence_bounding hB delta_ne_zero_3,
      fun o => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (shift_preserves_height_bound hs0 c h2 (hnum o)) hB, fun j q => ?_,
      poly_degree_monotone_algebraic_independence_bounding (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [adjusted_linear_form]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [shifted_weighted_polynomials, shifted_equations, Fin.addCases_left]
        exact ⟨poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (shift_preserves_height_bound hs0 c h2 (independent_on_Z k).1) hB,
          poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (shift_preserves_height_bound hs0 c h2 (independent_on_Z k).2) hB⟩
      | right j =>
        simp only [shifted_weighted_polynomials, shifted_equations, Fin.addCases_right]
        exact ⟨height_bound_constant_mv_poly (poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_mul_coefficient_bound_shift delta_ne_zero_3 (coeff_bound_variable_coefficient_bound_shift j))),
          monic_X_sub_var (by omega) j⟩
    · simp only [extended_relation]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_variable_coefficient_bound_shift _))
          (degree_neg_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (h_linear_map _) _)))
      · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_height_degree_bounds_2 (hrel _) _)
    · simp only [extended_relation]
      rw [dif_neg (by omega), h_rel_bound_3 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (integer_shift_injective c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [shifted_equations, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [shifted_equations, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (shift_preserves_homogeneous c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (integer_shift_injective c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := integer_shift_injective c hc
    refine ⟨by rw [hd]; exact shift_preserves_homogeneous c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact shift_preserves_homogeneous c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, moller_column_decomposition, modular_difference_expression_derivative⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, moller_column_decomposition, shift_preserves_homogeneous c modular_difference_expression_derivative⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [shift_commutes_with_evaluation]
    exact move_preserves_algebraic_independence c hc M.indep
  minimal := fun P => by
    rw [shift_commutes_with_evaluation, shift_eval_commute_coefficient_bound_shift, M.minimal, shift_divisibility_adjunction c hc]
  count_coloring_fibers := fun o => by
    rw [shift_commutes_with_evaluation, shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
    exact M.count_coloring_fibers o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [shift_commutes_with_evaluation, shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
    exact h
  poly_eval_vanish := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [shifted_weighted_polynomials, Fin.addCases_right, Polynomial.eval₂_C]
      rw [shift_commutes_with_evaluation]
      simp [shift_move_eval_identity_coefficient_bound_shift_2 c hc]
    · simp only [shifted_weighted_polynomials, Fin.addCases_left]
      rw [shift_commutes_with_evaluation, shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
      exact M.poly_eval_vanish.2 q
  eval_in_ideal_2 := by
    have hΔ := aeval_nonzero_below_degree M.indep M.ne_zero.2.2.1
    intro k
    rw [shift_commutes_with_evaluation]
    induction k using Fin.addCases with
    | left k =>
      simp only [shifted_equations, shifted_weighted_polynomials, Fin.addCases_left]
      rw [shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
      exact M.eval_in_ideal_2 k
    | right j =>
      simp only [shifted_equations, shifted_weighted_polynomials, Fin.addCases_right]
      simp [shift_move_eval_identity_coefficient_bound_shift_2 c hc, hΔ]
  relations := by
    rw [shifted_relations_factorization M c hc]
    refine kernel_extended_eval_from_relations _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [extended_relation, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [extended_relation, this, map_rename]
  closed := by
    rw [shifted_relations_factorization M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (embedding_difference_extension M.pullback_section_to_ring _)))
    rw [adjoin_range_eval_extended_eq_adjoin_range_z]
    exact M.closed
  mvpoly_eq_sum_monomials_from_support := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.mvpoly_eq_sum_monomials_from_support L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [shift_move_eval_identity_coefficient_bound_shift_2 c hc]
      exact h1
    · rw [shift_move_eval_identity_coefficient_bound_shift_3 c hc]
      exact h2
    · rw [shift_move_eval_identity_coefficient_bound_shift_3 c hc, shift_move_eval_identity_coefficient_bound_shift_2 c hc]
      exact h3 o

end Change

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.coefficient_bound_shift

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.coefficient_bound_shift

public theorem main_result_177 : transcendence_cone_existence.coefficient_bound_shift := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, corollary_Q⟩ := nonzero_homogeneous_has_nonvanishing_eval M.homogeneous.1 M.ne_zero.2.2.1
  have total_coeff_degree : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans total_coeff_degree
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.lift_iterate_monotone (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(shift_preserves_homogeneous c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (integer_shift_injective c hc (h.trans (map_zero _).symm)),
    shift_coeff_derivative M.homogeneous.1]
  exact corollary_Q

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

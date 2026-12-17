import Proofs.valuation_ring_quotient

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V valuation_derivation_degree.V.transcendental_valuation_approximation IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F]

theorem transcendental_approximation_bound (hH : filter_structure_shift_lift_convexity.limit_closure_of_admissible) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : place_type_measure_minkowski_constructions k F, P.1 (x - algebraMap k F a) < 1 → P.to_fin_conversion (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have transcendental_sub : Transcendental k (x - algebraMap k F a) := (transcendental_sub_algebra_map (transcendental_extension_transcendental_valuation_approximation_2.mk hx) a).tr
  have residual_vector : x - algebraMap k F a ≠ 0 := fun e => transcendental_sub (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : place_type_measure_minkowski_constructions k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((polys_coeff_ne_one_finite x0).subset fun P h => ne_of_gt h).union (polys_eval_finite_preimage hx T.finite_toSet)
  have hZ' : ∀ P : place_type_measure_minkowski_constructions k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.valuation_residue_unique, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.ev_eq_zero_of_val_gt_one c)
    simpa [e] using P.valuation_sub_algebra_map_lt_one this
  set Z := (monomial_weight k (x - algebraMap k F a))⁺.support
  have morphism_evaluation_at_points : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, valuation_of_element, Finsupp.zero_apply,
      ← P.valuation_of_over_prime_positive residual_vector]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, morphism_evaluation_at_points, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [morphism_evaluation_at_points, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.ev_eq_zero_of_val_gt_one h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have int_to_complex_embedding_multivariate_system_framework : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.to_fin_conversion (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have double_poly_map : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [submatrix_adjugate_row m1 double_poly_map, ← transcendental_positive_degree transcendental_sub]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, valuation_of_element, Finsupp.zero_apply]
    have := (P.valuation_of_over_prime_positive residual_vector).2 ((morphism_evaluation_at_points P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.to_fin_conversion (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, int_to_complex_embedding_multivariate_system_framework, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.valuation_of_over_prime_positive residual_vector).2 ((morphism_evaluation_at_points Q).1 hQ); omega).1 h1 P ((morphism_evaluation_at_points P).2 hP)
  omega

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation

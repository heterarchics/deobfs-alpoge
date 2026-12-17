import Proofs.rank_bound_monotonicity
import Proofs.bounded_complex_property
import Proofs.effective_nullstellensatz_2
import Proofs.ackermann_growth_bounds
import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_height_and_weighted_combinations
open MvPolynomial gl_scaling_invariance K K.dependence_transfer
open tower_exp_and_integral_bounds (denominator_monotone bounded_finsum bounded_finprod set_closed_under_mul_representation_galois_scaled_hom)
open scoped Classical
variable {R : ℕ} (b : growth_param_conditions R)
include b
theorem trace_integrality_bound_effective_nullstellensatz_and_derivations {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : vanishing_ideal_cone_geometry R p.gen) {a : E} (h : vanishing_ideal_cone_geometry R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have iterate_bound_by_next_a : ∀ j, tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[4] (A j R) ≤ A (j + 1) R := fun j => (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound b)).trans_eq tower_law_A.symm
  have a1 := bounded_finprod (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : vanishing_ideal_cone_geometry (A 2 R) (a * p.basis i) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (denominator_monotone h (base_three_property_automorphism_valuation_transfer le_rfl)) (denominator_monotone a1 (iterate_bound_by_next_a 0)) (ring_hom_agreement_on_vanishing_elements b (by norm_num))) (iterate_bound_by_next_a 1)
  have a3 : vanishing_ideal_cone_geometry (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    denominator_monotone (bounded_finsum (base_three_property_automorphism_valuation_transfer ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => algebraic_element_preserved_forward ι.toRingHom a2) (iterate_bound_by_next_a 2)
  obtain ⟨u, v⟩ := (bounded_complex_number_property_holds_root_norm_and_integrality _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (filter_mul_step b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (A_factorial_bound b le_rfl)) (up le_rfl))))
theorem gen (id : lie_ideal_nerette_bound) (fl : bounded_set_finiteness) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : complex_invariance R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | spectral_gap_data (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (tower_exp_and_integral_bounds.equiv_preserves_second_component q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (scaled_y0 s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, volume_bound_measure, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -, four_vector_interleave⟩ := fl _ {z | vanishing_ideal_cone_geometry (A 9 R) z} (tower_one_lower_bound b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => power_p_minus_one_in_closure.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← power_p_minus_one_in_closure] at four_vector_interleave
  let p := IntermediateField.adjoin.powerBasis (total_scale.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y one_le_y_x y2 using fun i a => trace_integrality_bound_effective_nullstellensatz_and_derivations (tower_one_lower_bound (tower_one_lower_bound b)) p four_vector_interleave.1 (height_of_map_injective (algebraMap _ ℂ) integer_matrix_one) (a := ⟨_, m a⟩)
    (height_of_map_injective (algebraMap _ ℂ) (denominator_monotone (g2.2 a) (base_three_property_automorphism_valuation_transfer le_rfl))) i
  have y0_in_domain_X : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := main_result_step_one s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (y0_in_domain_X i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [y0_in_domain_X, show A 15 R = A 5 (A 1 (A 9 R)) by rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence]]
  exact one_le_y_x i a

end fast_growing_bounds_algebraic.galois_height_and_weighted_combinations

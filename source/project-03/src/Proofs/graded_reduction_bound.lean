module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.graded_quotient_decomposition
public import Proofs.bounded_degree_construction
public import Proofs.vanishing_ideal_kernel
public import Proofs.nonzero_divisor_base_change

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.gaussian_theta_transformations bounded_height_framework.graded_localization_algebra Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def bounding_factorial_expression (G : ℕ → ℕ) (s N option_condition : ℕ) : ℕ := N * option_condition * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem tensor_element_is_nonzero_divisor {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {s : ℕ}
    (T : ConeData g M) (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (hN : 0 < N) (h_family_bound_2 : N ∣ (G s)!)
    {F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g} (hF : T.cone_fibration_structure N F)
    (hypothesis_name : ∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) (hcard : card F.base_type ≤ s) (i : F.Open)
    (a c : F.base_type) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] adjoin_inverse_eval (complex_extension_type g) (F.den i)) L]
    [Algebra (adjoin_inverse_eval (complex_extension_type g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] adjoin_inverse_eval (complex_extension_type g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (h_alg_indep_basis : ∀ b : adjoin_inverse_eval (complex_extension_type g) (F.den i), algebraMap (adjoin_inverse_eval (complex_extension_type g) (F.den i)) L b = algebraMap (k ⊗[ℤ] adjoin_inverse_eval (complex_extension_type g) (F.den i)) L (1 ⊗ₜ b))
    (x : adjoin_subalgebra (adjoin_inverse_eval (complex_extension_type g) (F.den i)) F.coord c) (hx : (x : complex_extension_type g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[adjoin_inverse_eval (complex_extension_type g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[adjoin_inverse_eval (complex_extension_type g) (F.den i)] adjoin_subalgebra (adjoin_inverse_eval (complex_extension_type g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, existence_of_differentiable_determinant_function, hl⟩ :=
    algebraic_independence_construction hG hT T hs hN h_family_bound_2 hF hypothesis_name hcard i c
  choose l hla h_last_bound using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] adjoin_subalgebra (adjoin_inverse_eval (complex_extension_type g) (F.den i)) F.coord c) :=
    fun k' _ hk' => tensor_X_l_nonzero_divisor hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy) w hw π hπ existence_of_differentiable_determinant_function (l a) (h_last_bound a) k' hk'
  exact nonzero_divisor_base_change H k L S hk h_alg_indep_basis

theorem graded_reduction_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {s : ℕ} (T : ConeData g M)
    (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_family_bound_2 : N ∣ (G s)!)
    {F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g} (hF : T.cone_fibration_structure N F)
    (hypothesis_name : ∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) (hcard : card F.base_type ≤ s) :
    ∀ p : ℕ, p.Prime → bounding_factorial_expression G s N F.option_condition < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.extension_data_valuation_ring_integral_closure k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.eval_ideal T.root ω ∧
        (∀ P, ρ.red (T.cone.quotient_mk P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.action_2 d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < bounding_factorial_expression G s N F.option_condition :=
    Nat.mul_pos (Nat.mul_pos hN hF.option_condition_2) (Nat.factorial_pos _)
  have hcast : ((bounding_factorial_expression G s N F.option_condition : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [bounding_factorial_expression, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨h_cast_left, ht_result⟩, hnk⟩ := hcast
  have h_not_dvd : ¬p ∣ T.N₀ := fun h => h_cast_left ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_not_dvd k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.map_separable p hp h_not_dvd).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have bounded_integral_power_and_root : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_forall_b_y⟩ := T.cone.separable_root_annihilator_existence T.aeval_root_in_cone hsep bounded_integral_power_and_root
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.action_2) := weightedGradedAlgebra k T.cone.action_2
  have left_kernel_of_one_minus_eps := T.cone.homogeneous_ideal_is_weighted_homogeneous ω T.action_homogeneous
  have hden : ∀ i, T.cone.eval_num_over_den T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, ConeData.mk_n_pair, Cone.cone_reduction_on_scaled_polynomial]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_cast_left)
      fun h => hch _ (T.h_not_in_cone _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.eval_ideal T.root ω
    red := T.cone.eval_num_over_den T.root ω
    grade := graded_component_of_quotient (weightedHomogeneousSubmodule k T.cone.action_2) (T.cone.eval_ideal T.root ω)
    cohomology_at_zero := quotient_graded_algebra _ _ left_kernel_of_one_minus_eps
    adjoin_range_eq_top := ?adjoin
    red_in_teichmuller_prod := ?term_bgyaja
    h_option_nonzero := ht_result
    h_red_den_ne_zero := hden
    jacobian_nonzero := ?jacobian
    dvr_characterization_of_range := ?dvr_characterization_of_range
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.graded_component_lift_cone_ideal_structure hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.quotient_mk (X v), by
        rw [Cone.cone_reduction_on_evaluation, MvPolynomial.map_X]⟩)
  case term_bgyaja =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.eigenvector_lifts_to_weighted_homogeneous_polynomial hF.scale_degree_bound hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (map_preserves_weighted_homogeneity_gaussian_theta_transformations _ hG))
  case jacobian =>
    intro f
    rw [hF.jacobian_of_up_G_h, Cone.cone_reduction_on_evaluation]
    exact fun h => hW _ (hF.shift_reindex_equiv f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case dvr_characterization_of_range =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.eval_ideal T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_cast_left).map _
    obtain ⟨a, ha⟩ := hxy (hF.cone_fibration_equiv.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.cone_fibration_equiv.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, ConeData.mk_n_pair, Cone.cone_reduction_on_scaled_polynomial, mul_pow,
      mul_assoc] at ha hb
    have h_weakly_regular_cons := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_weakly_reg_cons := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_weakly_regular_cons.2).1
    exact divisibility_from_coprime_powers (fun h => hch T.k₁ (T.h_not_in_cone _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_weakly_reg_cons hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : adjoin_inverse_eval (complex_extension_type g) (F.den i), ∃ (m : ℕ) (r : T.cone.quotient_ring_2),
        algebraMap T.cone.quotient_ring_2 _ (F.den i) ^ m * b = algebraMap T.cone.quotient_ring_2 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := integral_element_has_denominator_power
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.localization_extension_from_annihilator he h_forall_b_y (F.den i) hB (hden i) L hL
    exact tensor_element_is_nonzero_divisor hG hT T hs hN h_family_bound_2 hF hypothesis_name hcard i a c k L S hnk hcomp _ rfl

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

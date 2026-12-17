module

public import Proofs.witt_conjugation_wedge
import Proofs.teichmuller_module_map

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

private def poly_to_finsupp_linear_equiv (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem equiv_maps_X_pow_to_single_finsupp (l : ℕ) : poly_to_finsupp_linear_equiv p m (Polynomial.X ^ l) = single_finsupp_probabilistic_independence_bounds l := by
  simpa [poly_to_finsupp_linear_equiv, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem equiv_maps_X_mul_to_shift (f : (ZMod (p ^ (m + 1)))[X]) :
    poly_to_finsupp_linear_equiv p m (Polynomial.X * f) = project_all p m (· + 1) (poly_to_finsupp_linear_equiv p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, equiv_maps_X_pow_to_single_finsupp, equiv_maps_X_pow_to_single_finsupp, map_smul, shift_map_single_index]

private def witt_ideal (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem X_minus_one_in_ideal_module_map_teichmuller_3 : Polynomial.X - 1 ∈ witt_ideal p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem p_mem_E : (p : (ZMod (p ^ (m + 1)))[X]) ∈ witt_ideal p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem X_pow_p_pow_m_minus_one_in_ideal_pow : Polynomial.X ^ p ^ m - 1 ∈ witt_ideal p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 X_minus_one_in_ideal_module_map_teichmuller_3).pow_pow_add_one p_mem_E m)

omit [Fact p.Prime] in
private theorem ideal_pow_elem_vanishes_at_one {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ witt_ideal p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (witt_ideal p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [witt_ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem ideal_pow_factorization (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ witt_ideal p m ^ n) :
    ∃ G : theta_function_properties_trace_identities_and_valuation_bounds p m, X.SubmoduleExpression Nat.cast G ∧ poly_to_finsupp_linear_equiv p m f ∈ G ∧
      ∀ v ∈ G, (poly_to_finsupp_linear_equiv p m).symm v ∈ witt_ideal p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨supported_submodule_module_map_teichmuller p m (poly_to_finsupp_linear_equiv p m f).support, equivariant_zeta_structure.SubmoduleExpression.finset_mem _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (witt_ideal p m) n] at hf
    nth_rw 1 [witt_ideal] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, h_y_property_3, h_group⟩ := ih hy
    obtain ⟨G', hG', witness_exists_3, h_aeval_fderiv⟩ := ih hz
    have h_iso : ∀ u ∈ G ⊔ G', (poly_to_finsupp_linear_equiv p m).symm u ∈ witt_ideal p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (h_group g hg) (h_aeval_fderiv g' hg')
    have e₁ : ∀ s, poly_to_finsupp_linear_equiv p m ((Polynomial.X - 1) * s) =
        (project_all p m (· + 1) - LinearMap.id : localization_at_prime_derivation_existence_localization p m →ₗ[_] _) (poly_to_finsupp_linear_equiv p m s) := by
      simp [sub_mul, equiv_maps_X_mul_to_shift]
    have e₂ : ∀ s, poly_to_finsupp_linear_equiv p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] _)
          (poly_to_finsupp_linear_equiv p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.height_sup_le_bounded_arithmetic_instances_3 hG').approximate_function, ?_, fun v boolean_component_weight => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left h_y_property_3))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right witness_exists_3))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      rw [pow_succ' (witt_ideal p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (poly_to_finsupp_linear_equiv p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul X_minus_one_in_ideal_module_map_teichmuller_3 (h_iso u hu)
      · rw [← (poly_to_finsupp_linear_equiv p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul p_mem_E (h_iso u' hu')

private theorem X_divides_monomial_difference_element : X.SubmoduleExpression Nat.cast (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds (p ^ m) - single_finsupp_probabilistic_independence_bounds 0)) := by
  obtain ⟨G, hG, hf, boolean_component_weight⟩ := ideal_pow_factorization X (m + 1) X_pow_p_pow_m_minus_one_in_ideal_pow
  have witt_trunc_lift : ∀ l, (poly_to_finsupp_linear_equiv p m).symm (single_finsupp_probabilistic_independence_bounds l) = Polynomial.X ^ l := fun l =>
    (poly_to_finsupp_linear_equiv p m).symm_apply_eq.2 (equiv_maps_X_pow_to_single_finsupp l).symm
  convert hG.predicate_monotone_in_radius_v2 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨h_v_maps_to_a, h_mem_set_3⟩ => ?_
  · rwa [map_sub, equiv_maps_X_pow_to_single_finsupp, ← pow_zero Polynomial.X, equiv_maps_X_pow_to_single_finsupp] at hf
  · exact sub_mem (single_mem_supported_2 (by simp)) (single_mem_supported_2 (by simp))
  rw [SetLike.mem_coe, supported_submodule_module_map_teichmuller, Finsupp.supported_eq_span_single, Set.image_pair] at h_mem_set_3
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h_mem_set_3
  have h0 := ideal_pow_elem_vanishes_at_one (boolean_component_weight _ h_v_maps_to_a)
  simp only [map_add, map_smul, witt_trunc_lift, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem equivariant_zeta_structure.unit_entry_implies_divisibility {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) : X.divisibility_condition_algebra (Finsupp.single a 1) (closure_transfer_across_spans v) := by
  refine equivariant_zeta_structure.divisibility_condition_algebra.approximation_cong_scalar m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
    (Finsupp.lapply (p ^ m)).smulRight (single_finsupp_probabilistic_independence_bounds a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : orthogonal_idempotent_decomposition_spectral_decomposition_core f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => mem_support_iff_vanishes_outside.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds (p ^ m) - single_finsupp_probabilistic_independence_bounds 0)).map f = closure_transfer_across_spans v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((X_divides_monomial_difference_element X).map hf).w_condition_implies_k_condition

end entropy_decomposition_determinant.module_map_teichmuller

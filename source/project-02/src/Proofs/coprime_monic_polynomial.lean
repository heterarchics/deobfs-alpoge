import Proofs.aeval_regularity
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

open bounded_height_framework.reduced_basis_valuation Polynomial

theorem sum_neg_valuation_finite {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.to_fin_conversion t = -n)
    (hreg : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P → Q.upper_tail_sup 0 t) : (property_closed_under_division k t).derivation_negativity_degree = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hP
    omega
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_eq_single P]
  · rw [valuation_agrees_with hL.valuation_finite_support_3 ht, hP]
    omega
  · intro Q _ hQ
    rw [valuation_agrees_with hL.valuation_finite_support_3 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem coprime_pair_linear_bound {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ derivation_extension_lattice_reduction.restrict_2 a b) (kernel_nonzero : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [derivation_extension_lattice_reduction.restrict_2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => kernel_nonzero ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem boundary_coefficient_nonzero {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : valuation_subring_data_reduced_basis_valuation k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : derivation_extension_lattice_reduction.quadratic_extension_data F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    omega
  have heq : y ^ a + ∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [derivation_extension_lattice_reduction.half_module, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.upper_tail_sup (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.valuation_sum_of_each_ge hL.multiplicative_to_additive_valuation _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := coprime_pair_linear_bound (by omega) hab hp hp0
    have hxp : P.upper_tail_sup ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio hx0, hIs.pole.1]))
    have hyp : P.upper_tail_sup ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio hy0, hIs.pole.2]))
    refine P.val_mono_valuation_algebraic_properties_3 ?_ (P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hL.trivial_on_base _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.to_fin_conversion (y ^ a) = (a : ℤ) * -b := by rw [P.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have nonempty_set : (∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left nonempty_set
  rw [← P.valuation_neg_symmetry hL.valuation_log_index_multiplicative_height_valuation_decompositio, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem univariate_monic_degree_a {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (partial_aeval_to_polynomial 1 (derivation_extension_lattice_reduction.half_module a b c)).Monic ∧ (partial_aeval_to_polynomial 1 (derivation_extension_lattice_reduction.half_module a b c)).natDegree = a := by
  have exp_nilpotent_intertiner : partial_aeval_to_polynomial 1 (derivation_extension_lattice_reduction.half_module a b c) =
      X ^ a + ∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [partial_aeval_to_polynomial, derivation_extension_lattice_reduction.half_module, Polynomial.algebraMap_apply, C_mul, C_pow]
  have total_coeff_degree : (∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [derivation_extension_lattice_reduction.restrict_2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [exp_nilpotent_intertiner]
  refine ⟨monic_X_pow_add total_coeff_degree, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem normalized_monic_degree_b {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (partial_aeval_to_polynomial 0 (MvPolynomial.C (c (b, 0))⁻¹ * derivation_extension_lattice_reduction.half_module a b c)).Monic ∧
      (partial_aeval_to_polynomial 0 (MvPolynomial.C (c (b, 0))⁻¹ * derivation_extension_lattice_reduction.half_module a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ derivation_extension_lattice_reduction.restrict_2 a b := by
    simp only [derivation_extension_lattice_reduction.restrict_2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (derivation_extension_lattice_reduction.restrict_2 a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have exp_nilpotent_intertiner : partial_aeval_to_polynomial 0 (MvPolynomial.C (c (b, 0))⁻¹ * derivation_extension_lattice_reduction.half_module a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : partial_aeval_to_polynomial 0 (MvPolynomial.C (c (b, 0))⁻¹ * derivation_extension_lattice_reduction.half_module a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ derivation_extension_lattice_reduction.restrict_2 a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [partial_aeval_to_polynomial, derivation_extension_lattice_reduction.half_module, Polynomial.algebraMap_apply]
    have intro_hypothesis_7 : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * intro_hypothesis_7
  have h_sign_order_bounds : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have kernel_nonzero := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [derivation_extension_lattice_reduction.restrict_2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra independent_on_Z
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact kernel_nonzero (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have cone_element_from_finset : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr h_sign_order_bounds)
  rw [exp_nilpotent_intertiner]
  refine ⟨monic_X_pow_add cone_element_from_finset, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open NumberField MvPolynomial V_structure

variable {k : Type} [Field k] [NumberField k]

private theorem exists_n_c_in_integral_adjoin (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : 𝓞 k, (N : k) * c ∈ Algebra.adjoin ℤ {(θ : k)} := by
  let pb : PowerBasis ℚ k :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : k))).map
      ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have hgen : pb.gen = θ := by simp [pb]
  have hint : IsIntegral ℤ pb.gen := hgen ▸ RingOfIntegers.isIntegral_coe θ
  have w_integral_multiple : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 w_integral_multiple
  have hn' : (n : ℚ) = Algebra.discr ℚ pb.basis := by simpa using hn
  have kernel_nonzero : (n : ℚ) ≠ 0 := hn' ▸ Algebra.discr_not_zero_of_basis ℚ pb.basis
  refine ⟨n.natAbs, Int.natAbs_pos.2 (by exact_mod_cast kernel_nonzero), fun c => ?_⟩
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint
    (RingOfIntegers.isIntegral_coe c)
  rw [← hn', hgen, Algebra.smul_def, map_intCast] at h
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice n with h2 | h2
  · rwa [h2]
  · rw [h2, Int.cast_neg, neg_mul]
    exact neg_mem h

omit [NumberField k] in
private theorem adjoin_element_polynomial_rep (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have h_nat_degree_bound_2 : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p h_nat_degree_bound_2)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

private theorem exists_n_integral_polynomial_representation (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N L : ℕ, 0 < N ∧ ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (N : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  obtain ⟨N, hN, hmem⟩ := exists_n_c_in_integral_adjoin θ hθ
  exact ⟨N, _, hN, fun c => adjoin_element_polynomial_rep θ (hmem c)⟩

private theorem eval2_homogeneous_scaling_kahler_differential_scheme_theory {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def even_index_embedding (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def odd_index_embedding (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem interpolation_even_recovers_value {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : interleave_theta_powers M θ y (even_index_embedding M i) = y i := by
  unfold interleave_theta_powers
  rw [show (even_index_embedding M i : ℕ) % 2 = 0 by simp only [even_index_embedding, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [even_index_embedding, Fin.val_mk]; omega)

private theorem interpolation_odd_recovers_scaled_value {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    interleave_theta_powers M θ y (odd_index_embedding M i) = y i * algebraMap k F (θ : k) := by
  unfold interleave_theta_powers
  rw [show (odd_index_embedding M i : ℕ) % 2 = 1 by simp only [odd_index_embedding, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [odd_index_embedding, Fin.val_mk]; omega)

private noncomputable def lift_homogeneous_polynomial (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (odd_index_embedding M b) ^ (l : ℕ) * X (even_index_embedding M b) ^ (L - l) *
    rename (even_index_embedding M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem lift_preserves_homogeneity {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (lift_homogeneous_polynomial M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem aeval_lift_identity {M L N : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (N : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (interleave_theta_powers M θ y) (lift_homogeneous_polynomial M L n G b) =
      N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have h_y_witness_2 : interleave_theta_powers M θ y ∘ even_index_embedding M = y := funext (interpolation_even_recovers_value θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (N : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have house_pow_le_pow_house : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [lift_homogeneous_polynomial, map_sum, map_mul, map_pow, aeval_X, aeval_rename, h_y_witness_2,
    aeval_monomial, interpolation_even_recovers_value, interpolation_odd_recovers_scaled_value, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [house_pow_le_pow_house, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

theorem polynomial_clearing_denominators_result : polynomial_clearing_denominators := by
  intro k _ _ V D θ hθ hgen
  obtain ⟨N, L, hN, h_deg⟩ := exists_n_integral_polynomial_representation θ hgen
  choose n hn using h_deg
  refine ⟨N, L, hN, fun G e hG h_group b => ⟨lift_homogeneous_polynomial V.M L n G b,
    lift_preserves_homogeneity n hG b, ?_, fun F _ _ y => aeval_lift_identity hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, h_s_c_ne_zero⟩ := h_group.2 x hx _ hxj
  have h_siegel_exists : algebraMap k V.K (θ : k) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hθ)
  let u : k := ((θ : k) ^ (j.val % 2))⁻¹
  have h_sum_elim_eq : (fun i => V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j) = interleave_theta_powers V.M θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    funext i
    have h0 := V.elem_map_nonzero 0
    have h1 := V.elem_map_nonzero ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.elem_map_nonzero ⟨i / 2, by have := i.isLt; omega⟩
    simp only [normalized_coordinate_vector, interleave_theta_powers, u, map_inv₀, map_pow]
    field_simp
  have hmem : (N : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.formal_rationality_iff _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [h_sum_elim_eq, aeval_lift_identity hn G b, aeval_def, eval₂_map,
    eval2_homogeneous_scaling_kahler_differential_scheme_theory _ hG, ← eval₂_map, ← aeval_def, ← h_s_c_ne_zero, map_mul, hs]
  ring

end bounded_height_framework.V.extended_scheme_height_properties

import Mathlib
import Proofs.galois_descent_valuation_6
import Proofs.galois_descent_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv OpSubgroupStructure dvd_map)
open Top.galois_span_eigenvectors
open Top (filtration_structure_filtration_weight_decomposition)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)


theorem aeval_eigenvector_rational {m : ℕ} {A : sq_matrix m ℂ} {z : vec_2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem valuation_power_difference {p : ℕ} (v : rule_entry p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine nonarchimedean_add_le v.le_add_dup ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem frobenius_valuation_bound {p : ℕ} (v : rule_entry p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact nonarchimedean_add_le v.le_add_dup ((v.fr _).2 t1) (valuation_power_difference v t1 s1 h1 p)

theorem frobenius_iterate_is_isometry {p : ℕ} (v : rule_entry p) {f : ℕ} (f_i_nonzero : 0 < f) : valuation_power_approximation v f (v.σ ^ f) :=
  ⟨f_i_nonzero, fun a _ ha => (frobenius_valuation_bound v f a ha).1⟩


theorem aeval_eigenvector_general_field {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : sq_matrix m ℂ} {z : vec_2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem aeval_commutes_with_map_galois_descent_and_valuation_bounds {m : ℕ} (M : sq_matrix m ℚ) (Q : ℚ[X]) : matrix_degree_bounded.le_pow_base_bound (aeval M Q) = aeval (matrix_degree_bounded.le_pow_base_bound M) Q := by
  have h : ∀ N : sq_matrix m ℚ, matrix_degree_bounded.le_pow_base_bound N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem eigenvalue_existence_galois_descent_and_valuation_bounds {m : ℕ} (δ₀ : sq_matrix m ℚ) {b : ℂ} (hb : b ∈ scaling_factor_existence δ₀) : ∃ z : vec_2 m ℂ, z ≠ 0 ∧ matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = matrix_degree_bounded.le_pow_base_bound δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - matrix_degree_bounded.le_pow_base_bound δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem alternating_map_scalar_linearity {n : ℕ} (L : structure_alt_jac n) {R : Type} [CommRing R] (r : R) (v : vec_2 n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem alternating_map_complex_extension (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) : ad D.L ℂ (unit_conjugate x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, unit_conjugate, Matrix.sum_apply, Matrix.map_apply]

theorem scalar_mul_eq_id_on_fixed_submodule (D : data_bundle_almost_complex_lattice_automorphic) {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hx : x ∈ real_span_lie 𝔱) {δ : sq_matrix D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    map_to_real_x δ *ᵥ x = x := by
  have e : ∀ a, map_to_real_x δ *ᵥ int_to_rat_coe a = int_to_rat_coe (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (int_to_rat_coe '' (𝔱 : Set (vec_2 D.n ℚ))) ≤ LinearMap.eqLocus (map_to_real_x δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg int_to_rat_coe (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem fixed_point_implies_diagonalizable (D : data_bundle_almost_complex_lattice_automorphic) {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (h : filtration_structure_module_map_teichmuller_2.is_maximal_toroidal_subalgebra D 𝔱 x) : D.matrix_entrywise_bounded_analytic x := by
  have le : D.minimal_sub_object x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def fixed_field_of_embedding (τ : fixed_weight_structure) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (to_rat_alg_hom τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem le_iff_fixed_field_containment {k : filtration_structure_filtration_weight_decomposition} {τ : fixed_weight_structure} : stabilizer_of_coloring k τ ↔ k ≤ fixed_field_of_embedding τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem minpoly_roots_card_le_degree {m : ℕ} (δ₀ : sq_matrix m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem adjoin_fixed_by_power {m : ℕ} (δ₀ : sq_matrix m ℚ) (σ : fixed_weight_structure) : stabilizer_of_coloring (IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) (σ ^ m.factorial) := by
  refine le_iff_fixed_field_containment.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := ring_equiv_preserves_roots σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact affine_transform (minpoly_roots_card_le_degree δ₀) hS (by exact_mod_cast hb')


abbrev minpoly_roots_finset {m : ℕ} (δ₀ : sq_matrix m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem mem_roots_iff_mem_adjoin {m : ℕ} {δ₀ : sq_matrix m ℚ} {b : ℂ} : b ∈ minpoly_roots_finset δ₀ ↔ b ∈ scaling_factor_existence δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def product_poly_of_evals {m : ℕ} (δ₀ : sq_matrix m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ minpoly_roots_finset δ₀, (Polynomial.X - C (aeval b Q))

theorem aeval_delta0Q_root_of_product {m : ℕ} (δ₀ : sq_matrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (matrix_degree_bounded.le_pow_base_bound (aeval δ₀ Q)) (product_poly_of_evals δ₀ Q) = 0 := by
  set A := matrix_degree_bounded.le_pow_base_bound δ₀
  set map_ofReal_formula := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A map_ofReal_formula = 0 := by
    rw [aeval_map_algebraMap, ← aeval_commutes_with_map_galois_descent_and_valuation_bounds, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : map_ofReal_formula.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : map_ofReal_formula.roots.Nodup := nodup_roots (hs.map)
  have e : map_ofReal_formula = ∏ b ∈ minpoly_roots_finset δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits map_ofReal_formula).eq_prod_roots_of_monic mon
  have dvd_map : map_ofReal_formula ∣ (product_poly_of_evals δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, product_poly_of_evals, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := dvd_map
  rw [aeval_commutes_with_map_galois_descent_and_valuation_bounds, ← aeval_map_algebraMap ℂ (matrix_degree_bounded.le_pow_base_bound δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem nonvanishing_det_from_nonvanishing_evals {m : ℕ} (δ₀ : sq_matrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ scaling_factor_existence δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (matrix_degree_bounded.le_pow_base_bound (aeval δ₀ P)).det = 0 := by
    rw [show matrix_degree_bounded.le_pow_base_bound (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := aeval_eigenvector_general_field (K := ℂ) (show matrix_degree_bounded.le_pow_base_bound (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (product_poly_of_evals δ₀ P)
  rw [aeval_delta0Q_root_of_product δ₀ hs P, zero_mulVec] at e2
  have g_inverse_lipschitz : aeval (0 : ℂ) (product_poly_of_evals δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, product_poly_of_evals, eval_prod, Finset.prod_eq_zero_iff] at g_inverse_lipschitz
  obtain ⟨b, hb, eventually_property_c_at_top⟩ := g_inverse_lipschitz
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at eventually_property_c_at_top
  exact h b (mem_roots_iff_mem_adjoin.1 hb) eventually_property_c_at_top


theorem product_poly_map_invariant {m : ℕ} (δ₀ : sq_matrix m ℚ) (Q : ℚ[X]) (σ : fixed_weight_structure) : (product_poly_of_evals δ₀ Q).map (σ : ℂ →+* ℂ) = product_poly_of_evals δ₀ Q := by
  rw [product_poly_of_evals, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact mem_roots_iff_mem_adjoin.2 (ring_equiv_preserves_roots σ (mem_roots_iff_mem_adjoin.1 hb))
  · exact mem_roots_iff_mem_adjoin.2 (ring_equiv_preserves_roots σ.symm (mem_roots_iff_mem_adjoin.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [aeval_eigenvalue_map]

theorem rational_integral_implies_integer_galois_descent_and_valuation_bounds_3 {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem integrality_of_conjugates_implies_integrality {m : ℕ} (δ₀ : sq_matrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ scaling_factor_existence δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := product_poly_of_evals δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have root_string_ratio_bound : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (mem_roots_iff_mem_adjoin.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have theorem_a_height_bounds_and_theta_series_approximation : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := galois_descent ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (product_poly_map_invariant δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have p_lifts_to_ring : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := rational_integral_implies_integer_galois_descent_and_valuation_bounds_3 (theorem_a_height_bounds_and_theta_series_approximation n) (root_string_ratio_bound n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, parabolic_automorphism_structure⟩ := lifts_and_natDegree_eq_and_monic p_lifts_to_ring mon
  refine ⟨H, parabolic_automorphism_structure, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (matrix_degree_bounded.le_pow_base_bound : sq_matrix m ℚ → sq_matrix m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc matrix_degree_bounded.le_pow_base_bound (aeval (aeval δ₀ Q) H) = matrix_degree_bounded.le_pow_base_bound (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg matrix_degree_bounded.le_pow_base_bound (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (matrix_degree_bounded.le_pow_base_bound (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (aeval_commutes_with_map_galois_descent_and_valuation_bounds _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (matrix_degree_bounded.le_pow_base_bound (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = matrix_degree_bounded.le_pow_base_bound 0 := by rw [aeval_delta0Q_root_of_product δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem p_adic_vanishing_coprime {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have distance_bound_for_approximants_probabilistic_independence_bounds : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos distance_bound_for_approximants_probabilistic_independence_bounds
  have k_nonneg : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [k_nonneg]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have dvd_map : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (distance_bound_for_approximants_probabilistic_independence_bounds.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have h_gcd_dvd : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero dvd_map ne
    simp at this; omega
  rw [h_gcd_dvd, Int.cast_zero] at k_nonneg
  exact (mul_eq_zero.1 k_nonneg.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem vector_vanishing_coprime {n p : ℕ} (hp : p.Prime) {X : sq_matrix n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine p_adic_vanishing_coprime hp fun M M0 countable_mv_polynomial => ?_
  obtain ⟨j, A, e⟩ := h M M0 countable_mv_polynomial
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [map_int_to_rat] using this

theorem eqv_zero_add {n p M : ℕ} {X Y : sq_matrix n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [map_int_to_rat] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def integral_after_scaling {n : ℕ} (p : ℕ) (Y : sq_matrix n ℚ) : Prop := ∃ j : ℕ, ∃ Z : sq_matrix n ℤ, (p : ℚ) ^ j • Y = map_int_to_rat Z

theorem eqv_zero_mul_integral {n p M : ℕ} {X Y : sq_matrix n ℚ} (hX : Eqv p M X 0) (hY : integral_after_scaling p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : sq_matrix n ℤ, map_int_to_rat (B * C) = map_int_to_rat B * map_int_to_rat C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = map_int_to_rat Z * ((M : ℚ) • map_int_to_rat A) := by rw [eZ, eA]
      _ = (M : ℚ) • map_int_to_rat (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • map_int_to_rat A) * map_int_to_rat Z := by rw [eA, eZ]
      _ = (M : ℚ) • map_int_to_rat (A * Z) := by rw [hz, smul_mul_assoc]


theorem ad_additivity {n : ℕ} (L : structure_alt_jac n) {R : Type} [CommRing R] (v w : vec_2 n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_int_rational_compat {n : ℕ} (L : structure_alt_jac n) (b : vec_2 n ℤ) : ad L ℚ (cast_vec_int_to_rat b) = map_int_to_rat (ad L ℤ b) := by
  ext i j
  simp only [ad, cast_vec_int_to_rat, map_int_to_rat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem coercion_mul_vec_compat {n : ℕ} (U : sq_matrix n ℤ) (b : vec_2 n ℤ) : map_int_to_rat U *ᵥ cast_vec_int_to_rat b = cast_vec_int_to_rat (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem coercion_mul_multiplicative {n : ℕ} (B C : sq_matrix n ℤ) : map_int_to_rat (B * C) = map_int_to_rat B * map_int_to_rat C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem rational_vector_clear_denominators {n : ℕ} (a : vec_2 n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : vec_2 n ℤ, cast_vec_int_to_rat a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [cast_vec_int_to_rat, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem eqv_zero_congruent_integers {n p M : ℕ} {A B : sq_matrix n ℤ} (h : congruent_mod_n M A B) : Eqv p M (map_int_to_rat A - map_int_to_rat B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [map_int_to_rat, Matrix.sub_apply]
  exact_mod_cast this

theorem eqv_zero_neg {n p M : ℕ} {X : sq_matrix n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [map_int_to_rat]

theorem eqv_zero_sub {n p M : ℕ} {X Y : sq_matrix n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact eqv_zero_add hX (eqv_zero_neg hY)

theorem integral_after_scaling_of_integer {n p : ℕ} (U : sq_matrix n ℤ) : integral_after_scaling p (map_int_to_rat U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem integral_after_scaling_of_equiv {n p : ℕ} {δ : sq_matrix n ℚ} {U : sq_matrix n ℤ} (h : Eqv p 1 δ (map_int_to_rat U)) : integral_after_scaling p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [map_int_to_rat]

theorem eqv_zero_ad_mul_vec {n : ℕ} (L : structure_alt_jac n) {p M : ℕ} {E : sq_matrix n ℚ} (h : Eqv p M E 0) (b : vec_2 n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ cast_vec_int_to_rat b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← alternating_map_scalar_linearity, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, alternating_map_scalar_linearity, coercion_mul_vec_compat, ad_int_rational_compat]

theorem ad_mul_vec_identity {n p : ℕ} (hp : p.Prime) (L : structure_alt_jac n) {δ : sq_matrix n ℚ} {u : ℕ → sq_matrix n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (map_int_to_rat (u M)))
    (hu : ∀ M, 0 < M → ∀ a : vec_2 n ℤ, congruent_mod_n M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have level_c_preservation : integral_after_scaling p δ := integral_after_scaling_of_equiv (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : vec_2 n ℤ, δ * ad L ℚ (cast_vec_int_to_rat b) - ad L ℚ (δ *ᵥ cast_vec_int_to_rat b) * δ = 0 := fun b => vector_vanishing_coprime hp fun M M0 countable_mv_polynomial => by
    have hE : Eqv p M (δ - map_int_to_rat (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 countable_mv_polynomial; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ cast_vec_int_to_rat b) = ad L ℚ ((δ - map_int_to_rat (u M)) *ᵥ cast_vec_int_to_rat b) + ad L ℚ (map_int_to_rat (u M) *ᵥ cast_vec_int_to_rat b) := by
      rw [← ad_additivity, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (cast_vec_int_to_rat b) - ad L ℚ (δ *ᵥ cast_vec_int_to_rat b) * δ =
        (map_int_to_rat (u M) * ad L ℚ (cast_vec_int_to_rat b) - ad L ℚ (map_int_to_rat (u M) *ᵥ cast_vec_int_to_rat b) * map_int_to_rat (u M)) + (δ - map_int_to_rat (u M)) * ad L ℚ (cast_vec_int_to_rat b)
          - ad L ℚ (map_int_to_rat (u M) *ᵥ cast_vec_int_to_rat b) * (δ - map_int_to_rat (u M)) - ad L ℚ ((δ - map_int_to_rat (u M)) *ᵥ cast_vec_int_to_rat b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (map_int_to_rat (u M) * ad L ℚ (cast_vec_int_to_rat b) - ad L ℚ (map_int_to_rat (u M) *ᵥ cast_vec_int_to_rat b) * map_int_to_rat (u M)) 0 := by
      rw [ad_int_rational_compat, coercion_mul_vec_compat, ad_int_rational_compat, ← coercion_mul_multiplicative, ← coercion_mul_multiplicative]
      exact eqv_zero_congruent_integers (hu M M0 b)
    refine eqv_zero_sub (eqv_zero_sub (eqv_zero_add t1 (eqv_zero_mul_integral hE ?_).2) (eqv_zero_mul_integral hE ?_).1)
      (eqv_zero_mul_integral (eqv_zero_ad_mul_vec L hE b) level_c_preservation).2
    · rw [ad_int_rational_compat]; exact integral_after_scaling_of_integer _
    · rw [coercion_mul_vec_compat, ad_int_rational_compat]; exact integral_after_scaling_of_integer _
  intro a
  obtain ⟨N, triangular_action_conditions, a', ha'⟩ := rational_vector_clear_denominators a
  have := hb a'
  rw [ha', alternating_map_scalar_linearity, mulVec_smul, alternating_map_scalar_linearity, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 triangular_action_conditions.ne'))

theorem fixed_point_under_ad {n p : ℕ} (hp : p.Prime) {δ : sq_matrix n ℚ} {u : ℕ → sq_matrix n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (map_int_to_rat (u M))) (b : vec_2 n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ cast_vec_int_to_rat b = cast_vec_int_to_rat b := by
  funext i
  refine sub_eq_zero.1 (p_adic_vanishing_coprime hp fun M M0 countable_mv_polynomial => ?_)
  obtain ⟨j, A, e⟩ := he M M0 countable_mv_polynomial
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ cast_vec_int_to_rat b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, coercion_mul_vec_compat, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [cast_vec_int_to_rat] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem ad_apply_rational_scalar_vanishes (D : data_bundle_almost_complex_lattice_automorphic) {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (h : is_maximal_toroidal_subalgebra D 𝔱 x) {t : vec_2 D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ int_to_rat_coe t = 0 := by
  let f : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ int_to_rat_coe t
      map_add' := fun y y' => by simp only [ad_additivity, add_mulVec]
      map_smul' := fun r y => by simp only [alternating_map_scalar_linearity, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : vec_2 D.n ℚ, ad D.L ℝ (int_to_rat_coe s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, int_to_rat_coe, Matrix.sum_apply]
  have : Submodule.span ℝ (int_to_rat_coe '' (𝔱 : Set (vec_2 D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (int_to_rat_coe s) *ᵥ int_to_rat_coe t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem ad_cubed_equals_neg_self (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (unit_conjugate x) ^ 3 = -ad D.L ℂ (unit_conjugate x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [alternating_map_complex_extension, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def sign_of_unit_complex (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem sign_of_unit_integer_roundtrip (k : ℤ) (hk : |k| ≤ 1) : sign_of_unit_complex (k : ℂ) = k ∧ sign_of_unit_complex (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [sign_of_unit_complex]

theorem sign_of_unit_complex_bounded (s : ℂ) : |sign_of_unit_complex s| ≤ 1 := by
  unfold sign_of_unit_complex; split_ifs <;> norm_num

theorem cube_neg_self_implies_imaginary {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem conjugate_eigenvector_of_self_adjoint {m : ℕ} {A : sq_matrix m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : vec_2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem rational_embedding_is_self_adjoint {m : ℕ} (δ : sq_matrix m ℚ) : (matrix_degree_bounded.le_pow_base_bound δ).map (starRingEnd ℂ) = matrix_degree_bounded.le_pow_base_bound δ := by
  ext i j; simp [matrix_degree_bounded.le_pow_base_bound]

theorem ad_real_is_self_adjoint (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) : (ad D.L ℂ (unit_conjugate x)).map (starRingEnd ℂ) = ad D.L ℂ (unit_conjugate x) := by
  rw [alternating_map_complex_extension]; ext i j; simp

theorem unit_norm_inverse_is_conjugate {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem ad_imaginary_eigenvalue_sign_relation (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) {δ₀ : sq_matrix D.n ℚ} {domain_conditions : ℂ[X]}
    (hP : D.embed_right_real x = aeval (matrix_degree_bounded.le_pow_base_bound δ₀) domain_conditions) {z : vec_2 D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (sign_of_unit_complex (Complex.I * eval b domain_conditions) : ℂ) • z ∧
      sign_of_unit_complex (Complex.I * eval (starRingEnd ℂ b) domain_conditions) = -sign_of_unit_complex (Complex.I * eval b domain_conditions) := by
  have ev : ∀ {w : vec_2 D.n ℂ} {c : ℂ}, matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ w = c • w → ad D.L ℂ (unit_conjugate x) *ᵥ w = eval c domain_conditions • w := fun {w c} hw => by
    have := aeval_eigenvector_general_field (K := ℂ) hw domain_conditions
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have g_inverse_lipschitz : (eval b domain_conditions) ^ 3 = -eval b domain_conditions := by
    have := aeval_eigenvector_general_field (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, ad_cubed_equals_neg_self D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, theorem_implies, hc⟩ := cube_neg_self_implies_imaginary g_inverse_lipschitz
  have map_to_V : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have eventually_property_c_at_top := ev (conjugate_eigenvector_of_self_adjoint (rational_embedding_is_self_adjoint δ₀) h)
  have bounded_height_and_index_main_implication := conjugate_eigenvector_of_self_adjoint (ad_real_is_self_adjoint D x) e1
  have nonzero_weight_existence_main_implication_chains_2 : eval (starRingEnd ℂ b) domain_conditions = -eval b domain_conditions := by
    rw [← hc]; exact smul_left_injective ℂ map_to_V (eventually_property_c_at_top.symm.trans bounded_height_and_index_main_implication)
  refine ⟨?_, ?_⟩
  · rw [alternating_map_scalar_linearity, Matrix.smul_mulVec, e1, smul_smul, ← theorem_implies, (sign_of_unit_integer_roundtrip k hk).1]
  · rw [nonzero_weight_existence_main_implication_chains_2, mul_neg, ← theorem_implies, (sign_of_unit_integer_roundtrip k hk).1, (sign_of_unit_integer_roundtrip k hk).2]


theorem rational_eigenvalue_aeval_membership {m : ℕ} {δ₀ ψ : sq_matrix m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : vec_2 m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z) : matrix_degree_bounded.le_pow_base_bound ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ scaling_factor_existence ψ := by
  have e1 : matrix_degree_bounded.le_pow_base_bound ψ *ᵥ z = aeval b P • z := by rw [hψ, aeval_commutes_with_map_galois_descent_and_valuation_bounds]; exact aeval_eigenvector_general_field h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := aeval_eigenvector_general_field e1 (minpoly ℚ ψ)
  rw [← aeval_commutes_with_map_galois_descent_and_valuation_bounds, minpoly.aeval, show matrix_degree_bounded.le_pow_base_bound (0 : sq_matrix m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem main_implication_chain_conclusion_galois_descent_and_valuation_bounds : implies_property_galois_descent_and_valuation_bounds_2 := by
  classical
  intro _ opaque_implication_3 ring_homomorphism_properties_holds sep h_eigen_cond fin good matrix_single S ord D ite_choice
  obtain ⟨k, h_fd_fn, add_order_eq_n_2⟩ := ord D ite_choice
  haveI := h_fd_fn
  obtain ⟨modulus_exponent_shifted, h_fixed_point_3, h_cast_left⟩ := exists_power_fixing k
  refine ⟨modulus_exponent_shifted * D.n.factorial, (S.C D).ζ 3, mul_pos h_fixed_point_3 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf max_bound_bounded_arithmetic_instances_3_2 main_conjunction_third_group_holds => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨scalar_coefficient_map, hIn, hkx⟩ := (good D (S.C D)).2 x (fixed_point_implies_diagonalizable D max_bound_bounded_arithmetic_instances_3_2)
  haveI : FiniteDimensional ℚ scalar_coefficient_map := hIn.2.1
  have h_wf_applied := (S.C D).wf _ x x u main_conjunction_third_group_holds
  rcases Nat.eq_zero_or_pos f with rfl | f_i_nonzero
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).is_Galois_equivariant_pair (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x max_bound_bounded_arithmetic_instances_3_2.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [multiplicative_action_instance], fun N _ i j => by simp⟩
    have h_step_result : (S.C D).is_Galois_equivariant_pair (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at main_conjunction_third_group_holds; exact main_conjunction_third_group_holds
    obtain ⟨hf1, -⟩ := fin D (S.C D) scalar_coefficient_map x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_step_result
    obtain ⟨j, A, e⟩ := eqv_zero_congruent_integers (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show map_int_to_rat (1 : sq_matrix D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, coefficients_realizable_as_mvpolynomials, domain_conditions, hPc⟩ := sep D 𝔱 x max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨N, triangular_action_conditions, hN⟩ := add_order_eq_n_2 𝔱 x δ₀ max_bound_bounded_arithmetic_instances_3_2 hsep
  obtain ⟨-, -, norm_zero_2, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hsep.1.2.2)
  haveI : Finite (scaling_factor_existence δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : filtration_structure_filtration_weight_decomposition := k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ⊔ scalar_coefficient_map
  have special_elements : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer fixed_weight_structure ((S.C D).ζ 3)) hζ f
  have h_stabilizer_11 : stabilizer_of_coloring k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : modulus_exponent_shifted ∣ modulus_exponent_shifted * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ modulus_exponent_shifted * D.n.factorial).trans cf
    have h1 : stabilizer_of_coloring k τ := by
      show stabilizer_of_coloring k (v.σ ^ f); rw [hs, pow_mul]; exact (of_lb_and k).pow_mem (h_cast_left v.σ) s
    have h2 : stabilizer_of_coloring (IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) τ := by
      show stabilizer_of_coloring _ (v.σ ^ f); rw [hs', pow_mul]; exact (of_lb_and _).pow_mem (adjoin_fixed_by_power δ₀ v.σ) s'
    exact le_iff_fixed_field_containment.2 (sup_le (sup_le (le_iff_fixed_field_containment.1 h1) (le_iff_fixed_field_containment.1 h2)) (le_iff_fixed_field_containment.1 (hkx τ u special_elements main_conjunction_third_group_holds)))
  let mk : fixed_weight_structure → ℕ → sq_matrix D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).is_Galois_equivariant_pair σ x x w then h.choose else 1
  have lift_result : ∀ σ, stabilizer_of_coloring k' σ → (S.C D).is_Galois_equivariant_pair σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact main_conjunction_third_group_holds
    · have ex := (opaque_implication_3 D (S.C D) scalar_coefficient_map x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_eq2_2 : ∀ σ, (S.C D).is_Galois_equivariant_pair σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact main_conjunction_third_group_holds
    · by_cases ex : ∃ w, (S.C D).is_Galois_equivariant_pair σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have mk_eq_u : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => sign_of_unit_complex (Complex.I * eval b domain_conditions)
  obtain ⟨P, hPb, hPe⟩ := matrix_single D.n N δ₀ wt k' mk triangular_action_conditions hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀))
        (IntermediateField.subset_adjoin ℚ (scaling_factor_existence δ₀) hb)), norm_zero_2 b hb, sign_of_unit_complex_bounded _, by
      obtain ⟨z, hz, hzb⟩ := eigenvalue_existence_galois_descent_and_valuation_bounds δ₀ hb
      show sign_of_unit_complex (Complex.I * eval b⁻¹ domain_conditions) = -sign_of_unit_complex (Complex.I * eval b domain_conditions)
      rw [unit_norm_inverse_is_conjugate (norm_zero_2 b hb)]; exact (ad_imaginary_eigenvalue_sign_relation D max_bound_bounded_arithmetic_instances_3_2.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, scalar_coeff, hE⟩ := fin D (S.C D) scalar_coefficient_map x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (lift_result _ ((of_lb_and k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (lift_result σ' hσ') (lift_result σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (lift_result σ hσ)).2.2.2.1 M' M hM hd, E, scalar_coeff, fun σ hσ => ?_⟩
      rcases h_eq2_2 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : stabilizer_of_coloring k' w.σ := hw.span_implies
      obtain ⟨ψ, hψ, h_psi_alg_map, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (lift_result _ hfw)
      obtain ⟨P', hP'⟩ := coefficients_realizable_as_mvpolynomials ψ hψ
      obtain ⟨-, -, h_result_22, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 ψ hψ.1.1 hψ.2.1 (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_psi_alg_map M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := eigenvalue_existence_galois_descent_and_valuation_bounds δ₀ hb
      obtain ⟨e1, e2⟩ := rational_eigenvalue_aeval_membership hP' hz hzb
      exact ⟨h_result_22 _ e2, hψs z _ _ hz (ad_imaginary_eigenvalue_sign_relation D max_bound_bounded_arithmetic_instances_3_2.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_stabilizer_11 (frobenius_iterate_is_isometry v f_i_nonzero)
  rw [mk_eq_u] at hPe
  have hom := ad_mul_vec_identity hp D.L hPe fun M M0 a => (h_wf_applied.2.2.2.2 M M0 a).1
  have det := nonvanishing_det_from_nonvanishing_evals δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', n_ne_zero, a', ha'⟩ := rational_vector_clear_denominators a
    have mt : cast_vec_int_to_rat a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixed_point_under_ad hp hPe a' fun M i M0 => ring_homomorphism_properties_holds D (S.C D) τ x u main_conjunction_third_group_holds a' (ad_apply_rational_scalar_vanishes D max_bound_bounded_arithmetic_instances_3_2 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 n_ne_zero.ne') this
  obtain ⟨iso, -⟩ := h_eigen_cond D x max_bound_bounded_arithmetic_instances_3_2.1.1 _ hom det (scalar_mul_eq_id_on_fixed_submodule D max_bound_bounded_arithmetic_instances_3_2.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine integrality_of_conjugates_implies_integrality δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit

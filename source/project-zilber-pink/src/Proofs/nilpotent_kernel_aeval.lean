import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.padic_exponential_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix Polynomial Filter Topology almost_complex_lattice_automorphic.L Module
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular

section
variable {n : ℕ}

theorem ker_dim_le_trailing_degree {K : Type} [Field K] (B : sq_matrix n K) :
    finrank K (LinearMap.ker (Matrix.toLin' B)) ≤ B.charpoly.natTrailingDegree := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  apply Submodule.finrank_mono
  intro x hx
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hx⟩

theorem nilpotent_index_two_implies_kernel_stability {K : Type} [Field K] (B : sq_matrix n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    ∀ (k : ℕ) (x : vec_2 n K), (Matrix.toLin' B ^ k) x = 0 → B *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply] at hx
    exact h x (by have := ih _ hx; simpa using this)

theorem ker_dim_eq_trailing_degree {K : Type} [Field K] (B : sq_matrix n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    B.charpoly.natTrailingDegree = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have e : Module.End.maxGenEigenspace (Matrix.toLin' B) 0 = LinearMap.ker (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zero_smul, sub_zero] at hk
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact nilpotent_index_two_implies_kernel_stability B h k x hk
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simpa using hx⟩
  rw [e]

theorem factor_out_X_from_integer_polynomial (f : ℤ[X]) (d : ℕ) (h0 : f.eval 0 = 0) (hd : 0 < d)
    (hs : (d : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ g : ℤ[X], f = X * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Polynomial.X_dvd_iff (f := f)).2 (by rwa [coeff_zero_eq_eval_zero])
  refine ⟨g, hg, fun g_at_base => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
  have e := congrArg (eval 0) huv
  rw [hg] at e
  simp [derivative_mul, ← coeff_zero_eq_eval_zero, g_at_base] at e
  omega

theorem aeval_factorization_and_projection {K : Type} [Field K] [CharZero K] (A : sq_matrix n K) (f g : ℤ[X]) (hfg : f = X * g)
    (g_at_base : g.coeff 0 ≠ 0) (hA : aeval A f = 0) :
    (∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) ∧ (∀ z, A *ᵥ (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = 0) ∧
      (∀ z, A *ᵥ z = 0 → (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = z) := by
  have e1 : A * aeval A g = 0 := by
    have := congrArg (aeval A) hfg
    simpa [hA] using this.symm
  have e2 : aeval A g * A = 0 := by
    have := congrArg (aeval A) (hfg.trans (mul_comm _ _))
    simpa [hA] using this.symm
  have c0 : ((g.coeff 0 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 g_at_base
  have g_inverse_lipschitz : ∀ z, A *ᵥ z = 0 → aeval A g *ᵥ z = ((g.coeff 0 : ℤ) : K) • z := by
    intro z hz
    have key : aeval A g = aeval A g.divX * A + algebraMap ℤ (sq_matrix n K) (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add g]
      simp
    rw [key]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul K, Matrix.smul_mulVec, one_mulVec]
  refine ⟨fun x hx => ?_, fun z => ?_, fun z hz => ?_⟩
  · have k := congrArg (· *ᵥ x) e2
    simp only [← mulVec_mulVec, zero_mulVec] at k
    rw [g_inverse_lipschitz _ hx] at k
    exact (smul_eq_zero.1 k).resolve_left c0
  · rw [mulVec_mulVec, Matrix.mul_smul, e1, smul_zero, zero_mulVec]
  · rw [Matrix.smul_mulVec, g_inverse_lipschitz z hz, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem aeval_on_kernel {K : Type} [Field K] (A : sq_matrix n K) (p : K[X]) (b : vec_2 n K) (hb : A *ᵥ b = 0) :
    aeval A p *ᵥ b = p.eval 0 • b := by
  have key : aeval A p = aeval A p.divX * A + algebraMap K (sq_matrix n K) (p.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  rw [key, coeff_zero_eq_eval_zero]
  simp only [add_mulVec, ← mulVec_mulVec, hb, mulVec_zero, zero_add]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

theorem ad_map_ring_hom_valuation_integrality_spectral {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : vec_2 n R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem aeval_commutes_with_algebra_map_valuation_integrality_spectral {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (B : sq_matrix n R) (p : R[X]) :
    aeval (B.map (algebraMap R S)) p = (aeval B p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId R S).mapMatrix (m := Fin n)) B p
  exact this

open almost_complex_lattice_automorphic.E.p_adic_complete_regular NormedSpace in
theorem local_invertibility_near_ad {l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {a : vec_2 n ℚ_[l]} (P : sq_matrix n ℚ_[l])
    (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (poly_q : ∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) (lie_adjoint_and_bilinear_forms : ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z) :
    ∀ᶠ t in 𝓝 a, ∃ (v v' : sq_matrix n ℚ_[l]) (w : vec_2 n ℚ_[l]), parabolic_automorphism_structure L v ∧ v * v' = 1 ∧ t = v *ᵥ (a + P *ᵥ w) := by
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ poly_q z)
    rw [← lie_adjoint_and_bilinear_forms z k, hz, k]
  obtain ⟨c1, f, f1, f2⟩ := exp_continuous_and_strict_fderiv (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← ad_antisymmetric_simultaneous_diagonalization_lie]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have matrix_right_inverse := Metric.tendsto_nhds.1 c1 1 one_pos
  have matrix_left_inverse := Metric.tendsto_nhds.1 ((ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (height_zero_real (l := l)) 2)
  filter_upwards [matrix_right_inverse, matrix_left_inverse] with v d1 d2
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  obtain ⟨v', e, -, -⟩ := unit_near_one_has_bounded_inverse d1
  exact ⟨_, v', v, exp_ad_mem_set (y := v) d2.le, e, rfl⟩

theorem charpoly_low_coeffs_vanish_nearby {l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} (A : sq_matrix n ℚ_[l]) (a0 : vec_2 n ℚ_[l]) (hA : A = ad L ℚ_[l] a0)
    (P : sq_matrix n ℚ_[l]) (at_5 : ∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) (poly_q : ∀ z, A *ᵥ P *ᵥ z = 0)
    (lie_adjoint_and_bilinear_forms : ∀ z, A *ᵥ z = 0 → P *ᵥ z = z) (m : ℕ) (commuting_subalgebra_def : m ≤ A.charpoly.natTrailingDegree)
    (h_ker_quotient_ring : ∀ w b, A *ᵥ b = 0 → ad L ℚ_[l] (a0 + P *ᵥ w) *ᵥ b = 0) :
    ∀ᶠ t in 𝓝 a0, ∀ k < m, (ad L ℚ_[l] t).charpoly.coeff k = 0 := by
  subst hA
  filter_upwards [local_invertibility_near_ad P at_5 poly_q lie_adjoint_and_bilinear_forms] with t ⟨v, v', w, boolean_component_weight, e, ht⟩ k hk
  have e_map_i_idempotent : (ad L ℚ_[l] t).charpoly = (ad L ℚ_[l] (a0 + P *ᵥ w)).charpoly := by
    rw [ht, boolean_component_weight.ad_linear_expansion e]
    have := Matrix.charpoly_units_conj (⟨v, v', e, mul_eq_one_comm.1 e⟩ : (sq_matrix n ℚ_[l])ˣ) (ad L ℚ_[l] (a0 + P *ᵥ w))
    rw [Units.val_mk, Matrix.inv_eq_right_inv e] at this
    exact this
  rw [e_map_i_idempotent]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  calc k < m := hk
    _ ≤ (ad L ℚ_[l] a0).charpoly.natTrailingDegree := commuting_subalgebra_def
    _ = finrank ℚ_[l] (LinearMap.ker (Matrix.toLin' (ad L ℚ_[l] a0))) := ker_dim_eq_trailing_degree _ at_5
    _ ≤ _ := Submodule.finrank_mono fun b hb => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb ⊢; exact h_ker_quotient_ring w b hb
    _ ≤ _ := ker_dim_le_trailing_degree _

theorem aeval_ad_from_integer_data {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {B : ℕ} {a : vec_2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d)
    (K : Type) [Field K] [CharZero K] : aeval (ad D.L K (fun i => (a i : K))) f = 0 := by
  have e : ad D.L K (fun i => (a i : K)) = (ad D.L ℤ a).map (algebraMap ℤ K) := by rw [ad_map_ring_hom_valuation_integrality_spectral]; simp
  rw [e, aeval_commutes_with_algebra_map_valuation_integrality_spectral, T.to_mvpolynomial.2.2.2.1]
  simp

theorem torus_rank_eq_trailing_degree {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {B : ℕ} {a : vec_2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d) :
    finrank ℚ 𝔱 = (ad D.L ℚ (cast_vec_int_to_rat a)).charpoly.natTrailingDegree := by
  obtain ⟨g, hfg, g_at_base⟩ := factor_out_X_from_integer_polynomial f d T.to_mvpolynomial.2.2.1 T.gcd_in_span_bound.1 T.gcd_in_span_bound.2.2
  obtain ⟨at_5, -, -⟩ := aeval_factorization_and_projection (ad D.L ℚ (cast_vec_int_to_rat a)) f g hfg g_at_base (aeval_ad_from_integer_data T ℚ)
  rw [ker_dim_eq_trailing_degree _ at_5]
  have e : 𝔱 = LinearMap.ker (Matrix.toLin' (ad D.L ℚ (cast_vec_int_to_rat a))) := by
    ext b
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (T.ker b).1
  exact congrArg (fun V : nat_le_mul_class D.n => finrank ℚ V) e

theorem charpoly_low_coeffs_vanish_2_adic {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {B : ℕ} {a : vec_2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d) :
    ∀ᶠ t in 𝓝 (fun i => (a i : ℚ_[2])), ∀ k < finrank ℚ 𝔱, (ad D.L ℚ_[2] t).charpoly.coeff k = 0 := by
  obtain ⟨g, hfg, g_at_base⟩ := factor_out_X_from_integer_polynomial f d T.to_mvpolynomial.2.2.1 T.gcd_in_span_bound.1 T.gcd_in_span_bound.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = ad D.L ℚ_[2] (fun i => (a i : ℚ_[2])) := ⟨_, rfl⟩
  obtain ⟨integral_closure_with_rationals, h_product_pos_2⟩ : ∃ integral_closure_with_rationals, integral_closure_with_rationals = ad D.L ℚ (cast_vec_int_to_rat a) := ⟨_, rfl⟩
  obtain ⟨at_5, poly_q, lie_adjoint_and_bilinear_forms⟩ := aeval_factorization_and_projection A f g hfg g_at_base (hA ▸ aeval_ad_from_integer_data T ℚ_[2])
  obtain ⟨-, h_factorization_14, -⟩ := aeval_factorization_and_projection integral_closure_with_rationals f g hfg g_at_base (h_product_pos_2 ▸ aeval_ad_from_integer_data T ℚ)
  have h_aeval_eq_11 : A = integral_closure_with_rationals.map (algebraMap ℚ ℚ_[2]) := by rw [hA, h_product_pos_2, ad_map_ring_hom_valuation_integrality_spectral]; simp [cast_vec_int_to_rat]
  have commuting_subalgebra_def : finrank ℚ 𝔱 ≤ A.charpoly.natTrailingDegree := by
    rw [torus_rank_eq_trailing_degree T, ← h_product_pos_2, h_aeval_eq_11, Matrix.charpoly_map]
    exact le_natTrailingDegree ((Matrix.charpoly_monic _).map _).ne_zero fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  have log_height_rational_bound : ∀ k : vec_2 D.n ℚ, integral_closure_with_rationals *ᵥ k = 0 → ∀ b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) *ᵥ b = 0 := by
    intro k hk b hb
    have hmem := (T.ker k).2 ((T.ker k).1.2 (h_product_pos_2 ▸ hk))
    rw [← h_product_pos_2] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, h_pos_log_nonneg⟩ := hmem
    have hp : aeval integral_closure_with_rationals p = ad D.L ℚ k := h_pos_log_nonneg
    by_cases kappa_injective : k = 0
    · subst kappa_injective; simp [ad]
    have h1 : p.eval 0 • k = 0 := by rw [← aeval_on_kernel integral_closure_with_rationals p k hk]; exact (congrArg (· *ᵥ k) hp).trans (ad_self_zero k)
    have hp0 : p.eval 0 = 0 := (smul_eq_zero.1 h1).resolve_right kappa_injective
    have h2 : ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) = aeval A (p.map (algebraMap ℚ ℚ_[2])) := by
      rw [← ad_map_ring_hom_valuation_integrality_spectral, ← hp, aeval_map_algebraMap, h_aeval_eq_11, aeval_commutes_with_algebra_map_valuation_integrality_spectral]
    rw [h2, aeval_on_kernel A _ b hb, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hp0, map_zero, zero_smul]
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : sq_matrix D.n ℚ, PQ = (((g.coeff 0 : ℤ) : ℚ))⁻¹ • aeval integral_closure_with_rationals g := ⟨_, rfl⟩
  have hP : ((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g = PQ.map (algebraMap ℚ ℚ_[2]) := by
    have hM : aeval A g = (aeval integral_closure_with_rationals g).map (algebraMap ℚ ℚ_[2]) := by
      rw [← aeval_map_algebraMap ℚ, h_aeval_eq_11, aeval_commutes_with_algebra_map_valuation_integrality_spectral, aeval_map_algebraMap]
    ext i j
    simp [hPQ, hM]
  have h_ker_quotient_ring : ∀ w b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + (((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g) *ᵥ w) *ᵥ b = 0 := by
    intro w b hb
    rw [ad_eq_linear_map, map_add, add_mulVec, ← ad_eq_linear_map, ← hA, hb, zero_add, hP]
    let Ψ : vec_2 D.n ℚ_[2] →ₗ[ℚ_[2]] vec_2 D.n ℚ_[2] :=
      { toFun := fun v => ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[2] v *ᵥ b
        map_add' := fun x y => by simp [map_add, add_mulVec]
        map_smul' := fun r x => by simp [map_smul, smul_mulVec] }
    have hr : LinearMap.range (PQ.map (algebraMap ℚ ℚ_[2])).mulVecLin ≤ LinearMap.ker Ψ := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : integral_closure_with_rationals *ᵥ (fun i => PQ i j) = 0 := by
        have := h_factorization_14 (Pi.single j 1)
        rw [← hPQ, mulVec_single_one] at this
        exact this
      have := log_height_rational_bound _ hj b hb
      exact this
    exact hr ⟨w, rfl⟩
  exact charpoly_low_coeffs_vanish_nearby A _ hA _ at_5 poly_q lie_adjoint_and_bilinear_forms _ commuting_subalgebra_def h_ker_quotient_ring

theorem torus_rank_minimality {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 hecke_witness : nat_le_mul_class D.n} {B B' : ℕ} {a a' : vec_2 D.n ℤ} {f f' : ℤ[X]} {d d' : ℕ}
    (T : kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d) (T' : kernel_structure_data_valuation_integrality_spectral D hecke_witness B' a' f' d') : finrank ℚ 𝔱 ≤ finrank ℚ hecke_witness := by
  rw [torus_rank_eq_trailing_degree T']
  obtain ⟨u, hu⟩ : ∃ u : vec_2 D.n ℚ, u = cast_vec_int_to_rat a' - cast_vec_int_to_rat a := ⟨_, rfl⟩
  have hc : Tendsto (fun j : ℕ => (fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i)))
      atTop (𝓝 (fun i => (a i : ℚ_[2]))) := by
    have h0 := almost_complex_lattice_automorphic.E.p_adic_complete_regular.l_pow_tendsto_zero (l := 2)
    have hcont : Continuous fun s : ℚ_[2] => (fun i => (a i : ℚ_[2])) + s • (fun i => algebraMap ℚ ℚ_[2] (u i)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def] using h1
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := eventually_atTop.1 (hc.eventually (charpoly_low_coeffs_vanish_2_adic T))
  refine le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin D.n) (Fin D.n) ℚ[X],
      M = (ad D.L ℚ (cast_vec_int_to_rat a)).map C + (X : ℚ[X]) • (ad D.L ℚ u).map C := ⟨_, rfl⟩
  have hQ : ∀ s : ℚ, (M.charpoly.coeff k).eval s = (ad D.L ℚ (cast_vec_int_to_rat a + s • u)).charpoly.coeff k := by
    intro s
    have e1 : (M.charpoly.coeff k).eval s = (M.charpoly.map (evalRingHom s)).coeff k := by
      rw [coeff_map, coe_evalRingHom]
    have e2 : M.map (evalRingHom s) = ad D.L ℚ (cast_vec_int_to_rat a + s • u) := by
      rw [ad_eq_linear_map, map_add, map_smul, ← ad_eq_linear_map, ← ad_eq_linear_map, hM]
      ext i j
      (simp; ring)
    rw [e1, ← Matrix.charpoly_map, e2]
  have bounded_integral_power_and_root : ∀ j ≥ J, (M.charpoly.coeff k).eval ((2 : ℚ) ^ j) = 0 := by
    intro j hj
    rw [hQ]
    have h := left_kernel_of_one_minus_eps j hj k hk
    have g_inverse_lipschitz : ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i))) =
        (ad D.L ℚ (cast_vec_int_to_rat a + (2 : ℚ) ^ j • u)).map (algebraMap ℚ ℚ_[2]) := by
      rw [ad_map_ring_hom_valuation_integrality_spectral]
      congr 1
    rw [g_inverse_lipschitz, Matrix.charpoly_map, coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℚ_[2]).injective).1 h
  have hinf : Set.Infinite {x | IsRoot (M.charpoly.coeff k) x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun j : ℕ => (2 : ℚ) ^ (j + J)) ?_)
    · rintro _ ⟨j, rfl⟩
      exact bounded_integral_power_and_root _ (Nat.le_add_left J j)
    · intro x y hxy
      have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hxy
      omega
  have h1 := hQ 1
  rw [eq_zero_of_infinite_isRoot _ hinf, eval_zero, one_smul, hu, add_sub_cancel] at h1
  exact h1.symm

theorem kernel_rank_uniqueness_base_case : kernel_rank_uniqueness := fun _ _ _ _ _ _ _ _ _ _ _ T T' => le_antisymm (torus_rank_minimality T T') (torus_rank_minimality T' T)

end
end almost_complex_lattice_automorphic.valuation_integrality_spectral

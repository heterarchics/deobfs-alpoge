import Proofs.matrix_congruence_mod_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing Polynomial
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {ν μ : Fin l → ℤ}
@[to_additive periodic_rewrite]
theorem shift {M : Type} [CommMonoid M] {e : ℕ} (f : ℕ → M) (h : f e = f 0) :
    ∏ i ∈ Finset.range e, f (i + 1) = ∏ i ∈ Finset.range e, f i := by
  cases e with
  | zero => rfl
  | succ e => rw [Finset.prod_range_succ, h, Finset.prod_range_succ']
theorem hensel_lift_nilpotent {R σ : Type} [CommRing R] [Fintype σ] (S : Subring R) (x : σ → R) (a : ∀ j, ∑ i, x i ^ (j + 1) ∈ S)
    (b : ∀ N : ℕ, 0 < N → N ≤ Fintype.card σ → ∀ y : R, N * y ∈ S → y ∈ S) (j) : (∏ i, (X - C (x i))).coeff j ∈ S := by
  classical
  have k : ∀ N ≤ Fintype.card σ, MvPolynomial.aeval x (MvPolynomial.esymm σ ℤ N) ∈ S := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h
    obtain rfl | z := N.eq_zero_or_pos
    · simp
    have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ ℤ N)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum, MvPolynomial.aeval_X] at this
    refine b N z h _ (this ▸ mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun c m => ?_))
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 m
    replace c1 := Finset.HasAntidiagonal.mem_antidiagonal.1 c1
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ c2 (by omega))) ?_
    rw [show c.2 = c.2 - 1 + 1 by omega]
    exact a _
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (coeff _ j) 0]
    exact zero_mem S
  rw [show ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun r => X - C r).prod by rw [Multiset.map_map]; rfl]
  rcases le_or_gt j (Finset.univ.val.map x).card with h | h
  · rw [Multiset.prod_X_sub_C_coeff _ h, ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℤ]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (k _ (by simp))
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]
    exact zero_mem S
section
variable {R : Type} [CommRing R] {A : Subring R}
theorem weight_diagonal_commutation {g : sq_matrix n R} {w} (h : spanning_communicator_condition H w g) {f f' : (Fin l → ℤ) → R} (e : ∀ v, f' (w v) = f v) :
    g * diagonal (fun a => f (H.wt a)) = diagonal (fun a => f' (H.wt a)) * g := Matrix.ext fun a b => by
  rw [mul_diagonal, diagonal_mul]
  by_cases k : H.wt a = w (H.wt b)
  · rw [k, e, mul_comm]
  · rw [h a b k, zero_mul, mul_zero]
theorem group_element_decomposition_special_vectors_and_weights {g : sq_matrix n R} (h : g ∈ G H Λ A) : ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t :=
  differential_order.induction_on_G (P := fun g => ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t)
    (fun u a => ⟨1, one_mem _, _, mem_torus_iff_diagonal.2 ⟨u, a, rfl⟩, (one_mul _).symm⟩)
    (fun _ a b _ d => ⟨_, differential_order.root_elem_in_unipotent a b d, 1, one_mem _, (mul_one _).symm⟩) (by
      rintro _ _ ⟨e, a, t, b, rfl⟩ ⟨e', a', t', b', rfl⟩
      obtain ⟨y, c, d⟩ := T_conjugates_U b a'
      exact ⟨_, mul_mem a c, _, mul_mem b b', by rw [mul_assoc, ← mul_assoc t, d, mul_assoc, mul_assoc]⟩) h
theorem w_is_grade_zero (γ : hypothesis_structure_nonzero_weights H R[X]) {g : sq_matrix n R[X]} (h : g ∈ G H Λ ⊤) (b : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {v : R}
    (k : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → X - C v ∣ g i j) (i j) : (X - C v) ^ (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat ∣ g i j := by
  obtain ⟨g', -, e⟩ := G_has_inverses γ h
  have d1 : ∀ M N : sq_matrix n R[X], (M * N).map derivative = M.map derivative * N + M * N.map derivative := fun M N =>
    Matrix.ext fun a b => by simp only [map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, derivative_mul, Finset.sum_add_distrib]
  have d2 : ∀ y : vec_2 n R[X], (ad H.L R[X] y).map derivative = ad H.L R[X] fun i => derivative (y i) := fun y =>
    Matrix.ext fun a b => by simp [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, derivative_sum]
  obtain ⟨y, hy⟩ := γ.ad_surjective (δ := g.map derivative * g') fun s => by
    have := congrArg (fun M => M.map derivative * g') (group_elements_satisfy_homogeneous_degree_bound γ h (g' *ᵥ Pi.single s 1))
    have f := (d1 g g').symm.trans (congrArg (fun M => M.map derivative) e)
    simp only [d1, d2, mulVec_mulVec, e, one_mulVec] at this
    rw [show (fun i => derivative ((g' *ᵥ Pi.single s 1) i)) = g'.map derivative *ᵥ Pi.single s 1 from by
        rw [mulVec_single_one, mulVec_single_one]; rfl,
      show (fun i => derivative ((Pi.single s 1 : vec_2 n R[X]) i)) = 0 from funext fun i => by by_cases z : i = s <;> simp [z],
      ad_zero_simultaneous_diagonalization_lie, zero_mul, zero_add, group_elements_satisfy_homogeneous_degree_bound γ h, add_mul, mul_assoc, mul_assoc, mul_assoc, e, mul_one, ← (group_elements_satisfy_homogeneous_degree_bound γ h).action_preserves_membership e, mulVec_mulVec,
      eq_neg_of_add_eq_zero_right (f.trans (Matrix.ext fun a b => by by_cases z : a = b <;> simp [z])), neg_mulVec,
      ad_negation_simultaneous_diagonalization_lie] at this
    rw [← this, mul_assoc]
    abel
  have bound_iterated := abs_le.1 (b i)
  have k_leq_R_bound := abs_le.1 (b j)
  obtain z | z | z : (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat = 0 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 2 := by omega
  · rw [z, pow_zero]; exact one_dvd _
  · rw [z]; exact (pow_one _).dvd.trans (k i j (by omega))
  have : X - C v ∣ g.map derivative i j := by
    rw [← mul_one (g.map _), ← mul_eq_one_comm.1 e, ← mul_assoc, hy, Matrix.mul_apply]
    refine Finset.dvd_sum fun s _ => (lt_or_ge (H.wt s ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)).elim (fun f => (k s j f).mul_left _) fun f => ?_
    rw [ad_vanishing_in_weight_support (S := Set.range H.wt) (fun i f => (f ⟨i, rfl⟩).elim) i s (fun ⟨c, q⟩ => by
      have := abs_le.1 (b c)
      rw [q, sub_dotProduct] at this
      omega), zero_mul]
    exact dvd_zero _
  obtain ⟨q, f⟩ := k i j (by omega)
  rw [map_apply, f, derivative_mul, derivative_X_sub_C, one_mul, dvd_add_left (dvd_mul_right _ _)] at this
  rw [z, f]
  exact (sq _).dvd.trans (mul_dvd_mul_left _ this)
def matrix_conjugate {ϱ bound_3 : sq_matrix n R} (e : ϱ * bound_3 = 1) : (Fin n → R) →+* sq_matrix n R where
  toFun d := ϱ * diagonal d * bound_3
  map_one' := (congrArg (· * bound_3) (mul_one ϱ)).trans e
  map_mul' a b := by
    have : ϱ * diagonal a * bound_3 * (ϱ * diagonal b * bound_3) = ϱ * (diagonal a * diagonal b) * bound_3 := by
      simp only [mul_assoc, ← mul_assoc bound_3 ϱ, mul_eq_one_comm.1 e, one_mul]
    rw [this, diagonal_mul_diagonal]
    rfl
  map_zero' := by rw [diagonal_zero', mul_zero, zero_mul]
  map_add' a b := by rw [← add_mul, ← mul_add, diagonal_add]; rfl
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : bounded_degree_condition_witness_weighted_valuation p ε K F)
theorem distance_bound_for_approximants_probabilistic_independence_bounds {N : ℕ} (h : N.Coprime p) : IsUnit (N : E.W.toSubring) := by
  obtain ⟨a, b, e⟩ : IsCoprime (N : E.W.toSubring) p := h.cast
  refine (isUnit_or_isUnit_of_add_one e).elim isUnit_of_mul_isUnit_right fun u => absurd (isUnit_of_mul_isUnit_right u)
    ((residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.1 _).2 ?_)
  rw [show ((p : E.W.toSubring) : K) = E.ϖ.1 from E.laurent_quotient_is_power_series.2.2.1.symm, Units.inv_mul]
  exact one_mem _
abbrev ring_homomorphism_composition_special_vectors_and_weights : E.W →+* F := E.ι.comp E.W.subtype
theorem tau_fixed_element_in_range {a : F} {r : ℤ} (h : E.τ a = a) (k : a * (E.v ^ r).1 ∈ E.O) (b : r < ε) : a ∈ (ring_homomorphism_composition_special_vectors_and_weights E).range := by
  obtain ⟨a, rfl⟩ := (E.p_adic_main_theorem.2.2.2.2.2.2.1 a).1 h
  exact ⟨⟨a, membership_in_W_from_valuation E k b⟩, rfl⟩
theorem bounded_of_succ {M : sq_matrix n F} (h : M.map E.τ = M) : ∃ g : sq_matrix n K, g.map E.ι = M := by
  choose g hg using fun i j => (E.p_adic_main_theorem.2.2.2.2.2.2.1 _).1 (matrix_eq_entrywise h i j)
  exact ⟨of g, Matrix.ext hg⟩
def twist_unit (i : ℕ) : Fˣ := E.ζ ^ i * E.v
theorem twist_unit_zero_eq_v : twist_unit E 0 = E.v := by simp [twist_unit]
theorem twist_unit_eps_periodic : twist_unit E ε = twist_unit E 0 := by simp [twist_unit, E.p_adic_main_theorem.2.2.2.2.2.1]
theorem tau_maps_twist_unit (i) : E.τ (twist_unit E i) = twist_unit E (i + 1) := by simp [twist_unit, E.p_adic_main_theorem.2.2.1, E.p_adic_main_theorem.2.2.2.1, pow_succ, mul_assoc]
theorem zeta_is_unit_special_vectors_and_weights : E.ζ ∈ E.O.toSubring.toSubmonoid.units := by
  obtain ⟨r, u, a, e⟩ := (monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).fac E.ζ
  have h := E.p_adic_main_theorem.2.2.2.2.2.1
  rw [e, mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_eq_one_iff_eq_inv] at h
  have h1 := ((monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).pow (r * ε)).1 (by rw [h]; exact (pow_mem a ε).2)
  have h2 := ((monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).pow (-(r * ε))).1 (by rw [_root_.zpow_neg, h, inv_inv]; exact (pow_mem a ε).1)
  rwa [e, (mul_eq_zero.1 (show r * ε = 0 by omega)).resolve_right (origin_point E).ne', zpow_zero, one_mul]
theorem algebraic_fixed_point : IsPrimitiveRoot E.ζ.1 ε := ⟨by rw [← Units.val_pow_eq_pow_val, E.p_adic_main_theorem.2.2.2.2.2.1, Units.val_one],
  fun i h => E.p_adic_main_theorem.2.2.2.2.2.2.2 i (by simp [h])⟩
theorem x_eps_minus_p_factors : X ^ ε - C (p : F) = ∏ i ∈ Finset.range ε, (X - C (twist_unit E i).1) := by
  simpa only [twist_unit, Units.val_mul, Units.val_pow_eq_pow_val] using X_pow_sub_C_eq_prod (algebraic_fixed_point E) E.laurent_quotient_is_power_series.2.2.2.2.2 E.laurent_quotient_is_power_series.2.2.2.1
theorem divisibility_implies_power_divides_eval {P : E.W[X]} {j : ℕ} (h : (X - C E.v.1) ^ j ∣ P.map (ring_homomorphism_composition_special_vectors_and_weights E)) : (p : E.W) ^ j ∣ P.eval 0 := by
  have k : ∀ i, (X - C (twist_unit E i).1) ^ j ∣ P.map (ring_homomorphism_composition_special_vectors_and_weights E) := fun i => by
    induction i with
    | zero => rwa [twist_unit_zero_eq_v]
    | succ i ih =>
      have := Polynomial.map_dvd (E.τ : F →+* F) ih
      rwa [Polynomial.map_map, show (E.τ : F →+* F).comp (ring_homomorphism_composition_special_vectors_and_weights E) = ring_homomorphism_composition_special_vectors_and_weights E from RingHom.ext fun a =>
        (E.p_adic_main_theorem.2.2.2.2.2.2.1 _).2 ⟨a.1, rfl⟩, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, tau_maps_twist_unit] at this
  have := Finset.prod_dvd_of_coprime (t := Finset.range ε) (fun a b c d f => (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 fun z => f ((algebraic_fixed_point E).pow_inj (Finset.mem_range.1 b) (Finset.mem_range.1 d) (by
      simpa [twist_unit] using z))).isUnit).pow) fun i _ => k i
  rw [Finset.prod_pow, ← x_eps_minus_p_factors, show (X ^ ε - C (p : F)) ^ j = ((X ^ ε - C (p : E.W)) ^ j).map (ring_homomorphism_composition_special_vectors_and_weights E) by simp,
    map_dvd_map _ (fun _ _ h => Subtype.ext (E.ι.injective h)) ((monic_X_pow_sub_C _ E.laurent_quotient_is_power_series.2.2.2.2.2.ne').pow j)] at this
  replace this := eval_dvd (x := 0) this
  rw [eval_pow, eval_sub, eval_pow, eval_X, eval_C, zero_pow E.laurent_quotient_is_power_series.2.2.2.2.2.ne', zero_sub] at this
  exact (pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) j).trans this
def trace_norm_weight (m : ℕ → Fin l → ℤ) (s : Fin l) : Fˣ := ∏ i ∈ Finset.range ε, (-twist_unit E i) ^ m i s
theorem of_product_formula (m : ℕ → Fin l → ℤ) (v) : prod_pow_units (trace_norm_weight E m) v = ∏ i ∈ Finset.range ε, (-twist_unit E i) ^ (v ⬝ᵥ m i) := by
  simp only [← prod_pow_const_eq_dot, prod_pow_units, trace_norm_weight, ← Finset.prod_zpow]
  exact Finset.prod_comm
variable {k ϱ bound_3 : sq_matrix n F} {w : integer_vector_equiv l} {m : ℕ → Fin l → ℤ} (e : ϱ * bound_3 = 1) (hw : spanning_communicator_condition H w (bound_3 * ϱ.map E.τ))
include hw
theorem tau_invariant {f : (Fin l → ℤ) → F} (h : ∀ v, f (w v) = E.τ (f v)) :
    (matrix_conjugate e fun a => f (H.wt a)).map E.τ = matrix_conjugate e fun a => f (H.wt a) := by
  show (ϱ * _ * bound_3).map _ = ϱ * _ * bound_3
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (ϱ.map _), ← e, mul_assoc ϱ, mul_assoc ϱ,
    weight_diagonal_commutation hw h, mul_assoc, mul_assoc, mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), mul_one,
    mul_assoc]
variable (γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_kernel_cond : ϱ = H.nat_poly_bound_growth_bound_predicates ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (double_poly_map : m ε = m 0)
include γ hν hk h_kernel_cond m1 double_poly_map
theorem intertwining_smul (j : ℕ) : (matrix_conjugate e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (twist_unit E i).1 ^ (j + 1)) ∈ matrix_subring_image (ring_homomorphism_composition_special_vectors_and_weights E).range := by
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have f := tau_invariant E e hw (f := fun v => ∑ i ∈ Finset.range ε, (v ⬝ᵥ m i : ℤ) * (twist_unit E i).1 ^ (j + 1)) fun v => by
    rw [← periodic_rewrite (fun i => (w v ⬝ᵥ m i : ℤ) * (twist_unit E i).1 ^ (j + 1)) (by rw [double_poly_map, twist_unit_eps_periodic])]
    simp only [map_sum, map_mul, map_pow, map_intCast, tau_maps_twist_unit, m1]
  have integer_matrix_one : E.ζ.1 ∈ E.O.toSubring := (zeta_is_unit_special_vectors_and_weights E).1
  obtain ⟨y, hy⟩ := (isomorphism_property_O E γ).d.tohypothesis_structure_nonzero_weights.ad_surjective (ad_commutes_with_diag fun s => ∑ i ∈ Finset.range ε,
    (m i s : E.O.toSubring) * ((⟨_, integer_matrix_one⟩ : E.O.toSubring) ^ i * ((⟨_, integer_matrix_one⟩ : E.O.toSubring) ^ i * ⟨_, (monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).mem⟩) ^ j))
  replace hy := congrArg (fun M => E.v.1 • E.O.toSubring.subtype.mapMatrix M) hy
  have q : (matrix_conjugate e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (twist_unit E i).1 ^ (j + 1)) =
      ad H.L F (ϱ *ᵥ E.v.1 • fun i => (y i).1) := by
    simp only [differential_order.map_ad_map] at hy
    rw [(group_elements_satisfy_homogeneous_degree_bound set_matrix_gamma (h_kernel_cond ▸ mul_mem (differential_order.torus_in_group_G (mem_T _ _)) (G_monotone_in_A le_top hk))).ad_linear_expansion e, ad_smul_linear_bilinear_symplectic_bounds]
    refine congrArg (ϱ * · * bound_3) (Eq.trans ?_ hy)
    rw [digit_weighted_with_piecewise_gamma, RingHom.mapMatrix_apply, diagonal_map (map_zero _), ← diagonal_smul]
    refine congrArg diagonal (funext fun a => ?_)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, twist_unit, Units.val_mul, Units.val_pow_eq_pow_val, Subring.subtype_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [q] at f ⊢
  have f2 := sub_eq_zero.1 (set_matrix_gamma.inj ((ad_subtractive_simultaneous_diagonalization_lie _ _).trans (sub_eq_zero.2 ((differential_order.map_ad_map (E.τ : F →+* F) _).symm.trans f))))
  refine mem_matrix_iff_entrywise.2 (ad_matrix_entries_in_A fun a => tau_fixed_element_in_range E (congrFun f2 a) (r := -(1 + H.wt a ⬝ᵥ ν)) ?_ (by have := abs_le.1 (hν a); omega))
  rw [h_kernel_cond, mulVec_smul, ← mulVec_mulVec, graded_structure.nat_poly_bound_growth_bound_predicates, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
    ← _root_.zpow_one_add, mul_right_comm, _root_.zpow_neg, Units.mul_inv, one_mul]
  simp only [mulVec, dotProduct]
  exact sum_mem fun c _ => mul_mem (differential_order.G_entries_in_A (isomorphism_property_O E γ).d.two hk a c) (y c).2
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights

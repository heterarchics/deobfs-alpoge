import Proofs.valuation_proximity_bound
import Proofs.weight_decomposition_proximity_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : structure_alt_jac n} {a b c : Type}
theorem map_submodule_by_linear [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem good_filter (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem map_special_matrix_preserved : (transpose_relation L R).map f = transpose_relation L S := by ext i j; simp [transpose_relation]
theorem map_preserves_matrix_subtraction (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem zero_ring_subsingleton : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem identity_map_ofReal : (1 : sq_matrix n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem f_comp_sub (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem f_comp_add (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem f_comp_smul (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem f_comp_zero : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem f_comp_pi_single (i : Fin n) : f ∘ (Pi.single i 1 : vec_2 n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem linear_combination_of_evaluations (P : vec_2 n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : vec_2 n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem ad_intertwining_map {g : sq_matrix n R} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map f) := linear_combination_of_evaluations _ (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by
    rw [mulVec_add, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, ← f_comp_pi_single f, ← map_submodule_by_linear, ← good_filter, ← good_filter, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h]
theorem iterated_power_tower_bounded_height_finiteness {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : sq_matrix n R} {N : sq_matrix m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem multiplicative_action_instance {A : sq_matrix n R} {μ : R} {y : vec_2 n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem eigenvector_separation [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : structure_alt_jac n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem comp_injective_on_functions {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem matrix_eq_of_map_eq {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem mem_center_iff_commutes {S : Set (sq_matrix n K)} : g ∈ monotone_sub S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem centralizer_singleton_membership {z : sq_matrix n K} : g ∈ monotone_sub {z} ↔ z * g.1 = g.1 * z := by simp [mem_center_iff_commutes]
theorem stabilizer_membership {x : vec_2 n K} : g ∈ of_lb_and x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem group_G_membership : g ∈ G L K ↔ parabolic_automorphism_structure L g.1 ∧ ∀ z ∈ exists_commute L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.action_preserves_membership g.mul_inv⟩⟩) mem_center_iff_commutes)
theorem map_mulVecLin_commutes {z : sq_matrix n K} (h : z ∈ exists_commute L K) : z.map f ∈ exists_commute L K' := linear_combination_of_evaluations _ (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by
    rw [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, mul_add, add_mul, p, q]) fun i t => by
  rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, ← f_comp_pi_single f, ← good_filter, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h]
theorem commuting_element_maps_to_commute (f : K →+* K') {A : sq_matrix n K} (h : ∀ z ∈ exists_commute L K, z * A = A * z) : ∀ z ∈ exists_commute L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : sq_matrix n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, good_filter, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem G_map_ring_hom (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  group_G_membership.2 ⟨ad_intertwining_map f (group_G_membership.1 h).1, commuting_element_maps_to_commute f (group_G_membership.1 h).2⟩
theorem ad_mulVec_eq_mul_ad {z : sq_matrix n K} (hz : z ∈ exists_commute L K) (a : vec_2 n K) : ad L K (z *ᵥ a) = z * ad L K a := eigenvector_separation fun y => by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← hz y, ← mulVec_mulVec, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem transpose_commutes_with_weight_space {z : sq_matrix n K} (hz : z ∈ exists_commute L K) : zᵀ * transpose_relation L K = transpose_relation L K * z := almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, ad_mulVec_eq_mul_ad hz, ad_mulVec_eq_mul_ad hz, hz x, mul_assoc]
theorem weight_space_iff_ad_eigenvalue {h y : vec_2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem wt_subset_lo {h y : vec_2 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem prop_holds_on_sup_weight_spaces {h : vec_2 n K} {I : ℤ → Prop} (P : vec_2 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : vec_2 n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem weight_space_determination_of_homomorphism {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) (P : vec_2 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : vec_2 n K) : P y := prop_holds_on_sup_weight_spaces P z ad w (hz.ge Submodule.mem_top)
theorem c_vertex_element {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  eigenvector_separation (weight_space_determination_of_homomorphism hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem bounded_weight_widen {c c' : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) (hc : c ≤ c') : bounded_representation_data L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem weight_space_equiv_under_reindex {h y : vec_2 n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [weight_space_iff_ad_eigenvalue, weight_space_iff_ad_eigenvalue, ← good_filter, ← map_submodule_by_linear, ← map_intCast f, ← f_comp_smul]; exact ⟨comp_injective_on_functions f, congrArg _⟩
theorem intertwiner_preserves_lo {h y : vec_2 n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  prop_holds_on_sup_weight_spaces (f ∘ · ∈ lo L (f ∘ h) i) (by simp [f_comp_zero]) (fun x y p q => by simpa only [f_comp_add] using add_mem p q)
    (fun _ p _ q => wt_subset_lo p ((weight_space_equiv_under_reindex f).2 q)) m
theorem intertwiner_preserves_weight_space {m : ℕ} {L' : structure_alt_jac m} {A : Matrix (Fin m) (Fin n) K} {h y : vec_2 n K} {h' : vec_2 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [weight_space_iff_ad_eigenvalue] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem intertwiner_preserves_lower_space {m : ℕ} {L' : structure_alt_jac m} {A : Matrix (Fin m) (Fin n) K} {h y : vec_2 n K} {h' : vec_2 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  prop_holds_on_sup_weight_spaces (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => wt_subset_lo p (intertwiner_preserves_weight_space e q)) p
theorem ad_eigenspace_add {h x y : vec_2 n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [weight_space_iff_ad_eigenvalue] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties h x).symm, p, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem le_of_gen_le {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := sum_bounded_by (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (valuation_int_le_one_weight_decomposition_proximity v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def smul_zero_is_zero (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem aeval_integer_root_polynomial (s : Finset ℤ) (μ : K) : aeval μ (smul_zero_is_zero s) = ∏ i ∈ s, (μ - i) := by simp [smul_zero_is_zero, map_prod]
theorem kernel_in_weight_decomposition (h : vec_2 n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (smul_zero_is_zero s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [smul_zero_is_zero] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := smul_zero_is_zero s)
    have n0 : (smul_zero_is_zero s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, aeval_integer_root_polynomial]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show smul_zero_is_zero (insert a s) = (X - C (a : ℚ)) * smul_zero_is_zero s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (smul_zero_is_zero s).eval (a : ℚ) • y = aeval (ad L K h) (smul_zero_is_zero s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (weight_space_iff_ad_eigenvalue.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show smul_zero_is_zero s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * smul_zero_is_zero s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem bounded_element_iff_polynomial_vanishes {c : ℕ} {h : vec_2 n K} : bounded_representation_data L c h ↔ aeval (ad L K h) (smul_zero_is_zero (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => c_vertex_element z fun i m y p => by
    rw [eigenvector_aeval_weight_decomposition_proximity (weight_space_iff_ad_eigenvalue.1 p), aeval_integer_root_polynomial, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using kernel_in_weight_decomposition h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem aeval_map_ring_homomorphism (A : sq_matrix n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : sq_matrix n K →+* sq_matrix n K').toRatAlgHom A p).symm
theorem bounded_invariant_under_composition {c : ℕ} {h : vec_2 n K} : bounded_representation_data L c (f ∘ h) ↔ bounded_representation_data L c h := by
  rw [bounded_element_iff_polynomial_vanishes, bounded_element_iff_polynomial_vanishes, ← good_filter, ← aeval_map_ring_homomorphism, ← zero_ring_subsingleton f]; exact ⟨matrix_eq_of_map_eq f, congrArg (Matrix.map · f)⟩
theorem zero_is_bounded_approximation_and_galois_equivariance (c : ℕ) : bounded_representation_data L c (0 : vec_2 n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : vec_2 n K)) (i := 0) (by simp) (weight_space_iff_ad_eigenvalue.2 (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]))
theorem lagrange_interp_poly {c : ℕ} {h : vec_2 n K} (z : bounded_representation_data L c h) {M : sq_matrix n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [multiplicative_action_instance (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [wt_vanishes_outside_range L z hi m]
theorem tor {c : ℕ} {x : vec_2 n K} (z : bounded_representation_data L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := lagrange_interp_poly z (fun _ _ => weight_space_iff_ad_eigenvalue.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := lagrange_interp_poly z (fun _ _ => weight_space_iff_ad_eigenvalue.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := c_vertex_element z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, group_G_membership.2 ⟨show parabolic_automorphism_structure L (aeval (ad L K x) p) from weight_space_determination_of_homomorphism z _ (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by
    rw [mulVec_add, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, mul_add, add_mul, p, q]) fun i _ a m => c_vertex_element z fun j _ y m' => ?_,
    fun M m => iterated_power_tower_bounded_height_finiteness (m x) p⟩, hp, fun M m => iterated_power_tower_bounded_height_finiteness m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (ad_eigenspace_add m m'), hp i a m, hp j y m', almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem map_transpose {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {c c' : ℕ} {b : ℝ} (ok : base_change_data L v c b) (hπ : ∀ i, lifting_condition_integrality_embedding_bounded v b (R.π i)) {a : vec_2 n K}
    (m : a ∈ T) (z : bounded_representation_data L c' a) : OpSubgroupStructure v (b * b) a := by
  have index_three := one_pos.le.trans (implies_bound_weight_decomposition_proximity v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := eigenvector_separation fun y => by
    have := (R.span_covers_top a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.span_covers_top a m).2 i).1, smul_comm]
  have p : lifting_condition_integrality_embedding_bounded v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine sum_bounded_by _ index_three fun i _ => ?_
    have := eigenvector_aeval_weight_decomposition_proximity ((R.span_covers_top a m).2 i).1 (smul_zero_is_zero (Finset.Icc (-c') c'))
    rw [bounded_element_iff_polynomial_vanishes.1 z, zero_mulVec, aeval_integer_root_polynomial, eq_comm, smul_eq_zero_iff_left (R.existence_of_commuting_projection i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (valuation_int_le_one_weight_decomposition_proximity v t)).trans (hπ i j k)
  have q : OpSubgroupStructure v (1 * b) (transpose_relation L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (transpose_relation L K *ᵥ a), almost_complex_lattice_automorphic.L.ad_trace_bilinear_form]
    exact sum_bounded_by _ (by positivity) fun i _ => (ad_preserves v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le index_three i i
  have r : lifting_condition_integrality_embedding_bounded v 1 (transpose_relation L K).adjugate := fun i j => by
    rw [← map_special_matrix_preserved (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact valuation_int_le_one_weight_decomposition_proximity v _
  intro i
  have s := r.fin_enum_to_poly_ring q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (valuation_nat_le_one_weight_decomposition_proximity v _)) index_three)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s index_three)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem evaluation_norm_bound {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem valuation_inverse_formula_approximation_and_galois_equivariance (v : transcendental_witness l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, evaluation_norm_bound h]
theorem matrix_norm_bound_under_field_automorphism (v : transcendental_witness l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : is_integer_matrix_shimura_heights_and_zariski_topology q A) (σ : ℂ ≃+* ℂ) :
    lifting_condition_integrality_embedding_bounded v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := le_of_gen_le (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← valuation_inverse_formula_approximation_and_galois_equivariance v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure

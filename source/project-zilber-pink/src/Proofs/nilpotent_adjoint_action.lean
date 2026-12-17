import Proofs.entrywise_matrix_regularity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.linear_combination_adjoint
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
variable {D : data_bundle_almost_complex_lattice_automorphic} (a : D.cone_data_approximation_admissibility)

section
variable (R : Type) [CommRing R]
def delta_to_real_matrix : (Fin a.m → R) →ₗ[R] vec_2 D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem linear_combination_map_apply_linear_combination_adjoint (z : Fin a.m → R) : delta_to_real_matrix a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem ad_int_to_ring_homomorphism (y : vec_2 D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem ad_of_linear_combination_expand (z : Fin a.m → R) : ad D.L R (delta_to_real_matrix a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [linear_combination_map_apply_linear_combination_adjoint, ad_eq_linear_map, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← ad_eq_linear_map, ad_int_to_ring_homomorphism]
theorem multiplicative_map_preserves_nilpotent (z : Fin a.m → R) : ad D.L R (delta_to_real_matrix a R z) ^ 3 = 0 := by
  simp only [pow_three', ad_of_linear_combination_expand, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.mapped_G_satisfies_condition i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem mapped_G_satisfies_condition (z z' : Fin a.m → R) : ad D.L R (delta_to_real_matrix a R z) *ᵥ delta_to_real_matrix a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.mapped_G_satisfies_condition i j i).1]; exact map_zero _)
  rw [ad_of_linear_combination_expand, linear_combination_map_apply_linear_combination_adjoint]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem exponential_linearity (z : Fin a.m → ℂ) : a.cone_vector z = delta_to_real_matrix a ℂ z := (linear_combination_map_apply_linear_combination_adjoint a z).symm

theorem lift_equiv {t : Fin a.m → ℝ} (e : delta_to_real_matrix a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [linear_combination_map_apply_linear_combination_adjoint] using congrFun e i

theorem ad_quadratic_vanishing {y : vec_2 D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ delta_to_real_matrix a ℝ s = ad D.L ℝ y ^ 2 *ᵥ delta_to_real_matrix a ℝ t) : t = 0 := by
  refine lift_equiv a (by_contra fun n => ?_)
  have p := (x_in_eigenspace h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (delta_to_real_matrix a ℝ t) * ad D.L ℝ (delta_to_real_matrix a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, multiplicative_map_preserves_nilpotent a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, ad_trace_bilinear_form, t0, ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie (L := D.L) (delta_to_real_matrix a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, mapped_G_satisfies_condition] at p
  simp at p

theorem map_mulVec_commute_ofReal (A : sq_matrix D.n ℝ) (v : vec_2 D.n ℝ) : A.map ofReal *ᵥ unit_conjugate v = unit_conjugate (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem sum_complex_decomposition (z : Fin a.m → ℂ) : delta_to_real_matrix a ℂ z = unit_conjugate (delta_to_real_matrix a ℝ fun j => (z j).re) + I • unit_conjugate (delta_to_real_matrix a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [linear_combination_map_apply_linear_combination_adjoint, unit_conjugate, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : vec_2 D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ delta_to_real_matrix a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, sum_complex_decomposition, ad_map_eq] at e
  simp only [mulVec_add, mulVec_smul, map_mulVec_commute_ofReal, mulVec_mulVec, ← pow_two] at e
  have e1 := ad_quadratic_vanishing a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [unit_conjugate] using congrArg im (congrFun e i))
  have e2 := ad_quadratic_vanishing a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [unit_conjugate] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem G_decomposition_and_orthogonality {x : vec_2 D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → vec_2 D.n ℂ) (l : vec_2 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ delta_to_real_matrix a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := conjugate_matrix_is_idempotent (uniform_ball h)
  let f := (D.pm x).mulVecLin ∘ₗ delta_to_real_matrix a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ delta_to_real_matrix a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have trace_zero_sl2_subalgebra : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := trace_zero_sl2_subalgebra w m
  obtain ⟨p', rfl⟩ := trace_zero_sl2_subalgebra w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → vec_2 D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : sq_matrix D.n ℂ := D.e2 (a.cone_vector p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem e2_zero_eq_one : D.e2 0 = 1 := by rw [e2, ad_eq_linear_map, map_zero]; simp
theorem G_at_zero_vanishes : G a ξ 0 = 1 := by simp [G, cone_data_approximation_admissibility.cone_vector, e2_zero_eq_one]
theorem G_measurable_or_analytic {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => (p x).1)
    (h' : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => (p x).2) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => G a ξ (p x) := (h.cluster_set_def _).e2.mul (h'.cluster_set_def _).e2
theorem G_analytic_at (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := bracket_structure D.n) (G a ξ) p :=
  (G_measurable_or_analytic a ξ (analytic_at_iff_subalgebra_membership.2 analyticAt_fst) (analytic_at_iff_subalgebra_membership.2 analyticAt_snd)).analytic
theorem G_tendsto_zero_to_one : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← G_at_zero_vanishes a ξ]
  exact (G_analytic_at a ξ 0).continuousAt
variable {ξ}
theorem pm_mulVec_linear_combination_eigen {x : vec_2 D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem e2_satisfies_linear_combination_adjoint (property_N : structural_axioms) (z : Fin a.m → ℂ) : is_good_transform D (D.e2 (a.cone_vector z)) := (property_N D).1 _ (exponential_linearity a z ▸ multiplicative_map_preserves_nilpotent a z)
theorem G_is_in_domain (property_N : structural_axioms) {x : vec_2 D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    is_good_transform D (G a ξ p) := unit_product (e2_satisfies_linear_combination_adjoint a property_N _) ((property_N D).1 _ (((property_N D).2.2 x h).2.1 _ (pm_mulVec_linear_combination_eigen hξ _)))
theorem fderiv_G_at_zero (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := bracket_structure D.n) (G a ξ) 0 p = ad D.L ℂ (delta_to_real_matrix a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, ad_eq_linear_map, map_smul, ← ad_eq_linear_map, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : ℂ) := analyticAt_id
  have n : ∀ Z, matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (matrix_entrywise_polynomial_growth_bound.const _).add (matrix_entrywise_polynomial_growth_bound.smul i (matrix_entrywise_polynomial_growth_bound.const _))
  refine (finite_dimensional_join (F := bracket_structure D.n) (c := (1 : sq_matrix D.n ℂ)) (G_analytic_at a ξ 0).differentiableAt (((n (delta_to_real_matrix a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (matrix_entrywise_polynomial_growth_bound.smul i ((n (delta_to_real_matrix a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).analytic.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : sq_matrix D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, exponential_linearity, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [ad_eq_linear_map (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : main_implication_2_analytic_structural_axioms := fun ch property_N jet_universe_contains_special_set D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, rel_index_multiplicative_formula⟩ := G_decomposition_and_orthogonality a h
  obtain ⟨Φ, phi_is_analytic, fderiv_phi_at_identity, phi_equiv_frame⟩ := jet_universe_contains_special_set D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (property_N D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, is_fixed_point_condition D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((G_tendsto_zero_to_one a ξ).eventually (phi_equiv_frame _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (G_is_in_domain a property_N h hξ p)
      ⟨y, e'⟩
  rw [← G_at_zero_vanishes a ξ] at phi_is_analytic fderiv_phi_at_identity
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (phi_is_analytic.hasStrictFDerivAt.comp 0 (G_analytic_at a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := bracket_structure D.n) (G a ξ) 0 p)) = p
    rw [fderiv_G_at_zero, fderiv_phi_at_identity _ rfl, mulVec_add, pm_mulVec_linear_combination_eigen hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [G_at_zero_vanishes] at t
    rw [(c _ _ one_is_in_domain (unit_one_diagonal h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := rel_index_multiplicative_formula (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((property_N D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (G_is_in_domain a property_N h hξ p) t).1 x u, ← (c _ _ (G_is_in_domain a property_N h hξ p') t').1 x u']

end almost_complex_lattice_automorphic.N.linear_combination_adjoint

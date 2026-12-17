import Proofs.eigenvalue_matrix_commute

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial
open Matrix Complex almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {u u' : sq_matrix D.n ℂ}

theorem mk_derivative_from_leibniz {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def coefficient_sum_type (u : sq_matrix D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, p_adic_field_data D.L (unit_conjugate x) v → p_adic_field_data D.L (unit_conjugate x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem commutator_preserves_condition (h : coefficient_sum_type D u) (Z : vec_2 D.n ℝ) : coefficient_sum_type D (u * ad D.L ℂ (unit_conjugate Z) - ad D.L ℂ (unit_conjugate Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (mk_derivative_from_leibniz ((((p_minus (adjoin_matrix D.L (unit_conjugate x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (unit_conjugate Z) = ad D.L ℂ (unit_conjugate (t • Z)) := by
    rw [show unit_conjugate (t • Z) = (t : ℂ) • unit_conjugate Z from funext fun _ => ofReal_mul _ _, ad_smul_linear_bilinear_symplectic_bounds, coe_smul]
  have c : exp (ad D.L ℂ (unit_conjugate (t • Z))) *ᵥ unit_conjugate x = unit_conjugate (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real]
    exact congrArg (· *ᵥ unit_conjugate x) (NormedSpace.map_exp (ofRealHom.mapMatrix : sq_matrix D.n ℝ →+* sq_matrix D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := exp_delta_mul_exp_neg_delta (ad D.L ℂ (unit_conjugate (t • Z)))
  have g := exp_conjugation_formula (L := D.L) (unit_conjugate (t • Z))
  have k := (g.action_preserves_membership i).up (mul_eq_one_comm.1 i) (h _ (exp_ad_preserves_set (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (unit_conjugate x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem map_complement {c : vec_2 D.n ℂ} (h : coefficient_sum_type D (ad D.L ℂ c)) (m : x ∈ D.X) : D.embed_right_real x *ᵥ c = 0 := by
  let N : Submodule ℂ (vec_2 D.n ℂ) :=
    { carrier := {c | coefficient_sum_type D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from funext fun k => by
      simp [unit_conjugate, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (coefficient_sum_type D) (ad_antisymmetry_lie_algebra_adjoint_properties c _)).mpr (commutator_preserves_condition a _))
  have p : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ m
  have tuple_x := real_vector_in_range p
  have boolean_component_weight : ∀ a, adjoin_matrix D.L (unit_conjugate x) *ᵥ a = I • ad D.L ℂ (unit_conjugate x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ transpose_relation D.L ℂ *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ b = -((adjoin_matrix D.L (unit_conjugate x) *ᵥ a) ⬝ᵥ transpose_relation D.L ℂ *ᵥ b) := fun a b => by
    rw [boolean_component_weight, boolean_component_weight, smul_dotProduct, ad_skew_orthogonality, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have one_le_I_one : ∀ c ∈ N, ∀ v, adjoin_matrix D.L (unit_conjugate x) *ᵥ v = -v → v ⬝ᵥ transpose_relation D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (unit_conjugate x)
    rw [p_adic_field_data.wt tuple_x (a x m v (by
      simp only [p_adic_field_data, p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), boolean_component_weight, ad_self_zero, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, boolean_component_weight, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ transpose_relation D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (M_nonsingular p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : adjoin_matrix D.L (unit_conjugate x) *ᵥ c ∈ N := by
    rw [boolean_component_weight, ad_antisymmetric_simultaneous_diagonalization_lie]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : adjoin_matrix D.L (unit_conjugate x) *ᵥ adjoin_matrix D.L (unit_conjugate x) *ᵥ c = -(adjoin_matrix D.L (unit_conjugate x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact one_le_I_one c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, tuple_x, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((boolean_component_weight c).symm.trans (nd _ fun z => (ad_trace_bilinear_form _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize adjoin_matrix D.L (unit_conjugate x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z (_ *ᵥ q), mulVec_neg, ad_antisymmetric_simultaneous_diagonalization_lie d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← ad_skew_orthogonality, dot_product_symmetry, one_le_I_one _ (id _ r t) d d2]]
  simp
theorem triv (a : parabolic_automorphism_structure D.L u) (e : u * u' = 1) (h : coefficient_sum_type D u) (Z : vec_2 D.n ℝ) (m : x ∈ D.X) :
    D.embed_right_real x *ᵥ (u *ᵥ unit_conjugate Z - unit_conjugate Z) = 0 := map_complement (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (p_minus (adjoin_matrix D.L (unit_conjugate z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_mul, ← a]
  exact commutator_preserves_condition h Z z k w c) m
theorem polynomial_vanishing_implies_condition (ch : N.arc_relation_property) (property_N : N.structural_axioms) {S : Set (vec_2 D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.filter_add_step x) * u * D.filter_add_step x = 0) : coefficient_sum_type D u := by
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, p_adic_field_data D.L (unit_conjugate x) v → p_adic_field_data D.L (unit_conjugate D.y₀) (truncated_expansion (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, p_adic_field_data D.L (unit_conjugate D.y₀) v → p_adic_field_data D.L (unit_conjugate x) (truncated_expansion (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      truncated_expansion (ad D.L ℂ (D.co D.y₀ x)) * truncated_expansion (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ y0_in_domain_X).2 x m
    have abs_le_one_cases := ((property_N D).2.2 _ y0_in_domain_X).2.1 _ c1
    have g := nilpotent_adjugate_in_group abs_le_one_cases
    have i := truncated_expansion_inverse abs_le_one_cases
    have t := p_adic_field_data.joint_condition_transfer (real_vector_in_range (connectedComponentIn_subset _ _ m)) (g.tuple_x i (real_vector_in_range D.mem)) (by
      rw [p_adic_field_data, ← via_exponential]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.action_preserves_membership i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (unit_conjugate D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, truncated_expansion (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : vec_2 D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((p_minus (adjoin_matrix D.L (unit_conjugate D.y₀)) - 1) * truncated_expansion (-ad D.L ℂ ξ) * u * truncated_expansion (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((p_minus (adjoin_matrix D.L (unit_conjugate D.y₀)) - 1).map MvPolynomial.C * truncated_expansion (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      truncated_expansion (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : sq_matrix D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (matrix_eigenspace_communication.map_ad_map (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, truncated_expansion, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [p_adic_field_data, ← via_exponential] at q ⊢
  have r := congrArg (· *ᵥ truncated_expansion (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial

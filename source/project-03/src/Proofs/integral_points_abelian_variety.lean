import Proofs.theta_quadratic_forms
import Proofs.structured_decomposition_exists
import Proofs.weighted_homogeneous_eval
import Proofs.automorphy_lattice_sigma_equiv
import Proofs.proportionality_surjectivity_factorization
import Proofs.lattice_analytic_vanishing
import Proofs.teichmuller_polarization

namespace matrix_quadratic_forms

open MvPolynomial Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry

open galois_stabilizer_spec in
def integral_points_condition : Prop := ∀ g, ∃ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField K) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ tree_truncation_data X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ schematization_data (U := U) t u ∧ symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem finite_set_ring_automorphism_fixed_points (h : complex_analytic_structure e Λ f) : ∃ s : Finset galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, sigma_equiv_mod_lattice f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic)
    {p : MvPolynomial ι galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => group_action_lifting.T.T_analytic_structure.shift_flow_instance ⟨h.diff, h.ne, h.inj, h.derivative_injectivity, h.q_bounded_closed_is_compact, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem product_closure_under_multiplication (h : complex_analytic_structure e Λ f) :
    complex_analytic_structure e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.q_bounded_closed_is_compact
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.derivative_injectivity (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem existence_abelian_variety_model (h : complex_analytic_structure e Λ f) :
    ∃ (K : galois_stabilizer_arithmetic.intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField K) (A : galois_stabilizer_arithmetic.proper_integral_group_object_galois_stabilizer_arithmetic K) (c u : _), surjective_lattice_quotient_structure e A c Λ f u := by
  obtain ⟨s, hs⟩ := finite_set_ring_automorphism_fixed_points (product_closure_under_multiplication h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.existence_with_galois_condition _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', sigma_equiv_mod_lattice f σ z w ∧ sigma_equiv_mod_lattice f σ z' w' ∧ sigma_equiv_mod_lattice f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (prod_proportional_iff_pointwise (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine sigma_equiv_induced_homomorphism h (Q := sigma_equiv_mod_lattice f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [sigma_equiv_lattice_coset h k, add_sub_add_comm]
  exact add_mem ((sigma_equiv_lattice_coset h a').1 a) ((sigma_equiv_lattice_coset h b').1 b)

theorem algebraic_element_in_image_matrix_quadratic_forms (e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem integral_points_condition_holds : integral_points_condition := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := avoiding_finite_set_with_number_field_matrix_quadratic_forms_2 Set.finite_empty
  have h := holds_for_positive_t (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := group_action_lifting.T.exists_perfect_closure_with_property h
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have tor : complex_analytic_structure e Λ (discrete_gaussian_lattice 4 _) := ⟨k.diff, k.ne, k.inj, k.derivative_injectivity, k.q_bounded_closed_is_compact, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := height_bounded_proportional_point_exists g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => algebraic_element_in_image_matrix_quadratic_forms e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : scaled_lattice_vector_matrix_quadratic_forms_2 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show lift_to_away_den 4 _ _ = ring_automorphism_lifting.K.one_point_coords 4 _ a from funext fun b => theta_shift_identity_matrix_quadratic_forms_2 h _ b, h.gaussian_power_formula,
      ← eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := existence_abelian_variety_model tor
  obtain rfl : galois_stabilizer_spec.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := existence_of_structured_decomposition_matrix_quadratic_forms ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (energy_vector (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end matrix_quadratic_forms

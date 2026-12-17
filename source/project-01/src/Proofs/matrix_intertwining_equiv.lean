import Proofs.modular_polarization_data
import Proofs.empty_module_29

namespace matrix_quadratic_forms_2

open Matrix lattice_reindexing_linear_maps.finite_cover_structure CategoryTheory

section
open galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting.K AlgebraicGeometry

variable {K : field_structure_def} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} {u' : (Fin (dim B) → ℂ) →+ low_rank_decomposition_circuit_complexity_encoding_3 B e}

theorem equiv_isomorphism_implies_matrix_intertwining {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (h : hodge_structure_props φ) (x : schematization_data (U := U) t u)
    (x' : schematization_data (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, good_pair_condition_algebraic_independence_heights_3.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle.linear_map_matrix_representation_module_map_proportional_polynomials h ⟨U, t, fun σ => analytic_continuation_property_holds_kz_exponential_property _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => analytic_continuation_property_holds_kz_exponential_property _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem coordinate_maps_intertwined_by_matrix {V} {s : Fin (dim A) → _} {v : _ →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (x : schematization_data (U := U) t u)
    (y : schematization_data (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (equiv_isomorphism_implies_matrix_intertwining (identity_map_is_finite_rank A) x y).imp fun T h z => Eq.trans (valuation_ring_structure.ext ?_) (h z)
  have : good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component (identity_map_is_finite_rank A) = Limits.pullback.fst _ _ := good_pair_condition_algebraic_independence_heights_3.morphism_equality_via_points
    ((good_pair_condition_algebraic_independence_heights_3.choose_morphism_compatibility _).trans Limits.pullback.condition.symm) fun P => (good_pair_condition_algebraic_independence_heights_3.choose_morphism_point_action _ P).trans (good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst _ _ _).symm
  change _ = good_pair_condition_algebraic_independence_heights_3.scaling_to_gamma e rfl (u z) ≫ good_pair_condition_algebraic_independence_heights_3.additive_spec_hom_left_component (identity_map_is_finite_rank A)
  rw [this, good_pair_condition_algebraic_independence_heights_3.lift_to_spec_pullback_fst]

theorem equivariant_map_from_kernel_containment [NumberField K] (x : schematization_data (U := U) t u) (x' : schematization_data (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B,
      hodge_structure_props φ ∧ ∀ P z, valuation_ring_structure.map A e rfl P = u z → valuation_ring_structure.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, _, b⟩ := number_field_bracketing_existence A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := number_field_bracketing_existence B hε rfl
  obtain ⟨j, r, -⟩ := b.and_of_pred
  obtain ⟨j', r', -⟩ := b'.and_of_pred
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := coordinate_maps_intertwined_by_matrix y x
  obtain ⟨J', hJ'⟩ := coordinate_maps_intertwined_by_matrix x' y'
  obtain ⟨f, hf⟩ : ∃ f : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := equivariant_map_lift f fun σ s => r.box_eqv r' Y.ex_mem_degree_sum (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, left_kernel_of_one_minus_eps, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem equivariant_map_unique_on_torsion {φ ψ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (h : hodge_structure_props φ) (k : hodge_structure_props ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (empty_adjoin_is_algebraic (h.add k.int_neg_primrec) fun P p => add_neg_eq_zero.2 (z P p))

end

open galois_stabilizer_spec

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem real_matrix_vector_mul_commutes_with_coe (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem equivalence_via_complex_matrix_factorization (p : star_analytic_gauge_data P j) (p' : star_analytic_gauge_data P' j') {a : Matrix κ κ ℤ} :
    intertwining_matrix j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [intertwining_matrix, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [real_matrix_vector_mul_commutes_with_coe]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← real_matrix_vector_mul_commutes_with_coe, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end matrix_quadratic_forms_2

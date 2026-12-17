import Proofs.abelian_variety_l_function

set_option autoImplicit false
noncomputable section

namespace complex_torus_lattice.P.linear_constraints
open Matrix galois_stabilizer_spec lattice_reindexing_linear_maps.finite_cover_structure CategoryTheory matrix_quadratic_forms_2

theorem real_matrix_mulVec_commutes_ofReal {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem eval_map_C_id {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem int_matrix_intertwining_iff {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : star_analytic_gauge_data P j) (p' : star_analytic_gauge_data P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [real_matrix_mulVec_commutes_ofReal]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (eval_map_C_id c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (eval_map_C_id j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [eval_map_C_id, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have galois_root_adjoin : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [eval_map_C_id, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (real_matrix_mulVec_commutes_ofReal (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (real_matrix_mulVec_commutes_ofReal (j' * c) x)).symm.trans galois_root_adjoin).symm

variable {K : field_structure_def} {A B : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g g' : ℕ}

theorem taylor_map_existence (F : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure A e g) (F' : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure B e g') {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup A →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup B}
    (h : matrix_quadratic_forms_2.is_isomorphism_of_additive_map φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp z →
      galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := matrix_quadratic_forms_2.equiv_isomorphism_implies_matrix_intertwining (A := embed_real_vector A) (B := embed_real_vector B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
    ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩
  exact ⟨T, fun P z p => (axiom_bundle.good_pair_condition_algebraic_independence_heights_3.eq_of_map_f_eq h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem exists_map_indexed [NumberField K] (F : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure A e g) (F' : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup A →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup B, matrix_quadratic_forms_2.is_isomorphism_of_additive_map φ ∧
      ∀ P z, galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp z → galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact matrix_quadratic_forms_2.equivariant_map_from_kernel_containment (A := embed_real_vector A) (B := embed_real_vector B) (u := F.exp) (u' := F'.exp)
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩ k

theorem period_lattice_transport {F : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure A e g} {F' : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure B e g'} {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup A →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (matrix_quadratic_forms_2.frobenius_energy_measure g') (matrix_quadratic_forms_2.frobenius_energy_measure g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp z → galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A)
    (x : matrix_quadratic_forms_2.frobenius_energy_measure g → ℝ) (hx : galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem exists_ring_hom_from_matrix_intertwining [NumberField K] (F : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure A e g) (F' : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure B e g')
    {a : Matrix (matrix_quadratic_forms_2.frobenius_energy_measure g') (matrix_quadratic_forms_2.frobenius_energy_measure g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup A →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup B, matrix_quadratic_forms_2.is_isomorphism_of_additive_map φ ∧
      ∀ P (x : matrix_quadratic_forms_2.frobenius_energy_measure g → ℝ), galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (int_matrix_intertwining_iff F.period_complex F'.period_complex).1 h
  obtain ⟨φ, p, k⟩ := exists_map_indexed F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, period_lattice_transport hT k⟩

theorem exists_matrix_from_ring_hom (F : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure A e g) (F' : matrix_quadratic_forms_2.abelian_variety_multiplicative_structure B e g') {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup A →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup B}
    (h : matrix_quadratic_forms_2.is_isomorphism_of_additive_map φ) :
    ∃ a : Matrix (matrix_quadratic_forms_2.frobenius_energy_measure g') (matrix_quadratic_forms_2.frobenius_energy_measure g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : matrix_quadratic_forms_2.frobenius_energy_measure g → ℝ), galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        galois_stabilizer_spec.valuation_ring_structure.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := taylor_map_existence F F' h
  choose c hc using fun l : matrix_quadratic_forms_2.frobenius_energy_measure g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (int_matrix_intertwining_iff F.period_complex F'.period_complex).2 ⟨T, hT⟩, period_lattice_transport hT k⟩

end complex_torus_lattice.P.linear_constraints

theorem complex_torus_lattice.P.linear_map_preserves_reduction : complex_torus_lattice.matrix_extension_degree_bound := by
  unfold complex_torus_lattice.matrix_extension_degree_bound complex_torus_lattice.tree_node_tree_pullback_submodule
  intro K _ A B e g g' F F'
  exact ⟨fun a h => linear_constraints.exists_ring_hom_from_matrix_intertwining F F' h, fun φ h => linear_constraints.exists_matrix_from_ring_hom F F' h⟩

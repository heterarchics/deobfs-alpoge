import Proofs.alternating_form_decomposition
import Proofs.symplectic_period_matrix

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def block_diag_matrix_embedding (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => extend_matrix_with_unit_column Ω).submatrix finProdFinEquiv.symm id

def period_matrix_structure (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := valid_kahler_potential W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ lattice_from_matrix_cols W ↔ ∃ m : κ → ℤ,
    N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix NumberField Module

theorem period_lattice_membership {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ lattice_from_matrix_cols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) ↔ ∃ m : _ → ℤ, v = block_diag_matrix_embedding Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) 1 = (block_diag_matrix_embedding Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, block_diagonal_submatrix_matrix_quadratic_forms_2, fin_mul_four_equiv_sigma, block_diag_matrix_embedding, blockDiagonal_apply, blockDiagonal'_apply,
        one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem additive_closure_bound_property.mono (h : additive_closure_bound_property j E t) (le : t ≤ k) : additive_closure_bound_property j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem complex_structure_property.index_card_equality (h : complex_structure_property P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ :=
    P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem complex_structure_property.integer_matrix_membership (h : complex_structure_property P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ integer_centralizer_subring j := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem complex_structure_property.curried_module {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : complex_structure_property (extend_matrix_with_unit_column Ω) j) :
    complex_structure_property (block_diag_matrix_embedding Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => extend_matrix_with_unit_column Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 =>
          extend_matrix_with_unit_column Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) :
    (block_diag_matrix_embedding Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (extend_matrix_with_unit_column Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [block_diag_matrix_embedding, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
      -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ =>
    congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem valid_polarization_structure.exp_map_implies_T_E_existence (h : complex_structure_property P j) (p : valid_polarization_structure j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ)
      (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      period_matrix_structure P W ∧ N.det ≠ 0 ∧ N * (extend_matrix_with_unit_column W * C.map ((↑) : ℤ → ℂ)) = P ∧
        Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := decompose_matrix_via_polarization h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.index_card_equality)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.det_is_unit])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ extend_matrix_with_unit_column W *ᵥ fun i =>
    ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit)
      (q.trans (cast m))).symm⟩

theorem proportional_periods_existence (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) {n : ℕ} (hn : aux_ghm_exponent g M H ≤ n)
    (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, height_data_structure_matrix_quadratic_forms g M (L i)) (hd : ∀ i,
      finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) :
      ∃ a b, a ≠ b ∧ ∃ c : ℂ, eval_quadratic_form_on_lattice M (z b).Ω = c • eval_quadratic_form_on_lattice M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := finite_zero_set_of_polynomials (iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : pair_of_fin_functions (Fin g) M × pair_of_fin_functions (Fin g) M) =>
      eval_quadratic_form_on_lattice M (z i).Ω b.1 / eval_quadratic_form_on_lattice M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, infinite_place_coefficient_data, e⟩ := (z i).polarization_condition_dual_rational_subgroup
      obtain ⟨l, a, o, r⟩ :=
        exists_integer_relation_bounded (z i).i (hd i) ((ratio_mulHeight_bound (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data,
        Function.comp_apply] using r
  obtain ⟨r, hr⟩ :=
    Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 (z b).symmetric_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
  replace hr : eval_quadratic_form_on_lattice M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [equals_matrix_quadratic_forms (z b).symmetric_implies, gauss_kernel_twist, zero_add,
      show gauss_sum_shifted _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, eval_quadratic_form_on_lattice M (z b).Ω r / eval_quadratic_form_on_lattice M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r),
    div_mul_cancel₀ _ hr]

theorem complex_structure_property.polarization_height_bound (h : complex_structure_property P j) (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M)
    (level : bounding_constant_definition g ∣ M) {n : ℕ}
    (hn : aux_ghm_exponent g M H ≤ n) (k : ∀ W, period_matrix_structure P W →
      ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : congruence_diagonalization_property j n := fun F p => by
  choose W N C D form det almost_everywhere_main_result binomial_poly_def inv using fun i => (p i).exp_map_implies_T_E_existence h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := proportional_periods_existence M₀ z_sub_x_ne_zero hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := period_matrix_equivalence (z b) M₀ level (z a).symmetric_implies q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.integer_matrix_membership (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← almost_everywhere_main_result a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m,
      ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← almost_everywhere_main_result b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← binomial_poly_def a, ← binomial_poly_def b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

end matrix_quadratic_forms

end

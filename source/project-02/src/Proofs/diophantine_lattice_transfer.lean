import Proofs.alternating_form_decomposition
import Proofs.matrix_euclidean_frobenius
import Proofs.matrix_quadratic_forms

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
    {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
theorem complex_structure_property.integer_matrix_injectivity (p : complex_structure_property P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.relation_descend (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [int_to_complex_map_composition, int_to_complex_map_composition]))

omit [DecidableEq κ'] in
theorem complex_structure_property.equiv_between_generators (p : complex_structure_property P j) (p' : complex_structure_property P' j')
    {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧
      a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.relation_descend ?_⟩
  rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, int_to_complex_map_composition, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem valid_polarization_structure.diophantine_bound_lattice_transfer (hE : valid_polarization_structure j E) (hκ : Fintype.card κ ≤ t)
    (hS : additive_closure_bound_property j E t) :
    trace_pairing_representative j (lattice_embedding_norm_bounds.factorial_t_times_t2_pow_t (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_embedding
  have modular_form_existence_from_growth : F.modular_form_existence_property (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ :=
    modular_form_existence_from_growth.exists_map_global (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.det_is_unit])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv,
      hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [twisted_trace_form, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem trace_pairing_representative.diophantine_bound_transfer (H : trace_pairing_representative j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ →
      ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    trace_pairing_representative j d := fun φ => by
  have down : ∀ x : integer_centralizer_subring j', A * x.1 * B ∈ integer_centralizer_subring j := fun x => centralizer_membership_iff.1 <| by
    rw [intertwining_matrix, integer_matrix_map_commutes_with_mul, integer_matrix_map_commutes_with_mul, Matrix.mul_assoc, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j',
      centralizer_membership_iff.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : integer_centralizer_subring j, B * x.1 * A ∈ integer_centralizer_subring j' := fun x => centralizer_membership_iff.1 <| by
    rw [intertwining_matrix, integer_matrix_map_commutes_with_mul, integer_matrix_map_commutes_with_mul, Matrix.mul_assoc, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j,
      centralizer_membership_iff.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : integer_centralizer_subring j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem valid_polarization_structure.preimage_indices {j' : Matrix κ κ ℝ} (hE : valid_polarization_structure j' E)
    {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (complex_invariance : D * C = k • 1) (complex_valued_graded : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    polarization_condition_matrix_quadratic_forms_2 j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg,
      mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← integer_matrix_map_commutes_with_mul, complex_invariance, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul,
      ← transpose_map,
      mul_assoc, mul_assoc, ← integer_matrix_map_commutes_with_mul, ← integer_matrix_map_commutes_with_mul, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, complex_valued_graded, transpose_smul,
      transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.det_is_unit, complex_invariance, smul_smul]

theorem lattice_bijection_property.diophantine_bound_lattice_transfer {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : lattice_bijection_property Λ Ω)
    (p : complex_structure_property P j) (energy_vector : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : complex_structure_property (extend_matrix_with_unit_column Ω) j') (H : trace_pairing_representative j' d) : trace_pairing_representative j d := by
  obtain ⟨-, N, Q, h_q_mul_n_eq_scalar, hQ, hN⟩ := f
  obtain ⟨A, hA, lambda_slope⟩ := p'.equiv_between_generators p (T := Q) fun m =>
    ((energy_vector _).1 (hQ _ (lattice_membership_via_integer_combination.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, h_lin_indep_16⟩ :=
    p.equiv_between_generators p' (T := N) fun m => lattice_membership_via_integer_combination.1 ((hN _).1 ((energy_vector _).2 ⟨m, rfl⟩))
  refine H.diophantine_bound_transfer (p.integer_matrix_injectivity ?_) lambda_slope h_lin_indep_16
  rw [integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, h_q_mul_n_eq_scalar,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

theorem lattice_scaling_property.diophantine_bound_from_lattice {Λ : AddSubgroup (Fin g → ℂ)} (c : lattice_scaling_property Λ k)
    (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j} (p : complex_structure_property P j)
    (energy_vector : ∀ z, z ∈ Λ ↔ ∃ m : frobenius_energy_measure g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) :
      ∃ E, polarization_condition_matrix_quadratic_forms_2 j E (k * k) := by
  obtain ⟨Ω, N, sym_implies, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := exists_polarization_decomposition sym_implies
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, h_c_bound⟩ := p.equiv_between_generators p' (T := N⁻¹) fun m => lattice_membership_via_integer_combination.1 (h₁ _ ((energy_vector _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.equiv_between_generators p (T := k • N) fun m =>
    ((energy_vector _).1 (h₂ _ (lattice_membership_via_integer_combination.2 ⟨m, rfl⟩))).imp fun _ e =>
      e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.preimage_indices (D := D) k₀ (p.integer_matrix_injectivity ?_) (p'.integer_matrix_injectivity ?_) h_c_bound⟩
  · rw [integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul,
      Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

end matrix_quadratic_forms

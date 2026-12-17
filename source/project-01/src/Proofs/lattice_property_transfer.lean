import Proofs.matrix_quadratic_forms
import Proofs.computable_lattice_bounds
import Proofs.idempotent_factorization

namespace matrix_quadratic_forms_2

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem star_analytic_gauge_data.matrix_mul_left_cancel (p : star_analytic_gauge_data P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.map_gl_mul_inv (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [integer_to_complex_via_real_embedding, integer_to_complex_via_real_embedding]))

omit [DecidableEq κ'] in
private theorem star_analytic_gauge_data.exists_int_matrix_lift (p : star_analytic_gauge_data P j) (p' : star_analytic_gauge_data P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.map_gl_mul_inv ?_⟩
  rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, integer_to_complex_via_real_embedding, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem trace_pairing_representative.val_aeval_dvd (H : trace_pairing_representative j d) (e : d ∣ k) : trace_pairing_representative j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd (H : polarization_condition_matrix_quadratic_forms_2 j E d) (e : d ∣ k) : polarization_condition_matrix_quadratic_forms_2 j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem valid_polarization_structure.lattice_property_transfer (hE : valid_polarization_structure j E) (hκ : Fintype.card κ ≤ t) (hS : bounded_integral_multiples j E t) :
    trace_pairing_representative j (lattice_embedding_norm_bounds.factorial_t_times_t2_pow_t (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.adjoint_embedding_existence
  have existence_from_bound : F.existence_property_with_lattice_matrix (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := existence_from_bound.exists_map_global (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.det_is_unit_5])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [twisted_trace_form, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem trace_pairing_representative.property_transfer_via_int_isomorphism (H : trace_pairing_representative j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    trace_pairing_representative j d := fun φ => by
  have down : ∀ x : integer_centralizer_subring j', A * x.1 * B ∈ integer_centralizer_subring j := fun x => diag_iff_mem.1 <| by
    rw [intertwining_matrix, int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      diag_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : integer_centralizer_subring j, B * x.1 * A ∈ integer_centralizer_subring j' := fun x => diag_iff_mem.1 <| by
    rw [intertwining_matrix, int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      diag_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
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

private theorem valid_polarization_structure.comap_alg_hom {j' : Matrix κ κ ℝ} (hE : valid_polarization_structure j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (complex_invariance : D * C = k • 1) (complex_valued_graded : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    polarization_condition_matrix_quadratic_forms_2 j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, complex_invariance, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← int_matrix_map_mul_matrix_quadratic_forms_2, ← int_matrix_map_mul_matrix_quadratic_forms_2, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, complex_valued_graded, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.det_is_unit_5, complex_invariance, smul_smul]

private theorem is_polarizable_by.lattice_property_transfer {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : is_polarizable_by Λ Ω)
    (p : star_analytic_gauge_data P j) (lattice_span : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : star_analytic_gauge_data (extend_omega Ω) j') (H : trace_pairing_representative j' d) : trace_pairing_representative j d := by
  obtain ⟨-, N, Q, h_q_mul_n_eq_scalar, hQ, hN⟩ := f
  obtain ⟨A, hA, lambda_slope⟩ := p'.exists_int_matrix_lift p (T := Q) fun m =>
    ((lattice_span _).1 (hQ _ (membership_in_orbit_characterization.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, h_lin_indep_11⟩ := p.exists_int_matrix_lift p' (T := N) fun m => membership_in_orbit_characterization.1 ((hN _).1 ((lattice_span _).2 ⟨m, rfl⟩))
  refine H.property_transfer_via_int_isomorphism (p.matrix_mul_left_cancel ?_) lambda_slope h_lin_indep_11
  rw [int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, h_q_mul_n_eq_scalar,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property {Λ : AddSubgroup (Fin g → ℂ)} (c : lattice_approximation_property_matrix_quadratic_forms Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j} (p : star_analytic_gauge_data P j)
    (lattice_span : ∀ z, z ∈ Λ ↔ ∃ m : frobenius_energy_measure g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, polarization_condition_matrix_quadratic_forms_2 j E (k * k) := by
  obtain ⟨Ω, N, sym_implies, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := polarized_implies_complex_structure_exists sym_implies
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, h_c_bound⟩ := p.exists_int_matrix_lift p' (T := N⁻¹) fun m => membership_in_orbit_characterization.1 (h₁ _ ((lattice_span _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.exists_int_matrix_lift p (T := k • N) fun m =>
    ((lattice_span _).1 (h₂ _ (membership_in_orbit_characterization.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.comap_alg_hom (D := D) k₀ (p.matrix_mul_left_cancel ?_) (p'.matrix_mul_left_cancel ?_) h_c_bound⟩
  · rw [int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem computable_beta_implies_property {β : ℕ → ℕ} (hβ : Computable β) (s : computable_matrix_existence β) : computable_complex_factorial_bound β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := cross_file_main_result
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := number_field_discriminant_height_bounds.prime_ideal_containment_set.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 hs)
      (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hs hs) (.const 1)) hs)) (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, affine_transform, span⟩ := s n K A _ _ _ _ hb hd hK good F.schematization_data_2
  obtain ⟨j', algebraic_element_periodic_under_ring_endo, pr⟩ := polarized_implies_complex_structure_exists fac.1
  obtain rfl : j = j' := affine_transform.map_gl_mul_inv (affine_transform.1.trans algebraic_element_periodic_under_ring_endo.1.symm)
  have card : Fintype.card (Fin (8 * galois_stabilizer_spec.dim A) ⊕ Fin (8 * galois_stabilizer_spec.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : bounded_integral_multiples j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.lattice_property_transfer F.period_complex F.kernel affine_transform (pr.lattice_property_transfer card span)).val_aeval_dvd
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.lattice_membership_via_factorization affine_transform (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).lattice_implies_extended_property
      (Nat.factorial_ne_zero _) F.period_complex F.kernel).imp
      fun E h => h.val_aeval_dvd (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end matrix_quadratic_forms_2

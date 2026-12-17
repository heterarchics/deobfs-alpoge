import Proofs.galois_equivariance_proximity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix NumberField
open E (vector_field_and_frame_conditions)
open W (irreducibility_and_nonzero theta_functoriality)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

def totally_real_idempotent_decomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : data_bundle_almost_complex_lattice_automorphic) (ε : sq_matrix D.n F), irreducibility_and_nonzero D → ε ∈ exists_commute D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ exists_commute D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → sq_matrix D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (irreducibility_and_nonzero D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ theta_functoriality D D₁ (matrix_int_cast ℚ ι) 1 (transpose_relation D₁.L ℤ).det.natAbs ∧
      (transpose_relation D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (transpose_relation D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.commutant_of_lie_element D, ∃ ω' ∈ W.commutant_of_lie_element D₁, matrix_int_cast ℚ ι * ω = ω' * matrix_int_cast ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.commutant_of_lie_element D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * matrix_int_cast F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ exists_commute D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    transpose_relation D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * transpose_relation D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (transpose_relation D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem eq_of_forall_mul_equiv {T : sq_matrix n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem adjoint_transfer_identity {T : sq_matrix n K} {S : sq_matrix m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : sq_matrix m K} {B B' : sq_matrix n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := eq_of_forall_mul_equiv h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem divisibility_preserves {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : is_integer_matrix_shimura_heights_and_zariski_topology d A) : is_integer_matrix_shimura_heights_and_zariski_topology q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem integral_entries_implies {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : is_integer_matrix_shimura_heights_and_zariski_topology d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem integral_entries_implies_det_divisibility {L : structure_alt_jac n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (transpose_relation L ℂ * A) i j)) :
    is_integer_matrix_shimura_heights_and_zariski_topology ((transpose_relation L ℤ).det * d).natAbs A := integral_entries_implies fun i j => by
  have : (transpose_relation L ℂ).adjugate * (transpose_relation L ℂ * A) = (((transpose_relation L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← map_special_matrix_preserved (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem orthogonal_symmetry [CharZero K] (D : data_bundle_almost_complex_lattice_automorphic) {X Y : sq_matrix D.n K} (h : X ∈ exists_commute D.L K) (h' : Y ∈ exists_commute D.L K) : X * Y = Y * X :=
  eigenvector_separation fun x => almost_complex_lattice_automorphic.L.ad_L_injective_char_zero D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec_eq_mul_ad h, ad_mulVec_eq_mul_ad h' x, h' x, ad_mulVec_eq_mul_ad h', h' (X *ᵥ x), ad_mulVec_eq_mul_ad h, mul_assoc])
theorem lattice_preserved_under_map {K' : Type} [Field K'] (f : K →+* K') {L : structure_alt_jac n} {L' : structure_alt_jac m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  linear_combination_of_evaluations _ (by simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by
    rw [mulVec_add, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, ← f_comp_pi_single f, ← map_submodule_by_linear, ← good_filter, ← good_filter, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h]
end

theorem idempotent_extension_to_smaller_motive_approximation_and_galois_equivariance (hA : matrix_quadratic_form_bounds.F.structural_axioms) (hB : totally_real_idempotent_decomposition) : transfer_existence_weight_decomposition_proximity := by
  classical
  refine fun D h_remaining_16 f => ⟨((transpose_relation D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf select_index_from_sum id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : sq_matrix D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, select_index_from_sum i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, quarter_min, dt, ci⟩, one, e1, e2, log_house, om, kl, bounded_of_succ⟩ := hB F D ε h_remaining_16
    (fun y => matrix_eq_of_map_eq (algebraMap F ℂ) (by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, good_filter, hε])) (matrix_eq_of_map_eq (algebraMap F ℂ) (by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, id])) (fun z => ε0 (by rw [z, zero_ring_subsingleton]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (map_mulVecLin_commutes (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← factorial_power_bound_inductive_growth_and_conjugacy_bounds] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_eq_of_map_eq (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have matrix_right_inverse : (transpose_relation D₁.L ℂ).det ≠ 0 := almost_complex_lattice_automorphic.L.M_nonsingular D₁.mem
  obtain ⟨J, insert_erase_image, h_wronskian_commute⟩ : ∃ J, matrix_entries_in_field_weight_decomposition_proximity F J ∧ transpose_relation D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * transpose_relation D.L ℂ :=
    ⟨((transpose_relation D₁.L F)⁻¹ * (Pᵀ * transpose_relation D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← map_special_matrix_preserved (algebraMap F ℂ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_nonsing_inv_cancel_left _ _ (almost_complex_lattice_automorphic.L.M_nonsingular D₁.mem).isUnit, factorial_power_bound_inductive_growth_and_conjugacy_bounds, map_special_matrix_preserved]; rfl⟩
  have fintype_instance : matrix_entries_in_field_weight_decomposition_proximity F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := eq_of_forall_mul_equiv matrix_right_inverse <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← map_special_matrix_preserved (x τ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, h_wronskian_commute, ← map_special_matrix_preserved (algebraMap F ℂ), ← transpose_map, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : fixed_weight_structure) : ∃! τ, τ ∈ Finset.univ.image x ∧ is_vanishing_on_set F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have corrected_q_module_map : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (transpose_relation D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← map_special_matrix_preserved (algebraMap F ℂ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (bounded_of_succ i k).map (algebraMap F ℂ).toIntAlgHom
  have epsilon_param (z) (m : z ∈ F) : ∃ ω ∈ exists_commute D₁.L ℚ, P.map (algebraMap F ℂ) * map_ofReal_formula ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show map_ofReal_formula ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h.2]; rfl⟩
  replace log_house := lattice_preserved_under_map (algebraMap F ℂ) log_house
  replace e1 := (factorial_power_bound_inductive_growth_and_conjugacy_bounds (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * matrix_int_cast ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have j_sigma_mul_epsilon_sigma : J * ε' = J := (adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (transpose_commutes_with_weight_space hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (log_house y) ((almost_complex_lattice_automorphic.L.ad_transpose_anti_commute y).trans (mul_neg _ _).symm) ((almost_complex_lattice_automorphic.L.ad_transpose_anti_commute _).trans (mul_neg _ _).symm)
  have or (σ : fixed_weight_structure) (n : ¬ is_vanishing_on_set F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := epsilon_param z m
    have p : map_ofReal_formula ω * J = z • J := by
      simpa using adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (A := map_ofReal_formula ω) (A' := map_ofReal_formula ω) (B := z • 1) (B' := z • 1) (by simpa using e) (transpose_commutes_with_weight_space (map_mulVecLin_commutes (Rat.castHom ℂ) c)) (by simp)
    have p' : map_ofReal_formula ω * J.map σ = σ z • J.map σ := by
      rw [← reduction_idempotent σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have pair_element : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * matrix_int_cast ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', equiv_symm_approximation_and_galois_equivariance e⟩), Matrix.zero_mul], ← map_invariant_under_equiv (module_tensor_product insert_erase_image fintype_instance) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, j_sigma_mul_epsilon_sigma] at this
  have b_jacobi_identity : J * J' ∈ exists_commute D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, log_house, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have h_main_implication : J * J' * J = J := by rw [Matrix.mul_assoc, pair_element, j_sigma_mul_epsilon_sigma]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [log_house, mulVec_mulVec, pair_element, ad_mulVec_eq_mul_ad hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, pair_element, ad_mulVec_eq_mul_ad hε, ← Matrix.mul_assoc, j_sigma_mul_epsilon_sigma]
  have z0 (D : data_bundle_almost_complex_lattice_automorphic) : 0 < (transpose_relation D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => almost_complex_lattice_automorphic.L.M_nonsingular (R := ℚ) D.mem
    ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (transpose_relation D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (transpose_relation D₁.L ℤ).det.natAbs * ((discr F).natAbs * (transpose_relation D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨quarter_min.1, quarter_min.2.1, quarter_min.2.2.1, quarter_min.2.2.2.1, quarter_min.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), quarter_min.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨pair_element, j_sigma_mul_epsilon_sigma, e1, by rw [Matrix.mul_assoc, e2, j_sigma_mul_epsilon_sigma], b_jacobi_identity, fun ω c => ?_, fun y => ?_⟩, insert_erase_image, fintype_instance,
      divisibility_preserves ?_ (integral_entries_implies_det_divisibility (L := D₁.L) (d := discr F) fun i j => ?_), divisibility_preserves ?_ (integral_entries_implies_det_divisibility corrected_q_module_map), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (transpose_relation D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← h_main_implication, ← Matrix.mul_assoc, orthogonal_symmetry D₁ c b_jacobi_identity, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, j_sigma_mul_epsilon_sigma]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← ad_mulVec_eq_mul_ad b_jacobi_identity, mulVec_mulVec, h_main_implication]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_wronskian_commute, ← almost_complex_lattice_automorphic.L.ad_trace_form_symmetric, ← transpose_mul]; exact corrected_q_module_map j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure

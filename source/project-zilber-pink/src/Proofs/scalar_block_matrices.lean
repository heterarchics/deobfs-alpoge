import Proofs.lie_subalgebra_height
import Proofs.frame_lie_height_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds)
open bilinear_form_shift_operator (commutant_of_J map_int_to_rat)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def is_morphism_data {R : Type} [CommRing R] (c : R) (A : matrix_over (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem is_morphism_data.mul {R : Type} [CommRing R] {c d : R} {A B : matrix_over (g + r) R} (a : is_morphism_data c A) (b : is_morphism_data d B) : is_morphism_data (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem is_morphism_data.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : matrix_over (g + r) R} (a : is_morphism_data c A) :
    is_morphism_data (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem is_scalar_block_of_rat_to_int {c : ℚ} {A : matrix_over (g + r) ℤ} (a : is_morphism_data c (map_int_to_rat A)) : is_morphism_data c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem iterate_scalar_block {σ} {T T' : triplet_structure (g + r)} {u} (mk : compatible_isomorphism_structure σ T T' u) (N : ℕ) : is_morphism_data 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def scalar_block_submodule (g r : ℕ) : Submodule ℚ (matrix_over (g + r) ℚ) where
  carrier := {A | ∃ c, is_morphism_data c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem transpose_J_mulVec_low {R : Type} [CommRing R] (A : matrix_over (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem eigenvalue_iff_scalar_block {R : Type} [CommRing R] {A B : matrix_over (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ is_morphism_data c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : matrix_over (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← transpose_J_mulVec_low B, ← transpose_J_mulVec_low (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem block_mul_decomposition {R : Type} [CommRing R] {A B : matrix_over (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : is_morphism_data d B) : submatrix_top_left_sum_type (A * B) = submatrix_top_left_sum_type A * submatrix_top_left_sum_type B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [submatrix_top_left_sum_type, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem symplectic_conjugation_preserves_structure {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem lie_algebra_finrank_le {G : ℕ} {u u' : ℕ → matrix_over G ℤ} {𝔩 coset_elem : Lie G} (h : ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1)
    (hc : perm_agreeing_below u (approx_star 𝔩) (approx_star coset_elem)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ coset_elem := by
  have h1 := equiv_iff_mod_n_matrix_eq.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← gaussian_sum_period_domain.T.lie_lattice_mod_N_cardinality two_pos, ← gaussian_sum_period_domain.T.lie_lattice_mod_N_cardinality two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨gamma_existence_2 2 (u 2) * x * gamma_existence_2 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show gamma_existence_2 2 B = gamma_existence_2 2 (u 2) * gamma_existence_2 2 A * gamma_existence_2 2 (u' 2) from ?_⟩
      rw [← map_mul, equiv_iff_mod_n_matrix_eq.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => gamma_existence_2 2 (u' 2) * z.1 * gamma_existence_2 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (gamma_existence_2 2 (u' 2)) (gamma_existence_2 2 (u 2)), mul_one] using this)

def centralizer_submodule_lie_algebra_height_and_submodule (τ : triplet_structure g) : Submodule ℚ (matrix_over g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (approx_star (matrix_quadratic_form_bounds.minimal_sub_object τ)))

theorem submodule_decomposition_mod_l {G L : ℕ} {W : Submodule ℚ (matrix_over G ℚ)} {x y : matrix_over G ℤ} (h : map_int_to_rat y ∈ W) (e : gamma_existence_2 L x = gamma_existence_2 L y) {t : matrix_over G ℚ}
    (ht : t = map_int_to_rat x) : ∃ w ∈ W, ∃ z, t = w + map_int_to_rat ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 (equiv_iff_mod_n_matrix_eq.2 e)
  exact ⟨_, h, z, ht.trans (bilinear_form_shift_operator.map_add_compat _ _)⟩

theorem ring_conjugate_commutator_identity {R : Type} [Ring R] {U V A Y Z W : R} (i_two_ge_one : V * U = 1) (inv_gamma_mul_eq_one : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + inv_gamma_mul_eq_one * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * i_two_ge_one * (A * V) + c1 * V + W * inv_gamma_mul_eq_one

theorem ring_conjugate_scalar_identity {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (inv_gamma_mul_eq_one : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← inv_gamma_mul_eq_one, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem symplectic_reduction_mod_L {σ} {T T' : triplet_structure (g + r)} {u} (mk : compatible_isomorphism_structure σ T T' u) {L : ℕ} (h : 0 < L) {V A : matrix_over (g + r) ℤ}
    (i_two_ge_one : gamma_existence_2 L V * gamma_existence_2 L (u L) = 1) (sp : anti_commutes_with_J (omega_is_good A)) : ∃ k : ℤ, (k • gamma_existence_2 L V)ᵀ * J _ _ = J _ _ * gamma_existence_2 L (u L) ∧
      gamma_existence_2 L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = gamma_existence_2 L 0 := by
  have ring_hom_common_zero : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := gaussian_sum_period_domain.T.intEmbed_injective (by
    rw [gaussian_sum_period_domain.T.int_to_rat_add, gaussian_sum_period_domain.T.int_to_rat_mul, gaussian_sum_period_domain.T.int_to_rat_mul, gaussian_sum_period_domain.T.intEmbed_symplectic_form]
    exact sp.trans (map_zero bilinear_form_shift_operator.int_matrix_to_rat_matrix_bilinear_form_shift_operator).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : gamma_existence_2 L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : matrix_over (g + r) ℤ, gamma_existence_2 L yᵀ = (gamma_existence_2 L y)ᵀ := fun _ => rfl
  have := congrArg (gamma_existence_2 L) ring_hom_common_zero
  simp only [equiv_iff_mod_n_matrix_eq, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, symplectic_conjugation_preserves_structure (J_squared _ _) hk i_two_ge_one this⟩

theorem char_poly_reduction_multiplicative {σ} {T T' : triplet_structure (g + r)} {u} (mk : compatible_isomorphism_structure σ T T' u) {L : ℕ} (h : 0 < L) {V A : matrix_over (g + r) ℤ}
    (i_two_ge_one : gamma_existence_2 L V * gamma_existence_2 L (u L) = 1) (hV : is_morphism_data 1 V) (p : is_block_upper_triangular (omega_is_good A)) {d : ℤ} (hA : is_morphism_data d A) :
    gamma_existence_2 L (submatrix_top_left_sum_type (u L)) * gamma_existence_2 L (submatrix_top_left_sum_type V) = 1 ∧ gamma_existence_2 L (submatrix_top_left_sum_type (u L * A * V)) = gamma_existence_2 L (submatrix_top_left_sum_type (u L)) * (gamma_existence_2 L (submatrix_top_left_sum_type A) * gamma_existence_2 L (submatrix_top_left_sum_type V)) := by
  obtain ⟨k, s1, -⟩ := symplectic_reduction_mod_L mk h i_two_ge_one p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (eigenvalue_iff_scalar_block s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(block_mul_decomposition lo r').symm.trans ((congrArg submatrix_top_left_sum_type (mul_eq_one_comm.1 i_two_ge_one)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show submatrix_top_left_sum_type A * submatrix_top_left_sum_type V = submatrix_top_left_sum_type (A * V) from gaussian_sum_period_domain.T.intEmbed_injective ((gaussian_sum_period_domain.T.int_to_rat_mul _ _).trans
    ((congrArg submatrix_top_left_sum_type (gaussian_sum_period_domain.T.int_to_rat_mul _ _)).trans (block_mul_decomposition hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg submatrix_top_left_sum_type (map_mul (gamma_existence_2 L) _ _)).trans (block_mul_decomposition lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem integral_point_approximation_lie_algebra_height_and_submodule_3 (f : Frame) {σ} {τ τ' : triplet_structure g} {u} (mk : is_Galois_equivariant_pair σ τ τ' u) {𝔩 coset_elem} (hl : reduction_data_lie_adjugation_intertwining 𝔩 τ) (hl' : reduction_data_lie_adjugation_intertwining coset_elem τ')
    {a : matrix_over g ℤ} (h : ∃ b ∈ 𝔩, omega_is_good a - b ∈ commutant_of_J (-cast_to_complex τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, map_int_to_rat y ∈ coset_elem.toSubmodule ⊔ centralizer_submodule_lie_algebra_height_and_submodule τ' ∧
      ∀ V, gamma_existence_2 L (u L) * V = 1 → (m : ℤ) • (gamma_existence_2 L (u L) * (gamma_existence_2 L a * V)) = gamma_existence_2 L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator b
  obtain ⟨𝔨, t, action_preserves_C, -, -, le, -⟩ := (f.lie_lattice_transfer g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.field_descent_valuation_4 g 𝔨 _).2 t).2.2 coset_elem _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, gaussian_sum_period_domain.T.integral_form_monotone (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, semiconj_submodule⟩, a3⟩ := f.symplectic_inverse g σ _ _ _ mk
  obtain ⟨φ, span_of_algebra_map_image, homogeneous_dynamical_system⟩ := a3 (omega_is_good ((m : ℤ) • a - B)) (by
    rw [gaussian_sum_period_domain.T.int_to_rat_sub, gaussian_sum_period_domain.T.int_to_rat_smul, show omega_is_good B = _ from hB.symm, Int.cast_natCast, ← smul_sub, gaussian_sum_period_domain.T.toR_map_smul,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := scalar_multiple_transfer mk.galois_equivariant_pair_implies_approx_sequence semiconj_submodule span_of_algebra_map_image
  refine ⟨m, m0, fun L h_zero_smul => ?_⟩
  obtain ⟨B', h1, c1⟩ := action_preserves_C L h_zero_smul B (show map_int_to_rat B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L h_zero_smul
  simp only [equiv_iff_mod_n_matrix_eq, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (ring_conjugate_scalar_identity hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [bilinear_form_shift_operator.map_add_compat]
  exact Submodule.add_mem_sup (kl h1) ((centralizer_commutation_characterization f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ homogeneous_dynamical_system).trans (mul_neg _ _).symm)))

theorem lie_algebra_containment_under_extension (x : Ext) {σ} {T T' : triplet_structure (g + r)} {u} (mk : compatible_isomorphism_structure σ T T' u) {𝔲 : Sub r} (witt_trunc_lift : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) :
    perm_agreeing_below u (approx_star (lie_subalgebra_construction 𝔲 T)) (approx_star (lie_subalgebra_construction 𝔲 T')) := by
  obtain ⟨u', mk', inv_apply_2⟩ := ((x.p_adic_main_theorem.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (frame_implies_comprehensive_lie_solution x.fr g _ mk.pure.src).2.2.1
  obtain ⟨coset_elem, hl'⟩ := (frame_implies_comprehensive_lie_solution x.fr g _ mk.pure.tgt).2.2.1
  replace inv_apply_2 : ∀ L, 0 < L → gamma_existence_2 L (u' L) * gamma_existence_2 L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using equiv_iff_mod_n_matrix_eq.1 (inv_apply_2 L h)
  intro N triangular_action_conditions A hA
  obtain ⟨p, co, en⟩ := (membership_in_ideal_characterization x mk.src witt_trunc_lift hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, is_morphism_data d A := p.2.elim fun c hc => ⟨_, is_scalar_block_of_rat_to_int ((eigenvalue_iff_scalar_block (A := -map_int_to_rat A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (approx_star (lie_subalgebra_construction 𝔲 T')) fun y H => by
    have derivation_expansion : anti_commutes_with_J y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L h_zero_smul => submodule_decomposition_mod_l (map_zero bilinear_form_shift_operator.int_matrix_to_rat_matrix_bilinear_form_shift_operator)
        (symplectic_reduction_mod_L mk h_zero_smul (inv_apply_2 L h_zero_smul) p.1).choose_spec.2 (by
          clear * -
          rw [bilinear_form_shift_operator.map_add_compat, bilinear_form_shift_operator.mul_integral_extension_automorphism_2 _ (J _ ℤ), bilinear_form_shift_operator.mul_integral_extension_automorphism_2 (J _ ℤ), show map_int_to_rat (J _ ℤ) = _ from gaussian_sum_period_domain.T.intEmbed_symplectic_form, Nat.cast_one, one_smul]
          rfl)
    refine (membership_in_ideal_characterization x mk.tgt witt_trunc_lift hl' y).2 ⟨derivation_expansion, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (scalar_block_submodule g r) 1 one_pos fun L h_zero_smul => submodule_decomposition_mod_l (L := L) (W := scalar_block_submodule g r)
        ⟨_, (((iterate_scalar_block mk L).mul row).mul (iterate_scalar_block mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (eigenvalue_iff_scalar_block ((eq_neg_of_add_eq_zero_left derivation_expansion).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, one_point_weighted_sum_probabilistic_independence_bounds⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (combined_lie_algebra 𝔲 T').toSubmodule m m0 fun L h_zero_smul => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.p_adic_main_theorem.2.2 g r _ _ _ _ 𝔲 mk' witt_trunc_lift).2 L h_zero_smul Z (Set.mem_of_eq_of_mem one_point_weighted_sum_probabilistic_independence_bounds.symm
        ⟨(combined_lie_algebra 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.p_adic_main_theorem.2.2 g r _ _ _ _ 𝔲 mk witt_trunc_lift).2 L h_zero_smul (A * Y₀ - Y₀ * A) (by
        rw [gaussian_sum_period_domain.T.int_to_rat_sub, gaussian_sum_period_domain.T.int_to_rat_mul, gaussian_sum_period_domain.T.int_to_rat_mul]; exact co _ h0)
      refine submodule_decomposition_mod_l (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [equiv_iff_mod_n_matrix_eq, map_mul, map_sub] at c0 c1 ⊢
        exact ring_conjugate_commutator_identity (inv_apply_2 L h_zero_smul) (mul_eq_one_comm.1 (inv_apply_2 L h_zero_smul)) c0 c1
      · clear * - one_point_weighted_sum_probabilistic_independence_bounds
        change _ = omega_is_good _
        rw [gaussian_sum_period_domain.T.int_to_rat_sub, gaussian_sum_period_domain.T.int_to_rat_mul _ Z, gaussian_sum_period_domain.T.int_to_rat_mul Z, show omega_is_good Z = _ from one_point_weighted_sum_probabilistic_independence_bounds.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := integral_point_approximation_lie_algebra_height_and_submodule_3 x.fr mk.pure hl hl' (a := submatrix_top_left_sum_type A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨submatrix_top_left_sum_type, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (coset_elem.toSubmodule ⊔ centralizer_submodule_lie_algebra_height_and_submodule (delta_i T')) m m0 fun L h_zero_smul => (h L h_zero_smul).elim fun y h =>
          have q := char_poly_reduction_multiplicative mk h_zero_smul (inv_apply_2 L h_zero_smul) (iterate_scalar_block mk' L) p row
          submodule_decomposition_mod_l (x := (m : ℤ) • submatrix_top_left_sum_type (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (gaussian_sum_period_domain.T.int_to_rat_smul m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((centralizer_commutation_characterization x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N triangular_action_conditions
  refine ⟨y, hy, equiv_iff_mod_n_matrix_eq.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← equiv_iff_mod_n_matrix_eq.1 c1, map_mul, map_mul, ← equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence N _ (by positivity) d),
    ← equiv_iff_mod_n_matrix_eq.1 (mk'.galois_equivariant_pair_implies_approx_sequence N _ (by positivity) d), mul_assoc _ (gamma_existence_2 N (u' N)), inv_apply_2 N triangular_action_conditions, mul_one]

theorem ext_implies_equal_rank_conjugation : ext_implies_lie_algebra_height_and_submodule_10 := fun x _ g r σ T T' u 𝔲 mk witt_trunc_lift => by
  obtain ⟨u', mk', inv_apply_2⟩ := ((x.p_adic_main_theorem.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, i_component_plus⟩ := ((x.p_adic_main_theorem.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(lie_algebra_finrank_le inv_apply_2 (lie_algebra_containment_under_extension x mk witt_trunc_lift)).antisymm (lie_algebra_finrank_le i_component_plus (lie_algebra_containment_under_extension x mk' witt_trunc_lift)), lie_algebra_containment_under_extension x mk witt_trunc_lift⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule

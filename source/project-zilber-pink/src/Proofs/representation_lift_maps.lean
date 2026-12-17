import Proofs.descent_approximation_lift
import Proofs.exp_local_factorization
import Proofs.denominator_bound_matrix
import Proofs.matrix_entry_bound_powers

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4
open Matrix Finset NormedSpace Filter Topology
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by section_data theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound map_int_to_rat admissible_automorphism quaternion_structure contraction_condition_matrix_determinant_diophantine_approximation)
open matrix_determinant_diophantine_approximation.A
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A B : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {g h : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ}

variable (ρ) in
def continuous_linear_map_pi_proj : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℝ := Fintype.linearCombination ℝ fun k => over_morphism_component_properties (ρ k)
theorem rho_linear_map_apply : linear_map_from_basis ρ x = continuous_linear_map_pi_proj ρ x := rfl
theorem rational_to_real_embedding_preserves (c : sq_matrix m ℚ) : over_morphism_component_properties c = rat_matrix_to_real_matrix c := rfl
theorem representation_map_on_linear_combination (x : vec_2 D.n ℚ) : over_morphism_component_properties (∑ k, x k • ρ k) = linear_map_from_basis ρ (int_to_rat_coe x) :=
  (map_sum rat_matrix_to_real_matrix _ _).trans (sum_congr rfl fun _ _ => (map_smul rat_matrix_to_real_matrix _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem representation_map_on_basis_vector (k : Fin D.n) : linear_map_from_basis ρ (Pi.single k 1) = over_morphism_component_properties (ρ k) := by simp [rho_linear_map_apply, continuous_linear_map_pi_proj]
theorem representation_image_in_submodule {W : Submodule ℝ (sq_matrix m ℝ)} (h : ∀ k, over_morphism_component_properties (ρ k) ∈ W) (x) : linear_map_from_basis ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem lift_one_eq_one : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem lift_mul_reflection_lift_homomorphism (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem commute_with_adjoin_element {R : Type} [CommRing R] {c α b : sq_matrix m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem connected_group_induction {S : Set (sq_matrix D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ height_growth_structure D) (o : 1 ∈ S) {O : Set (vec_2 D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : sq_matrix D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (implies_central_idempotent_decomposition (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (Z_satisfies_relation hO))] with h v w
  obtain ⟨x, a, b⟩ := w (implies_central_idempotent_decomposition (subgroup_closed_under_mul (l v) (subgroup_closed_under_inv (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem representation_preserves_commutator_commuting_element_lifts (x y : vec_2 D.n ℝ) : linear_map_from_basis ρ (ad D.L ℝ x *ᵥ y) = linear_map_from_basis ρ x * linear_map_from_basis ρ y - linear_map_from_basis ρ y * linear_map_from_basis ρ x := by
  have h : ∀ i j, over_morphism_component_properties (ρ i) * over_morphism_component_properties (ρ j) - over_morphism_component_properties (ρ j) * over_morphism_component_properties (ρ i) = ∑ k, (D.L.c i k j : ℝ) • over_morphism_component_properties (ρ k) := fun i j => by
    simpa only [rational_to_real_embedding_preserves, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg rat_matrix_to_real_matrix (p.lie i j).1
  simp only [linear_map_from_basis, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem anti_schur_relation : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem anti_schur_for_a : (over_morphism_component_properties a)ᵀ * over_morphism_component_properties ψ = -(over_morphism_component_properties ψ * over_morphism_component_properties a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, matrix_rat_to_real_transpose_commutes, rational_to_real_embedding_preserves] using congrArg rat_matrix_to_real_matrix p.cm.2.2.1)
theorem anti_schur_for_representation (x : vec_2 D.n ℝ) : (linear_map_from_basis ρ x)ᵀ * over_morphism_component_properties ψ = -(over_morphism_component_properties ψ * linear_map_from_basis ρ x) := by
  simp only [linear_map_from_basis, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, matrix_rat_to_real_transpose_commutes, rational_to_real_embedding_preserves] using congrArg rat_matrix_to_real_matrix (p.lie k k).2.1))
theorem commute_representation_with_a (x : vec_2 D.n ℝ) : Commute (linear_map_from_basis ρ x) (over_morphism_component_properties a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm rat_matrix_to_real_matrix) _
theorem psi_is_unit : IsUnit (over_morphism_component_properties ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map rat_matrix_to_real_matrix
theorem lift_inv_x (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (psi_is_unit p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem commute_with_z_from_a_and_rho {c : sq_matrix m ℝ} (u : Commute c (over_morphism_component_properties a)) (v : Commute c (linear_map_from_basis ρ y)) : Commute c (shifted_vector_descent_approximation_framework ρ z y) :=
  (v.smul_right _).add_right (commute_with_adjoin_element u p.cm.2.2.2.2.2.1)
theorem lift_intertwines_action (u : Lift ρ ψ a g A) (y : vec_2 D.n ℝ) : A * shifted_vector_descent_approximation_framework ρ z y = shifted_vector_descent_approximation_framework ρ z (g *ᵥ y) * A := by
  simp only [shifted_vector_descent_approximation_framework, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, commute_with_adjoin_element u.2.1 p.cm.2.2.2.2.2.1]
theorem lift_of_exponential (x : vec_2 D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (linear_map_from_basis ρ x)) := by
  have i := L.exp_delta_mul_exp_neg_delta (linear_map_from_basis ρ x)
  refine ⟨?_, (commute_representation_with_a p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (linear_map_from_basis ρ x)ᵀ = over_morphism_component_properties ψ * -linear_map_from_basis ρ x * (over_morphism_component_properties ψ)⁻¹ by
      rw [mul_neg, ← anti_schur_for_representation p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (psi_is_unit p))], Matrix.exp_conj _ _ (psi_is_unit p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (psi_is_unit p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-linear_map_from_basis ρ x) * linear_map_from_basis ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (linear_map_from_basis ρ x) = linear_map_from_basis ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.ode_submodule_invariance (linear_map_from_basis ρ x) (φ := fun s : ℝ => linear_map_from_basis ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (continuous_linear_map_pi_proj ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (linear_map_from_basis ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (representation_preserves_commutator_commuting_element_lifts p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem every_group_element_has_lift : ∀ h ∈ height_growth_structure D, ∃ A, Lift ρ ψ a h A := connected_group_induction isPreconnected_connectedComponentIn subset_rfl one_mem_central_idempotent_decomposition univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, lift_mul_reflection_lift_homomorphism (lift_of_exponential p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (L.exp_delta_mul_exp_neg_delta (ad D.L ℝ x)), one_mul] using lift_mul_reflection_lift_homomorphism (lift_of_exponential p (-x)) u⟩⟩) ⟨1, lift_one_eq_one⟩
variable (ρ z) in
omit p in
abbrev rotated_exponential (y : vec_2 D.n ℝ) : sq_matrix m ℝ := exp ((Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y)
theorem relation_transfer_on_X (hy : y ∈ D.X) (k : transcendence_setup_transcendence_approximation_main ρ ψ z y) (hx : x ∈ D.X) : transcendence_setup_transcendence_approximation_main ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := exists_g_properties hx hy
  have u := lift_of_exponential p v
  obtain ⟨i, j, -⟩ := lift_inv_x p u
  generalize exp (linear_map_from_basis ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (over_morphism_component_properties ψ * rotated_exponential ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [rotated_exponential, ← mul_one (shifted_vector_descent_approximation_framework ρ z _), ← j, ← mul_assoc (shifted_vector_descent_approximation_framework ρ z _), ← lift_intertwines_action p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem commute_with_rotated_exponential {c : sq_matrix m ℝ} (u : Commute c (over_morphism_component_properties a)) (v : Commute c (linear_map_from_basis ρ y)) : Commute c (rotated_exponential ρ z y) :=
  ((commute_with_z_from_a_and_rho p u v).smul_right _).exp_right
theorem rho_commutes_with_rotated_exponential (hy : y ∈ D.X) (v : vec_2 D.n ℝ) : linear_map_from_basis ρ v * rotated_exponential ρ z y = rotated_exponential ρ z y * linear_map_from_basis ρ (L.left_mult_conjugation D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.X_mem_domain_of_L hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y * continuous_linear_map_pi_proj ρ u - continuous_linear_map_pi_proj ρ u * (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y = Real.pi • continuous_linear_map_pi_proj ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← rho_linear_map_apply, shifted_vector_descent_approximation_framework, representation_preserves_commutator_commuting_element_lifts p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, commute_with_adjoin_element (commute_representation_with_a p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => continuous_linear_map_pi_proj ρ v + (1 + Real.cos (Real.pi * s)) • continuous_linear_map_pi_proj ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • continuous_linear_map_pi_proj ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • continuous_linear_map_pi_proj ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • continuous_linear_map_pi_proj ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y * φ s - φ s * (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (continuous_linear_map_pi_proj ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y)) * φ 1 * exp ((Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.ode_submodule_invariance _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, rho_linear_map_apply, rho_linear_map_apply, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.exp_delta_mul_exp_neg_delta, one_mul]
theorem foldr_delta_preserves_ideal : rotated_exponential ρ z y ∈ Algebra.adjoin ℝ (rat_matrix_to_real_matrix '' insert a (Set.range ρ)) := by
  have k : rat_matrix_to_real_matrix '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (rat_matrix_to_real_matrix '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (rat_matrix_to_real_matrix '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (representation_image_in_submodule (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : transcendence_setup_transcendence_approximation_main ρ ψ z y) (s : ∀ c : sq_matrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem no_proper_invariant_submodule_commuting_element_lifts (W : Submodule ℚ (vec_2 m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  invariant_submodule_trivial (anti_schur_relation p) p.cm.1 (foldr_delta_preserves_ideal p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem centralizer_in_adjoin (h : A * over_morphism_component_properties a = over_morphism_component_properties a * A) : A ∈ Algebra.adjoin ℝ (rat_matrix_to_real_matrix '' insert a (Set.range ρ)) :=
  dual_basis_reconstruct_integer_matrix (anti_schur_relation p) p.cm.1 (foldr_delta_preserves_ideal p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem double_centralizer_in_adjoin_singleton (u : A * over_morphism_component_properties a = over_morphism_component_properties a * A) (v : ∀ x, A * linear_map_from_basis ρ x = linear_map_from_basis ρ x * A) : A ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} :=
  centralizing_element_in_submodule (W := (Algebra.adjoin ℝ {over_morphism_component_properties a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {over_morphism_component_properties a}).restrictScalars ℚ).comap rat_matrix_to_real_matrix) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [representation_map_on_basis_vector, rational_to_real_embedding_preserves] using v (Pi.single i 1)⟩))

end almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4

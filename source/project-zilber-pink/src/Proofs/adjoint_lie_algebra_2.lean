import Proofs.admissible_action_growth

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.B
open Matrix Complex automorphic_forms Finset
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem matrix_bilinear_form_injective {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem commutator_x {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def ad_linear_map_simultaneous_diagonalization_lie : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_linear_map (x : Fin n → R) : ad L R x = ad_linear_map_simultaneous_diagonalization_lie L R x := rfl

theorem ad_antisymmetry_lie_algebra_adjoint_properties (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  commutator_x _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_antisymmetric_simultaneous_diagonalization_lie (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem ad_trace_bilinear_form (x y : Fin n → R) : x ⬝ᵥ transpose_relation L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, transpose_relation L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [transpose_relation, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ad_trace_form_symmetric : (transpose_relation L R)ᵀ = transpose_relation L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem ad_antisymmetry_simultaneous_diagonalization_lie (x : Fin n → R) : (ad L R x)ᵀ * transpose_relation L R + transpose_relation L R * ad L R x = 0 := matrix_bilinear_form_injective fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form,
    ad_antisymmetry_lie_algebra_adjoint_properties, ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev gl_int_to_matrix_R (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem gl_int_to_matrix_R_mul (γ δ : GL (Fin n) ℤ) : gl_int_to_matrix_R R (γ * δ) = gl_int_to_matrix_R R γ * gl_int_to_matrix_R R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem gl_int_to_matrix_R_one : gl_int_to_matrix_R R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem gl_int_to_matrix_R_inv (γ : GL (Fin n) ℤ) : gl_int_to_matrix_R R γ * gl_int_to_matrix_R R γ⁻¹ = 1 ∧ gl_int_to_matrix_R R γ⁻¹ * gl_int_to_matrix_R R γ = 1 :=
  ⟨by rw [← gl_int_to_matrix_R_mul, mul_inv_cancel, gl_int_to_matrix_R_one], by rw [← gl_int_to_matrix_R_mul, inv_mul_cancel, gl_int_to_matrix_R_one]⟩

theorem ad_int_equivariance {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) (x : Fin n → R) :
    gl_int_to_matrix_R R γ * ad L R x = ad L R (gl_int_to_matrix_R R γ *ᵥ x) * gl_int_to_matrix_R R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, gl_int_to_matrix_R R γ * ad_linear_map_simultaneous_diagonalization_lie L R (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L R (gl_int_to_matrix_R R γ *ᵥ Pi.single i 1) * gl_int_to_matrix_R R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * gl_int_to_matrix_R R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem ad_conjugation_by_int {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) (x : Fin n → R) :
    ad L R (gl_int_to_matrix_R R γ *ᵥ x) = gl_int_to_matrix_R R γ * ad L R x * gl_int_to_matrix_R R γ⁻¹ := by rw [ad_int_equivariance h, mul_assoc, (gl_int_to_matrix_R_inv γ).1, mul_one]

theorem M_invariant_under_int_symplectic {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) : (gl_int_to_matrix_R R γ)ᵀ * transpose_relation L R * gl_int_to_matrix_R R γ = transpose_relation L R := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ad_conjugation_by_int h u, mul_assoc,
    ad_conjugation_by_int h v, ← mul_assoc (gl_int_to_matrix_R R γ⁻¹), ← mul_assoc (gl_int_to_matrix_R R γ⁻¹), (gl_int_to_matrix_R_inv γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (gl_int_to_matrix_R_inv γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem M_nonsingular (h : J₀ ∈ special_mu_set L) : (transpose_relation L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (transpose_relation L S).det = ((transpose_relation L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem ad_trivial_kernel (h : J₀ ∈ special_mu_set L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (M_nonsingular h) (funext fun i => by
    have := ad_trace_bilinear_form (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : group_action_separation_structure L J₀ g m)

variable (R) in
def continuous_linear_map_pi_proj : (Fin n → R) →ₗ[R] matrix_over g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def low_level_map_evaluation_maps_and_complement_decomposition_3 : (Fin m → R) →ₗ[R] matrix_over g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem rho_linear_map_apply (x : Fin n → R) : continuous_linear_map_pi_proj R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem z_linear_map_apply (x : Fin m → R) : low_level_map_evaluation_maps_and_complement_decomposition_3 R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem card_eq_double (x : Fin n → ℝ) : c.matrix_update_algebra_hom x = (2 : ℝ) • continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c c.t := rfl

theorem rho_linear_map_injective : Function.Injective (continuous_linear_map_pi_proj R c) := by
  have a : LinearIndependent ℚ fun i (p : fin_g_coproduct g × fin_g_coproduct g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem rho_map_preserves_commutator (x y : Fin n → R) : continuous_linear_map_pi_proj R c (ad L R x *ᵥ y) = continuous_linear_map_pi_proj R c x * continuous_linear_map_pi_proj R c y - continuous_linear_map_pi_proj R c y * continuous_linear_map_pi_proj R c x :=
  commutator_x _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem rho_z_commute (w : Fin m → R) (x : Fin n → R) : Commute (low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) (continuous_linear_map_pi_proj R c x) := by
  rw [z_linear_map_apply, rho_linear_map_apply]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.exists_commute k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem z_map_self_commute (w w' : Fin m → R) : Commute (low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) (low_level_map_evaluation_maps_and_complement_decomposition_3 R c w') := by
  rw [z_linear_map_apply, z_linear_map_apply]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.exists_commute k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem commutator_product_antisymmetry (x y : Fin n → R) (w w' : Fin m → R) : (continuous_linear_map_pi_proj R c x + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) * (continuous_linear_map_pi_proj R c y + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w') -
    (continuous_linear_map_pi_proj R c y + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w') * (continuous_linear_map_pi_proj R c x + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) = continuous_linear_map_pi_proj R c (ad L R x *ᵥ y) := by
  simp only [rho_map_preserves_commutator, add_mul, mul_add, (rho_z_commute c w y).eq, (rho_z_commute c w' x).eq, (z_map_self_commute c w w').eq]
  abel

theorem injectivity_of_decomposition (h : J₀ ∈ special_mu_set L) {x y : Fin n → R} {A B : matrix_over g R} (a : ∀ u, Commute A (continuous_linear_map_pi_proj R c u))
    (b : ∀ u, Commute B (continuous_linear_map_pi_proj R c u)) (e : continuous_linear_map_pi_proj R c x + A = continuous_linear_map_pi_proj R c y + B) : x = y := by
  refine sub_eq_zero.1 (ad_trivial_kernel h (matrix_bilinear_form_injective fun u v => congrArg _ (rho_linear_map_injective c ?_)))
  rw [rho_map_preserves_commutator, zero_mulVec, map_zero, map_sub, show continuous_linear_map_pi_proj R c x - continuous_linear_map_pi_proj R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem embed_rational_commutes_with_toR (x : Fin n → ℚ) : toR (continuous_linear_map_pi_proj ℚ c x) = continuous_linear_map_pi_proj ℝ c fun i => x i := by
  ext p q; simp [toR, continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem embed_weight_rational_commutes_with_toR (x : Fin m → ℚ) : toR (low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c x) = low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c fun i => x i := by
  ext p q; simp [toR, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toR_map_add (A B : matrix_over g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem rational_algebra_membership_characterization (A : matrix_over g ℚ) : A ∈ c.h_lift_zmod ↔ ∃ x w, A = continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (continuous_linear_map_pi_proj ℚ c).range ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (commutator_product_antisymmetry c x y w w').symm⟩ }
    have : c.h_lift_zmod ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [rho_linear_map_apply, z_linear_map_apply]
    exact add_mem (sum_mem fun i _ => c.h_lift_zmod.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.h_lift_zmod.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem toR_mem_span_toR (Y : matrix_over g ℝ) : Y ∈ real_span_lie c.h_lift_zmod ↔ ∃ x w, Y = continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : real_span_lie c.h_lift_zmod ≤ (continuous_linear_map_pi_proj ℝ c).range ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (rational_algebra_membership_characterization c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (embed_rational_commutes_with_toR c x).symm⟩, _, ⟨_, (embed_weight_rational_commutes_with_toR c w).symm⟩, (toR_map_add _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [rho_linear_map_apply, z_linear_map_apply]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem phi_maps_into_subfield (x : Fin n → ℝ) : c.matrix_update_algebra_hom x ∈ real_span_lie c.h_lift_zmod := (toR_mem_span_toR c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem embed_injective_lie_algebra_adjoint_properties : Function.Injective c.matrix_update_algebra_hom := fun x y h =>
  rho_linear_map_injective c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem commutator_embed_times_decomposed (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.matrix_update_algebra_hom x * (continuous_linear_map_pi_proj ℝ c y + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) - (continuous_linear_map_pi_proj ℝ c y + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) * c.matrix_update_algebra_hom x =
    (2 : ℝ) • continuous_linear_map_pi_proj ℝ c (ad L ℝ x *ᵥ y) := by
  rw [card_eq_double, ← map_smul, commutator_product_antisymmetry, ad_eq_linear_map, map_smul, smul_mulVec, map_smul, ad_eq_linear_map]
theorem commutator_embed_embed (x y : Fin n → ℝ) : c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c y - continuous_linear_map_pi_proj ℝ c y * c.matrix_update_algebra_hom x = (2 : ℝ) • continuous_linear_map_pi_proj ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using commutator_embed_times_decomposed c x y 0

theorem closure_is_subalgebra (choice_cp_log_q_bound : analytic_coordinate_subalgebra) : matrix_quadratic_form_bounds.anti_commuting_with_J c.h_lift_zmod := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (choice_cp_log_q_bound g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.h_symplectic_condition i), (h1 _).2 (c.ring_hom_common_zero i)]) h)

theorem tau_relation_holds (l1 : inverse_sq_list) : c.morphism_compatibility_structure c.τ₀ J₀ :=
  ⟨⟨c.mem, _, phi_maps_into_subfield c J₀, c.cast_to_complex⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.cast_to_complex).symm⟩
theorem tau_relation_implies (l1 : inverse_sq_list) {τ : triplet_structure g} {x : Fin n → ℝ} (h : τ ∈ symm_implies g) (e : cast_to_complex τ = c.matrix_update_algebra_hom x) : c.morphism_compatibility_structure τ x :=
  ⟨⟨h, _, phi_maps_into_subfield c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem good_filter (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) : good_sequence_properties c.h_lift_zmod τ := ⟨h.1.1, closure_is_subalgebra c choice_cp_log_q_bound, h.2 ▸ phi_maps_into_subfield c x⟩

theorem intersection_equals_adjoint_range (l1 : inverse_sq_list) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) :
    real_span_lie c.h_lift_zmod ⊓ mono_order τ = (ad L ℝ x).mulVecLin.range.map (continuous_linear_map_pi_proj ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have analytic : ∀ A, A ∈ mono_order τ ↔ cast_to_complex τ * A + A * cast_to_complex τ = 0 := fun A => Iff.rfl
  rw [h.2] at s analytic
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (toR_mem_span_toR c A).1 a
    have e1 := commutator_embed_times_decomposed c x y w
    have e2 := commutator_embed_embed c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((analytic A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(toR_mem_span_toR c _).2 ⟨_, 0, ((congrArg _ (map_zero (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c))).trans (add_zero _)).symm⟩,
      ((mono_order τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((analytic _).2 ?_)⟩
    rw [mulVecLin_apply, ← commutator_embed_embed, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (continuous_linear_map_pi_proj ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem ext_galois_basis (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) : frame_rank_factorization := fun g n m L J₀ c h => ⟨good_filter choice_cp_log_q_bound (tau_relation_holds c l1), tau_relation_holds c l1, by
  rw [product_height, intersection_equals_adjoint_range l1 (tau_relation_holds c l1), ← (Submodule.equivMapOfInjective _ (rho_linear_map_injective c) _).finrank_eq]; rfl, M_nonsingular h, rational_algebra_membership_characterization c,
  fun R _ _ => ⟨rho_linear_map_injective c, (injective_iff_map_eq_zero (ad_linear_map_simultaneous_diagonalization_lie L R)).2 fun _ => ad_trivial_kernel h,
    fun x y => ⟨rho_map_preserves_commutator c x y, ad_antisymmetry_lie_algebra_adjoint_properties x y, ad_trace_bilinear_form x y, ad_antisymmetry_simultaneous_diagonalization_lie x⟩⟩⟩

end automorphic_forms_lie_algebra.B

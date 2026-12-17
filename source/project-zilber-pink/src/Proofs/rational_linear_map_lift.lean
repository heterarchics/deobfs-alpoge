import Proofs.centralizer_adjoin_approximation
import Proofs.representation_lift_maps
import Proofs.lattice_approximation_reduction
import Proofs.padic_integral_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset NormedSpace almost_complex_lattice_automorphic.L
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (map_int_to_rat admissible_automorphism quaternion_structure algebra_homomorphism_data map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs good_action_structure)
open matrix_determinant_diophantine_approximation.A descent_approximation_framework descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 hiding M
variable {D H H' H₁ : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a f : sq_matrix m ℚ} {z G : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : vec_2 D.n ℝ} {c' : vec_2 H.n ℝ} {l : sq_matrix D.n ℚ}
theorem map_submodule_by_linear {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : vec_2 j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem submodule_contains_all_vectors_centralizer_adjoin_approximation {n : ℕ} {W : Submodule ℝ (vec_2 n ℝ)} (h : ∀ x, int_to_rat_coe x ∈ W) (v : vec_2 n ℝ) : v ∈ W := real_span_le_iff.2 (fun x _ => h x) mem_real_span_top
theorem vanishing_under_all_rational_linear_maps_implies_zero {n : ℕ} {v : vec_2 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def rational_linear_combination_map : vec_2 D.n ℚ →ₗ[ℚ] sq_matrix m ℚ := Fintype.linearCombination ℚ ρ
theorem choice_bound_r_component (x : vec_2 D.n ℚ) : up ℝ (rational_linear_combination_map ρ x) = continuous_linear_map_pi_proj ρ (int_to_rat_coe x) := representation_map_on_linear_combination x
theorem right_mul_map_phi_commutes (f : ℝ →ₗ[ℚ] ℚ) (v : vec_2 D.n ℝ) : (continuous_linear_map_pi_proj ρ v).map f = rational_linear_combination_map ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [continuous_linear_map_pi_proj, rational_linear_combination_map, Fintype.linearCombination_apply, Matrix.sum_apply, over_morphism_component_properties, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def quadratic_form_bound_span : Set (sq_matrix m ℚ) := insert a (Set.range fun i => rational_linear_combination_map ρ (φ *ᵥ Pi.single i 1))
theorem matrix_int_to_zmod {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : vec_2 H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (rational_linear_combination_map ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [rational_linear_combination_map, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem matrix_vec_sum_lift_mem_submodule {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (sq_matrix m Z)} (h : ∀ x, up Z (rational_linear_combination_map ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : vec_2 H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := matrix_int_to_zmod x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure lie_algebra_map_structure (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : vec_2 D.n ℝ) : Prop where
  s : irreducibility_and_nonzero H
  inj : Function.Injective (map_to_real_x φ).mulVec
  hom : ∀ x v, ad D.L ℝ (map_to_real_x φ *ᵥ x) *ᵥ map_to_real_x φ *ᵥ v = map_to_real_x φ *ᵥ ad H.L ℝ x *ᵥ v
  cast_vec_int_to_rat : ∀ v, ad D.L ℝ c *ᵥ map_to_real_x φ *ᵥ v = 0
  exists_commute : (∀ ω ∈ commutant_of_lie_element D, ∃ ω' ∈ commutant_of_lie_element H, ω * φ = φ * ω') ∧ ∀ ω' ∈ commutant_of_lie_element H, ∃ ω ∈ commutant_of_lie_element D, ω * φ = φ * ω'
theorem prime_bound (s : algebra_homomorphism_data D l H φ c) : lie_algebra_map_structure H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (map_to_real_x φ).mulVecLin).2 fun v k => vanishing_under_all_rational_linear_maps_implies_zero fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((qlinear_map_matrix_vecMul_commute f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => submodule_contains_all_vectors_centralizer_adjoin_approximation (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (map_to_real_x φ *ᵥ v) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (map_to_real_x φ).mulVecLin)
    ((map_to_real_x φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ ad_linear_map_simultaneous_diagonalization_lie H.L ℝ)) (fun x => map_submodule_by_linear (show ad D.L ℝ (map_to_real_x φ *ᵥ int_to_rat_coe x) * map_to_real_x φ = map_to_real_x φ * ad H.L ℝ (int_to_rat_coe x) by
      rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← (s.hom.2.2 x).1, rat_det_mul]) v) x,
  submodule_contains_all_vectors_centralizer_adjoin_approximation (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (map_to_real_x φ).mulVecLin)) fun x => (congrArg _ (coe_matrix_vecMul_commute φ x)).trans (s.hom.2.2 x).2, s.exists_commute⟩
theorem intertwining_data_trivial (s : irreducibility_and_nonzero D) : lie_algebra_map_structure D D 1 0 := ⟨s, fun _ _ => by simp [coe_matrix_one], by simp [coe_matrix_one], by simp [ad_zero_simultaneous_diagonalization_lie],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem lie_algebra_map_structure.comp (u : lie_algebra_map_structure H D φ c) (v : lie_algebra_map_structure H' H φ' c') : lie_algebra_map_structure H' D (φ * φ') (map_to_real_x φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [rat_det_mul, mulVec_mulVec] using k)),
    fun _ _ => by simp only [rat_det_mul, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [rat_det_mul, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, add_mulVec, u.hom, u.cast_vec_int_to_rat, v.cast_vec_int_to_rat, mulVec_zero, add_zero],
    fun ω k => (u.exists_commute.1 ω k).elim fun ω' k => (v.exists_commute.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.exists_commute.2 ω k).elim fun ω' k => (u.exists_commute.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem lie_algebra_map_structure.exp (u : lie_algebra_map_structure H D φ c) (x : vec_2 H.n ℝ) : exp (ad D.L ℝ (map_to_real_x φ *ᵥ x)) * map_to_real_x φ = map_to_real_x φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (map_to_real_x φ *ᵥ x) ^ i * map_to_real_x φ = map_to_real_x φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (map_to_real_x φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (map_to_real_x φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((map_to_real_x φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (map_submodule_by_linear (k i) v))
theorem ad_invariant_set_linear_vanishing (s : irreducibility_and_nonzero H) {W : Set (vec_2 H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : vec_2 H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => vanishing_under_all_rational_linear_maps_implies_zero fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (int_to_rat_coe x) v p, f, by rw [ad_real_commutes_with_coe, qlinear_map_matrix_vecMul_commute]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem strong_intertwining_left_mul_identity (s : algebra_homomorphism_data D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom H, map_to_real_x (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((map_to_real_x (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (galois_descent_framework.adjoint_action_invariant_subspace.standard_derivative_on_ratfunc _ y (map_to_real_x (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - map_to_real_x l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : map_to_real_x l *ᵥ (map_to_real_x φ *ᵥ _ + c) = map_to_real_x φ *ᵥ _ + c := (s.g_S_bound.subset ⟨_, (implies_central_idempotent_decomposition (exp_ad_mem (r • x))).2 y p, rfl⟩).2
        rw [ad_smul_linear_bilinear_symplectic_bounds, mulVec_add] at this
        simp only [mulVecLin_apply, show map_to_real_x (l * φ - φ) = map_to_real_x l * map_to_real_x φ - map_to_real_x φ from rat_det_mul l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (ad_invariant_set_linear_vanishing s.hom.1 (W := {v ∈ galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom H | map_to_real_x (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_under_lie_action x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (qlinear_map_matrix_vecMul_commute f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (ad_trivial_kernel H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace (D := H))
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, h _ ⟨galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_under_lie_action x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem commuting_lift_mem_submodule {v : vec_2 D.n ℝ} {S : Set (sq_matrix m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (continuous_linear_map_pi_proj ρ v)) {W : Submodule ℝ (vec_2 D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (rational_linear_combination_map ρ x)) → int_to_rat_coe x ∈ W) : v ∈ W :=
  (real_span_le_iff (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (rational_linear_combination_map ρ))).2 k (toR_mem_span_toR.2 fun f s p => right_mul_map_phi_commutes f v ▸
    (phragmen_lindelof_upper_half_plane f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (phragmen_lindelof_upper_half_plane f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem prove_x : is_symplectic_form ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem psi_negation_on_scalars : digit_weighted_with_piecewise_gamma ψ a = -a := (prove_x p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem psi_negation_on_real_lift (v : vec_2 D.n ℝ) : digit_weighted_with_piecewise_gamma ψ (continuous_linear_map_pi_proj ρ v) = -continuous_linear_map_pi_proj ρ v := (prove_x p).iff.2 ((anti_schur_for_representation p v).trans (mul_neg _ _).symm)
theorem psi_negation_on_rational_lift (v : vec_2 D.n ℚ) : digit_weighted_with_piecewise_gamma ψ (rational_linear_combination_map ρ v) = -rational_linear_combination_map ρ v := up_injective_centralizer_adjoin_approximation (K := ℝ) (by rw [← twisted_transpose_commutes_with_rational_up, map_neg, choice_bound_r_component, psi_negation_on_real_lift p])
theorem commutator_x (x y : vec_2 D.n ℝ) : continuous_linear_map_pi_proj ρ (ad D.L ℝ x *ᵥ y) = continuous_linear_map_pi_proj ρ x * continuous_linear_map_pi_proj ρ y - continuous_linear_map_pi_proj ρ y * continuous_linear_map_pi_proj ρ x := representation_preserves_commutator_commuting_element_lifts p x y
theorem embed_to_r_vector {y : vec_2 D.n ℝ} (k : transcendence_setup_transcendence_approximation_main ρ ψ z y) : analytic_path_structure ψ (shifted_vector_descent_approximation_framework ρ z y) := fun x u => q_d_to_value k (by
  have : digit_weighted_with_piecewise_gamma ψ (shifted_vector_descent_approximation_framework ρ z y) = -shifted_vector_descent_approximation_framework ρ z y := by
    rw [shifted_vector_descent_approximation_framework, map_add, map_smul, rho_linear_map_apply, psi_negation_on_real_lift p, (prove_x p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((prove_x p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((prove_x p).mapped_G_satisfies_condition this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem a_le_t_minus_invR_times_J_t_eq_one : ∃ ω ∈ commutant_of_lie_element D, (∀ v, continuous_linear_map_pi_proj ρ (map_to_real_x ω *ᵥ v) = up ℝ a * up ℝ a * continuous_linear_map_pi_proj ρ v) ∧ commutant_of_lie_element D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := continuous_linear_map_pi_proj ρ ∘ₗ (map_to_real_x ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ continuous_linear_map_pi_proj ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (representation_map_on_linear_combination fun j => ω j i).symm.trans (congrArg over_morphism_component_properties (k.2.1 i))
      simp only [rational_to_real_embedding_preserves, map_mul] at this
      simpa [← rho_linear_map_apply, representation_map_on_basis_vector, ← mul_assoc] using! this), k.2.2⟩
variable (u : lie_algebra_map_structure H D φ c)
include u
theorem submodule_membership_via_phi {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : theta_functoriality H₁ H ι N X) {W : Submodule ℝ (sq_matrix m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ map_to_real_x ι *ᵥ int_to_rat_coe x) ∈ W) (v : vec_2 H.n ℝ) : continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, one_le_I_one, one_le_two_pow_nat⟩ := a_le_t_minus_invR_times_J_t_eq_one p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, continuous_linear_map_pi_proj ρ v ∈ W → continuous_linear_map_pi_proj ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (one_le_I_one v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine submodule_contains_all_vectors_centralizer_adjoin_approximation (W := W.comap (continuous_linear_map_pi_proj ρ ∘ₗ (map_to_real_x φ).mulVecLin)) (fun x => show continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ int_to_rat_coe x) ∈ W from coe_matrix_vecMul_commute φ x ▸ choice_bound_r_component (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ rational_linear_combination_map ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.exists_commute.2 ω r
  show up ℝ (rational_linear_combination_map ρ (φ *ᵥ _)) ∈ W
  rw [← map_submodule_by_linear w, choice_bound_r_component, ← coe_matrix_vecMul_commute, ← coe_matrix_vecMul_commute, ← coe_matrix_vecMul_commute]
  exact s _ (one_le_two_pow_nat r') _ (h y)
theorem height_range_card : ∀ y ∈ LinearMap.range (continuous_linear_map_pi_proj ρ ∘ₗ (map_to_real_x φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (continuous_linear_map_pi_proj ρ ∘ₗ (map_to_real_x φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, one_le_I_one, -⟩ := a_le_t_minus_invR_times_J_t_eq_one p
  obtain ⟨ω', -, w⟩ := u.exists_commute.1 ω o
  exact ⟨map_to_real_x ω' *ᵥ v, (congrArg _ (map_submodule_by_linear (by rw [← rat_det_mul, ← w, rat_det_mul]) v)).trans (one_le_I_one _)⟩
theorem commute_rho_c_rho_phi_v (v : vec_2 H.n ℝ) : Commute (continuous_linear_map_pi_proj ρ c) (continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v)) := sub_eq_zero.1 ((commutator_x p _ _).symm.trans (by rw [u.cast_vec_int_to_rat, map_zero]))
theorem fixed_point_membership (k : ∀ v, Commute (up ℝ f) (continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v))) {x : vec_2 H.n ℚ} (h : continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ int_to_rat_coe x) * up ℝ f ≠ 0) :
    ∀ v, continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (ad_invariant_set_linear_vanishing u.s (W := {v | continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, commutator_x p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ rational_linear_combination_map ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show rational_linear_combination_map ρ (φ *ᵥ _) * f = 0 by
      rw [← qlinear_map_matrix_vecMul_commute, ← right_mul_map_phi_commutes, ← (phragmen_lindelof_upper_half_plane g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [coe_matrix_vecMul_commute, ← choice_bound_r_component, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem lift_compatibility_with_centralizer : ∀ β ∈ height_growth_structure H, ∃ h ∈ height_growth_structure D, ∃ A, Lift ρ ψ a h A ∧ h * map_to_real_x φ = map_to_real_x φ * β ∧
    ∀ y, (∀ v, Commute y (continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : sq_matrix H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ height_growth_structure H, P β from
    k _ ⟨1, one_mem_central_idempotent_decomposition, 1, lift_one_eq_one, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ => ⟨_, subgroup_closed_under_mul (exp_ad_mem _) r, _, lift_mul_reflection_lift_homomorphism (lift_of_exponential p (map_to_real_x φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (minimum_exponential_sum_implies_zero_derivative y s)⟩
  exact fun P o k => connected_group_induction isPreconnected_connectedComponentIn subset_rfl one_mem_central_idempotent_decomposition Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (L.exp_delta_mul_exp_neg_delta (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem membership_in_adjoin_submodule {y : vec_2 H.n ℝ} (hy : map_to_real_x φ *ᵥ y + c ∈ D.X) (k : transcendence_setup_transcendence_approximation_main ρ ψ z (map_to_real_x φ *ᵥ y + c)) :
    state_type_bounded_approximation_arrays (Algebra.adjoin ℚ (quadratic_form_bound_span ρ a φ)).toSubmodule := adjoin_is_integral_submodule k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (anti_schur_for_a p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(over_morphism_component_properties ψ * w)) (commute_with_rotated_exponential p (Commute.refl _) (commute_representation_with_a p _).symm).eq
  refine ⟨-continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ left_mult_conjugation H.L y *ᵥ int_to_rat_coe (Pi.single i 1)), neg_mem (matrix_vec_sum_lift_mem_submodule (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' quadratic_form_bound_span ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := rho_commutes_with_rotated_exponential p hy (map_to_real_x φ *ᵥ int_to_rat_coe (Pi.single i 1))
  simp only [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, u.hom, u.cast_vec_int_to_rat, add_zero] at this
  simp only [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, choice_bound_r_component, ← coe_matrix_vecMul_commute]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (anti_schur_for_representation p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(over_morphism_component_properties ψ * w)) this)
omit u
variable (inj : Function.Injective (continuous_linear_map_pi_proj ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (seminorm_vanishes_on_j : (transpose_relation D.L ℤ).det ∣ q)
include inj q0 dq seminorm_vanishes_on_j
theorem integer_scaling_in_lattice {x : vec_2 D.n ℝ} (h : continuous_linear_map_pi_proj ρ x ∈ Λ m) : ∃ y : vec_2 D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, int_to_rat_coe y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← choice_bound_r_component, ← right_mul_map_phi_commutes, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (sq_matrix D.n ℝ) := {
    carrier := {T | ∀ v, continuous_linear_map_pi_proj ρ v ∈ Λ m → continuous_linear_map_pi_proj ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, continuous_linear_map_pi_proj ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← rho_linear_map_apply, representation_map_on_basis_vector]; exact dq k
  have h_shift : ∀ v, continuous_linear_map_pi_proj ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => commutator_x p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (continuous_linear_map_pi_proj ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (rat_matrix_smul_cancel q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => weight_decomposition_proximity.padic_centralizer_bound.trace_identity_mod_N (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) up_injective_centralizer_adjoin_approximation).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (h_shift _ (b k)) (h_shift _ h)
      rwa [show q • Pi.single k 1 = int_to_rat_coe (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [int_to_rat_coe, r], ad_real_commutes_with_coe, ad_real_commutes_with_coe,
        ← rat_det_mul] at this)))
  obtain ⟨s, hs⟩ := seminorm_vanishes_on_j
  refine ⟨s • (transpose_relation D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = transpose_relation D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← ad_trace_bilinear_form, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (transpose_relation D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show transpose_relation D.L ℚ = (transpose_relation D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have g_inverse_lipschitz : (((transpose_relation D.L ℤ).adjugate *ᵥ w) i : ℚ) = (transpose_relation D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have eventually_property_c_at_top : (q : ℚ) = (transpose_relation D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((transpose_relation D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [g_inverse_lipschitz, sq]; linear_combination -(q * x i) * eventually_property_c_at_top).trans (by simp [int_to_rat_coe])
theorem group_element_as_matrix_action (combine_tori : ∀ x ∈ Λ m, q • digit_weighted_with_piecewise_gamma ψ x ∈ Λ m) {N : ℕ} (triangular_action_conditions : 0 < N) {v : sq_matrix m ℝ} (boolean_component_weight : v ∈ Λ m) (gb_result : G = 1 + (q ^ 4 * N) • v)
    (g1 : digit_weighted_with_piecewise_gamma ψ G * G = 1) (h : ∀ x, G * continuous_linear_map_pi_proj ρ x * digit_weighted_with_piecewise_gamma ψ G ∈ LinearMap.range (continuous_linear_map_pi_proj ρ)) :
    ∃ γ : gl_int D.n, congruent_mod_n N γ.1 1 ∧ parabolic_automorphism_structure D.L (gl_int_to_matrix_R ℝ γ) ∧ ∀ x, G * continuous_linear_map_pi_proj ρ x * digit_weighted_with_piecewise_gamma ψ G = continuous_linear_map_pi_proj ρ (gl_int_to_matrix_R ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : digit_weighted_with_piecewise_gamma ψ G = 1 + (q ^ 3 * N) • q • digit_weighted_with_piecewise_gamma ψ v := by rw [gb_result, map_add, (prove_x p).one_2, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => integer_scaling_in_lattice p inj q0 dq seminorm_vanishes_on_j (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem boolean_component_weight (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (combine_tori v boolean_component_weight) _) : digit_weighted_with_piecewise_gamma ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (combine_tori v boolean_component_weight)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← rho_linear_map_apply, representation_map_on_basis_vector, congrArg (· * over_morphism_component_properties (ρ k) * digit_weighted_with_piecewise_gamma ψ G) gb_result, add_mul, add_mul, one_mul,
      congrArg (over_morphism_component_properties (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show over_morphism_component_properties (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : sq_matrix D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * continuous_linear_map_pi_proj ρ x * digit_weighted_with_piecewise_gamma ψ G = continuous_linear_map_pi_proj ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, digit_weighted_with_piecewise_gamma ψ G) ∘ₗ continuous_linear_map_pi_proj ρ) (g := continuous_linear_map_pi_proj ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : parabolic_automorphism_structure D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, commutator_x p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (digit_weighted_with_piecewise_gamma ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.transpose_relation hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation

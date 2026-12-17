import Proofs.descent_approximation
import Proofs.posdef_lyapunov_equation
import Proofs.lattice_embedding_galois
import Proofs.eigenvalue_cyclic_vector

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A.is_mvpolynomial_family
open Matrix almost_complex_lattice_automorphic.L Module Real
open almost_complex_lattice_automorphic.W (over_morphism_component_properties integrality_conditions_main commutant_of_lie_element)
open NormedSpace (exp)
variable {n m : ℕ} {L : structure_alt_jac n} {y : vec_2 n ℝ} {r : vec_2 n ℝ →ₗ[ℝ] sq_matrix m ℝ} {j E P Q T : sq_matrix m ℝ} {a f : sq_matrix m ℚ}

theorem exp_decay_ode_solution {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem exp_neg_pi_half_j_mul_jE_eq_E (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := exp_decay_ode_solution ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem conjugate_r_ad_eq_r (h : y ∈ special_mu_set L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : vec_2 n ℝ) :
    exp (-((π / 2) • j)) * r (left_mult_conjugation L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := anti_commutation_iff.1 (ad_y_in_range h x)
  have := ode_submodule_invariance ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [left_mult_conjugation, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem exists_pos_def_H_skew_adjoint (w : lie_adjoint_and_bilinear_forms.killing_implies_complemented_lattice) (h : y ∈ special_mu_set L) (reflection_fixes_v : Function.Injective r) (bool_flag_fin4 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : vec_2 m ℂ} (trace_zero_sl2_subalgebra : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : sq_matrix m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (left_mult_conjugation L y *ᵥ x)) :=
  integer_matrix_properties.approximate_decomposition_existence w (K.matrix_block_diagonal_support L) (left_mult_conjugation L y).mulVecLin (K.kappa_abs_sum L) r ad_antisymmetric_simultaneous_diagonalization_lie (trace_norm_weight h) (left_mult_matrix_is_invertible h.1).commutator_x dot_product_symmetry (fun x z u =>
      (ad_skew_orthogonality x z u).trans (by rw [ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg, dotProduct_neg, neg_neg, dot_product_symmetry]; rfl)) (fun x z =>
    show x ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ z = (left_mult_conjugation L y *ᵥ x) ⬝ᵥ transpose_relation L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← commutes_simultaneous_diagonalization_lie h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos d
      rwa [star_trivial, almost_complex_lattice_automorphic.L.neg_j_times_tau, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => ad_trivial_kernel h (ext_iff_mulVec.2 fun x => (K.ad_orthogonal_symmetric (K.matrix_vector_product_trivial_kernel h fun z => by
      rw [K.adjugate_relation_inverse, K.ad_killing_form_symmetric, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) reflection_fixes_v bool_flag_fin4 trace_zero_sl2_subalgebra sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : vec_2 n ℝ →ₗ[ℝ] 𝒜)
theorem monotone_sub (M : sq_matrix k ℝ) (v : vec_2 k ℝ) : integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties M *ᵥ unit_conjugate v = unit_conjugate (M *ᵥ v) := (mat_vec_mul_commutes_real_embedding M v).symm
theorem single_index (l : Fin k) : unit_conjugate (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [unit_conjugate, e, eq_comm]
theorem mulvec_extensionality {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem adjoin_surjects_onto_cyclic_vector (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : vec_2 k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (Algebra.leftMulMatrix b (s x))), A *ᵥ unit_conjugate (b.repr 1) = v :=
  ⟨∑ l, v l • integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, monotone_sub, Algebra.leftMulMatrix_mulVec_repr, mul_one, single_index]
    exact (pi_eq_sum_univ' v).symm⟩
theorem outer_product_property : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties (Algebra.leftMulMatrix b (s x))), A *ᵥ unit_conjugate (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : sq_matrix k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (mulvec_extensionality b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) integer_matrix_properties.real_to_complex_matrix_algebra_map_integer_matrix_properties)
  rw [← single_index b, ← one_mul (b l), ← u, ← monotone_sub, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] sq_matrix m ℝ) {H : sq_matrix k ℝ} (H1 : H.PosDef) : ∃ G : sq_matrix m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => mulvec_extensionality b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem good_filter (w : lie_adjoint_and_bilinear_forms.killing_implies_complemented_lattice) (h : y ∈ special_mu_set L) (reflection_fixes_v : Function.Injective r) (bool_flag_fin4 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : sq_matrix m ℝ, G.PosDef ∧ ∀ x, r (left_mult_conjugation L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : vec_2 n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have block_extract_lower_right : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (bool_flag_fin4 x z)
  obtain ⟨H, H1, H2⟩ := exists_pos_def_H_skew_adjoint (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => reflection_fixes_v (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, block_extract_lower_right, map_sub, map_mul]) (adjoin_surjects_onto_cyclic_vector b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (outer_product_property b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem phragmen_lindelof_upper_half_plane (φ : ℝ →ₗ[ℚ] ℚ) (f : sq_matrix m ℚ) (P : sq_matrix m ℝ) : (over_morphism_component_properties f * P).map φ = f * P.map φ ∧ (P * over_morphism_component_properties f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [over_morphism_component_properties, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [over_morphism_component_properties, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem matrix_eq_of_map_eq_all_rational_maps (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem pair_action_identity (i : Irreducible (minpoly ℚ a)) {c : sq_matrix m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem spectral_proj_commutes_with_T (c : idempotent_projection_properties Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.iterated_power_tower_bounded_height_finiteness c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem kernel_trivial_under_pos_def (h : y ∈ special_mu_set L) {A G : sq_matrix m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (q_bracket_bound : Q.PosDef) (i : G * Q = 1) (pm_identity : ∀ x, (r x)ᵀ * Q = -(Q * r (left_mult_conjugation L y *ᵥ x))) (v : vec_2 m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have ev_negation_identity : Qᵀ = Q := q_bracket_bound.1
  have o : Q * ∑ l, -(r (left_mult_conjugation L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, pm_identity, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := simultaneous_diagonalization_exists q_bracket_bound (T := ∑ l, -(r (left_mult_conjugation L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← ev_negation_identity, ← transpose_mul, ev_negation_identity, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, ev_negation_identity, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.spectral_idempotent_eigenvector 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (q_bracket_bound.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      q_bracket_bound.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.spectral_idempotent_fixes_eigenvector (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (spectral_proj_commutes_with_T c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (left_mult_conjugation L y *ᵥ x))
  have t' := pm_identity (left_mult_conjugation L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [trace_norm_weight h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem index_type_constructor (w : lie_adjoint_and_bilinear_forms.killing_implies_complemented_lattice) (h : y ∈ special_mu_set L) (reflection_fixes_v : Function.Injective r) (bool_flag_fin4 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : sq_matrix m ℝ} {ω : sq_matrix n ℝ} (ar : ∀ x, A * r x = r x * A) (omega_embed_inl_zero : ∀ x, r (ω *ᵥ x) = A * A * r x) (omega_embed_inr_inl_one : ω * left_mult_conjugation L y = left_mult_conjugation L y * ω)
    (ae : A * E = E * A) (exp_decay_factor : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (left_mult_conjugation L y *ᵥ x))) (cancellation_mod_three : Aᵀ * S = -(S * A)) (existence_bound_nat_param : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : sq_matrix m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 sum_bounded_by_next_growth opaque_implication_3 => by
    obtain ⟨c⟩ := simultaneous_diagonalization_exists q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.span_covers_top μ e
      obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := k _ (spectral_proj_commutes_with_T c t2 μ) fun x => spectral_proj_commutes_with_T c (sum_bounded_by_next_growth x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.spectral_idempotent_fixes_eigenvector g, matrix_left_inverse (ext_iff_mulVec.2 z), zero_mulVec])
      refine opaque_implication_3 μ _ (by rw [mulVec_mulVec, ← mul_assoc, exp_decay_factor]) (zero_mulVec v ▸ d) ?_
      rw [← matrix_right_inverse, ← mulVec_mulVec]; exact c.spectral_idempotent_eigenvector μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := good_filter w h reflection_fixes_v bool_flag_fin4
  obtain ⟨Q, q_bracket_bound, i, i'⟩ : ∃ Q : sq_matrix m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have pm_identity : ∀ x, (r x)ᵀ * Q = -(Q * r (left_mult_conjugation L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (left_mult_conjugation L y *ᵥ x) * i
  have inv := kernel_trivial_under_pos_def h ar (fun P u v => (k P u v).2.2) q_bracket_bound i pm_identity
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ left_mult_conjugation L y *ᵥ x)
    have t' := g2 (left_mult_conjugation L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← omega_embed_inr_inl_one, ← mulVec_mulVec, trace_norm_weight h, omega_embed_inl_zero, omega_embed_inl_zero, transpose_mul, transpose_mul] at t
    rw [trace_norm_weight h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) q_bracket_bound (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := existence_bound_nat_param (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, cancellation_mod_three, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (existence_bound_nat_param v e d)).1 this).add_posSemidef (q_bracket_bound.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (left_mult_conjugation L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (left_mult_conjugation L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(pm_identity x * A * A) + t * Q * A + Aᵀ * pm_identity x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have two_pow_le_ack_three : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have pow_four_le_two_pow : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, pow_four_le_two_pow]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) cancellation_mod_three - two_pow_le_ack_three * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← trace_norm_weight h x]; linear_combination (norm := noncomm_ring) s2 (left_mult_conjugation L y *ᵥ x) - p2 (left_mult_conjugation L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := existence_bound_nat_param v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem to_nat_primrec (w : lie_adjoint_and_bilinear_forms.killing_implies_complemented_lattice) : descent_approximation_framework.antitone_cone_extension := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, eventually_bounded_equiv, -, -, sub⟩
  have h := X_mem_domain_of_L cut.exists_decomposition.2.2.2
  obtain ⟨c1, -, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final, ω, main_classification_result, secondary_classification_result, -⟩ := pr.cm
  obtain ⟨-, -, -, i_two_ge_one, -, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.exists_decomposition.2.2.2 ty
  obtain ⟨⟨k, product_triple_homomorphism⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, cancellation_mod_three⟩ := s 0
    have := mt (cancellation_mod_three.auxiliary_implication_spectral_bounds_and_nilpotency.2.2.2 (unit_conjugate H'.y₀)) fun z => s1.hom.1.1 (real_embed_injective z)
    exact ⟨not_forall.1 fun z => this (by simp [matrix_determinant_diophantine_approximation.complex_matrix_linear_combination, matrix_determinant_diophantine_approximation.map_ofReal_formula, z]), fun z => this (by rw [← s2, z]; simp [matrix_determinant_diophantine_approximation.map_ofReal_formula])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have size_bound_condition_good_triples_height : ∀ M : sq_matrix m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℝ, ∀ x, r x = ∑ k, x k • over_morphism_component_properties (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => over_morphism_component_properties (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have h_is_root_2 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, over_morphism_component_properties, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have bool_flag_fin4 : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine ad_commutator_expansion _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, over_morphism_component_properties, Matrix.sum_apply]
  have reflection_fixes_v : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.exists_decomposition.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (ad_commutator_expansion ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => product_triple_homomorphism (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((h_is_root_2 φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have h_is_root : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← size_bound_condition_good_triples_height, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have det_and_pred : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← size_bound_condition_good_triples_height, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left abs_le_one_cases]
  have lifting_valuation_ring_fn : (F ψ)ᵀ = -F ψ := by rw [← size_bound_condition_good_triples_height, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, inv_gamma_mul_eq_one]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => eventually_bounded_equiv (P.map φ) ((phragmen_lindelof_upper_half_plane φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (phragmen_lindelof_upper_half_plane φ a P).1)) fun i =>
      (phragmen_lindelof_upper_half_plane φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (phragmen_lindelof_upper_half_plane φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => matrix_eq_of_map_eq_all_rational_maps fun φ => (pair_action_identity main_result_step_three (s φ) d ((phragmen_lindelof_upper_half_plane φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨matrix_eq_of_map_eq_all_rational_maps fun φ => (phragmen_lindelof_upper_half_plane φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) inv_gamma_mul_eq_one.symm).symm.eq.trans
      (phragmen_lindelof_upper_half_plane φ _ P).1.symm), u _ e0, fun g => u _ product_triple_homomorphism (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute main_result_final
  have ye : r y * F (e 0) = F (e 0) * r y := matrix_eq_of_map_eq_all_rational_maps fun φ => (phragmen_lindelof_upper_half_plane φ _ _).2.trans (Eq.trans (by
    rw [h_is_root_2]; exact (iterate_three_eq_compose _).1 ((qlinear_map_matrix_vecMul_commute φ _ y).symm.trans (congrArg _ ty))) (phragmen_lindelof_upper_half_plane φ _ _).1.symm)
  rw [descent_approximation_framework.transcendence_setup_transcendence_approximation_main, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at linear_bound_coefficient
  change (F ψ * _).PosDef
  have delta_x_expansion_sum : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have delta_eq_difference := conjugate_r_ad_eq_r (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [bool_flag_fin4, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have h_main_implication : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, h_is_root, eq_neg_of_add_eq_zero_left linear_bound_coefficient,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have j_sigma_mul_epsilon_sigma := delta_x_expansion_sum _ ye.symm ae.symm
  have ja := delta_x_expansion_sum _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := exp_neg_pi_half_j_mul_jE_eq_E (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have c0_prime_bound := matrix_intertwines_exp h_main_implication
  have n0_times_c0_cubed_bound := matrix_intertwines_exp (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have delta_le_v0_times_two_pow_T := exp_delta_mul_exp_neg_delta ((π / 2) • j)
  rw [exp_transpose] at c0_prime_bound
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have n_is_positive_choice_cardinality_bounds : ∀ x, C * r x = r (left_mult_conjugation D.L y *ᵥ x) * C := fun x => by rw [← delta_eq_difference x, ← mul_assoc, ← mul_assoc, delta_le_v0_times_two_pow_T, one_mul]
  have n_le_T_choice_cardinality_bounds_3 : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) delta_le_v0_times_two_pow_T * j * F (e 0) - C * x1
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * n0_times_c0_cubed_bound) - n0_times_c0_cubed_bound * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, n_is_positive_choice_cardinality_bounds, ← mul_assoc, n_is_positive_choice_cardinality_bounds, trace_norm_weight h, mul_assoc, mul_one, one_mul]
  have bound_256C_h_le_C0_v0_2T := matrix_left_inverse (matrix_right_inverse.symm.trans (by linear_combination (norm := noncomm_ring) C * n_le_T_choice_cardinality_bounds_3 - C * j_sigma_mul_epsilon_sigma + n_le_T_choice_cardinality_bounds_3 * j + j * j_sigma_mul_epsilon_sigma + t1))
  refine index_type_constructor w h reflection_fixes_v bool_flag_fin4 (ω := map_to_real_x ω) ar (ex (r ∘ₗ (map_to_real_x ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (map_to_real_x ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, i_two_ge_one]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← secondary_classification_result, mulVec_single_one, hr]
    ext; simp [F, over_morphism_component_properties, map_to_real_x, Matrix.sum_apply]
  · have : Commute (map_to_real_x ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (map_to_real_x ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (map_to_real_x ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) fun k => show map_to_real_x ω * ad D.L ℝ _ = ad D.L ℝ _ * map_to_real_x ω by
        rw [show Pi.basisFun ℝ _ k = int_to_rat_coe (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [int_to_rat_coe, g], ad_real_commutes_with_coe, ← rat_det_mul,
          ← rat_det_mul, main_classification_result]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact pair_action_identity main_result_step_three (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, lifting_valuation_ring_fn]
    linear_combination (norm := noncomm_ring) c0_prime_bound - F ψ * bound_256C_h_le_C0_v0_2T * C' + F ψ * C * delta_le_v0_times_two_pow_T
  · rw [mul_assoc, n_is_positive_choice_cardinality_bounds, trace_norm_weight h, ← mul_assoc, h_is_root, neg_mul, mul_assoc]
  · rw [← mul_assoc, det_and_pred, neg_mul, mul_assoc, n0_times_c0_cubed_bound, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← n_le_T_choice_cardinality_bounds_3, ← mulVec_mulVec, g, mulVec_mulVec] at this

end almost_complex_lattice_automorphic.LT.A.is_mvpolynomial_family

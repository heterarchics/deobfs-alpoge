import Proofs.congruence_lift_equivariant
import Proofs.descent_approximation_property
import Proofs.bounded_denominator_descent
import Proofs.level3_conjugation_embedding
import Proofs.torsion_modular_forms
import Proofs.bordered_det_interpolation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero theta_functoriality integrality_conditions_main embedding_data_automorphic_transfer_framework Int)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property integer_cast_bound_at_level main_arithmetic_geometry_results)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group map_ofReal_preserves map_ofReal_preserves_action)

theorem bounded_ratio_by_degree_k {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.scaled_power_adjoin_integral.factorization_exponent_stability_result (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem linear_map_scalar_mul_cone_pullback_descent (a : D.cone_data_approximation_admissibility) (t : ℂ) (z : Fin a.m → ℂ) : a.cone_vector (t • z) = t • a.cone_vector z := by
  simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem linear_map_eval_derivative (a : D.cone_data_approximation_admissibility) (z : Fin a.m → ℂ) : p_adic_valuation_bound_spectral_decomposition_core (fun t => D.e2 (a.cone_vector ((t : ℂ) • z))) (ad D.L ℂ (a.cone_vector z)) :=
  ⟨by simp [linear_map_scalar_mul_cone_pullback_descent, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_at_zero_is_one, -zero_smul, zero_smul ℂ (a.cone_vector z)], fun s t => by simp only [ofReal_add, add_smul, e2_additive_exponent_law], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.cone_vector z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.cone_vector z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [linear_map_scalar_mul_cone_pullback_descent, data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev pullback_cone_from_matrix (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : nat_le_mul_class D.n := (⊤ : nat_le_mul_class H.n).map φ.mulVecLin
variable (s' : irreducibility_and_nonzero H) (s : irreducibility_and_nonzero D) (b : theta_functoriality H D φ N X)
include s' s b
theorem equivalence_of_members : D.compatible_tau_lie (pullback_cone_from_matrix φ) (map_to_real_x φ *ᵥ H.y₀) ∧ D.shifted_set (pullback_cone_from_matrix φ) (map_to_real_x φ *ᵥ H.y₀) = (map_to_real_x φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := scaled_factorization s' s b
  refine ⟨strong_implies_weak_condition ⟨b.2.2.2.1 _ zero_mem_V, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (intertwine_mat_vec (b.2.2.1 u).symm v).symm⟩,
    span_map_eq_map_span φ ▸ ⟨_, mem_real_span_top, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (span_map_eq_map_span φ).le k
    obtain rfl : map_to_real_x φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.conjugate_sandwich_eq_id (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, span_map_eq_map_span φ ▸ ⟨y - H.y₀, mem_real_span_top, map_sub _ _ _⟩⟩
theorem trace_scaling_relation {Z : vec_2 H.n ℂ} {x y : vec_2 H.n ℝ} (m : y ∈ H.X) : D.structure_morphism_data ((map_to_real_x φ).map ofReal *ᵥ Z) (map_to_real_x φ *ᵥ x) (map_to_real_x φ *ᵥ y) ↔ H.structure_morphism_data Z x y := by
  have h := (scaled_factorization s' s b).1
  simpa only [add_zero, is_fixed_point_condition, data_bundle_almost_complex_lattice_automorphic.structure_morphism_data] using h.transpose_2 (x := x) (h.e2 Z) (by rw [eq_real_to_complex, map_zero, mulVec_zero]) m
theorem pull (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (a : D.cone_data_approximation_admissibility) (n : ∀ j, cast_vec_int_to_rat (a.N j) ∈ pullback_cone_from_matrix φ) : ∃ (a' : H.cone_data_approximation_admissibility) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (map_to_real_x φ).map ofReal *ᵥ a'.cone_vector (ζ z) = a.cone_vector z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ boolean_component_weight using n
  obtain ⟨d, d0, hd⟩ := main_lie_theorem (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := height_inv_inv_le b.2.1
  have e : ∀ j, φ *ᵥ cast_vec_int_to_rat (n j) = cast_vec_int_to_rat ((d : ℤ) • a.N j) := fun j => by
    rw [show cast_vec_int_to_rat (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from boolean_component_weight j]
    exact funext fun i => by simp [cast_vec_int_to_rat]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : sq_matrix k ℤ) x, cast_vec_int_to_rat (A *ᵥ x) = f k A *ᵥ cast_vec_int_to_rat x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have integer_matrix_one : ∀ z : Fin a.m → ℂ, (map_to_real_x φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.cone_vector ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat (n j))) from funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat], ← mat_vec_mul_commutes_real_embedding, coe_matrix_vecMul_commute, e]
    exact funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(integer_matrix_one _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := integer_matrix_one fun j => g j
    rw [show ∑ j, _ = (0 : vec_2 H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      linear_map_scalar_mul_cone_pullback_descent, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector] using congrFun this i)) j
  · have := intertwine_mat_vec (w i) (cast_vec_int_to_rat (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.mapped_G_satisfies_condition i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show cast_vec_int_to_rat (0 : vec_2 D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (intertwine_mul (intertwine_mul (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.mapped_G_satisfies_condition i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (equivalence_of_members s' s b).1 fun j => ⟨v j, trivial, boolean_component_weight j⟩
    obtain ⟨y, m', rfl⟩ := (equivalence_of_members s' s b).2.le (k _ _ y ((equivalence_of_members s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (trace_scaling_relation s' s b m').1 (by rw [integer_matrix_one]; exact t)⟩
theorem index_type_constructor (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) : ∃ u ∈ H.tempered_analytic_functions, (fun y => (u y)⁻¹) ∈ H.tempered_analytic_functions ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.tag_of 3, ∀ γ', preserves_structure H.L H.y₀ γ' → map_int_to_rat γ * φ = φ * map_int_to_rat γ' → multiplicative_action_instance γ (map_to_real_x φ *ᵥ x) = map_to_real_x φ *ᵥ multiplicative_action_instance γ' x ∧
      u (multiplicative_action_instance γ' x) * D.twisted_determinant (integer_cast_bound_at_level D γ) (map_to_real_x φ *ᵥ x) = H.twisted_determinant (integer_cast_bound_at_level H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.cone_data_approximation_admissibility) (a' : H.cone_data_approximation_admissibility) z z' y,
      (map_to_real_x φ).map ofReal *ᵥ a'.cone_vector z' = a.cone_vector z → (∀ j, 0 ≤ (z' j).im) → H.structure_morphism_data (a'.cone_vector z') x y →
        u y * D.twisted_determinant (D.e2 (a.cone_vector z)) (map_to_real_x φ *ᵥ x) = H.twisted_determinant (H.e2 (a'.cone_vector z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := scaled_factorization s' s b
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_of_unit_function h cn k
  have ad_orthogonality : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, double_submodule_via_product, fun x m => ⟨(triple_product_of_t_minus_one_is_zero x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((field_property_instance D 3).1 γ).1 g
    have i : gl_int_to_matrix_R ℝ γ * map_to_real_x φ = map_to_real_x φ * gl_int_to_matrix_R ℝ γ' := by rw [← zeta_first_n_coords, ← zeta_first_n_coords, ← rat_det_mul, e, rat_det_mul]
    obtain ⟨G, l⟩ := h.bool_flag_fin4.lift cn rfl ad_orthogonality (teichmuller_downward property_downward s' b.2.1 b.2.2.1 g e fun _ => matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.action_preserves_set_analytic_inverse_branch g')
    obtain ⟨G', l'⟩ := (group_action_implies_isogeny_relation (implies_central_idempotent_decomposition one_mem_central_idempotent_decomposition)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (teichmuller_downward (φ := 1) property_downward s (by simp) (by simp) g (by simp) fun _ => matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.action_preserves_set_analytic_inverse_branch a.1)
    obtain rfl : G' = gl_int_to_matrix_R ℝ γ := by simpa using l'.semiconj_submodule.1
    obtain rfl : G = gl_int_to_matrix_R ℝ γ := sub_eq_zero.1 (un _ (fun T t => intertwine_sub (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.semiconj_submodule.1))
    have c := (triple_product_of_t_minus_one_is_zero x m).2.2 _ (multiplicative_action_instance γ' x) (map_ofReal_preserves l'.submonoid_element_is_nonsingular.1.1) (lift_vector_action ⟨i, mulVec_zero _⟩ x ▸ map_ofReal_preserves_action l'.submonoid_element_is_nonsingular.1 (h.mem x m))
    rw [eq_map_of_real, eq_map_of_real, ← add_zero (map_to_real_x φ *ᵥ x), c, add_zero]
    exact ⟨intertwine_mat_vec i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (map_to_real_x φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.structure_morphism_data (a'.cone_vector (t • z')) x y → is_fixed_point_condition D (D.e2 (a.cone_vector (t • z))) (map_to_real_x φ *ᵥ x + 0) (map_to_real_x φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, linear_map_scalar_mul_cone_pullback_descent, ← e, ← mulVec_smul, ← linear_map_scalar_mul_cone_pullback_descent]; exact (trace_scaling_relation s' s b k.1).2 k
    have := h.bool_flag_fin4.aeval_is_ad_invariant cn rfl ad_orthogonality (G := fun t => D.e2 (a.cone_vector ((t : ℂ) • z))) (e ▸ linear_map_eval_derivative a z :) (linear_map_eval_derivative a' z') m fun t t0 =>
      ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit (D := D) eventual_algebraicity_holds a _, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit eventual_algebraicity_holds a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (triple_product_of_t_minus_one_is_zero x m).2.2 _ y (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit eventual_algebraicity_holds a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem main_transfer_theorem_cone_pullback_descent (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (twist_map : F.axiom_finite_level_set) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family)
    (fg : commuting_set_cardinality_bound) (lifting_ring_hom_adic_complete : bounded_denominator_condition_descent_approximation_framework) (D H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : irreducibility_and_nonzero D) (s' : irreducibility_and_nonzero H) (b : theta_functoriality H D φ N X) :
    ∃ j : vec_2 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.smooth_decay_condition j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.tag_of M', ∃ γ ∈ D.tag_of M, map_int_to_rat γ * φ = φ * map_int_to_rat γ') →
      D.symplectic_change_of_basis M w f → H.symplectic_change_of_basis M' (D.n / H.n * w) fun y => j y ^ w * f (integrality_conditions_main φ y)) ∧ ∀ M w r (z : vec_2 D.n ℝ → Fin r → ℂ) Δ M' k f,
        embedding_data_automorphic_transfer_framework D M w z Δ → 0 < M' → H.symplectic_change_of_basis M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main φ y) := by
  obtain ⟨h, e0, -⟩ := scaled_factorization s' s b
  obtain ⟨u, u1, ⟨-, auxiliary_structure_parametric_polynomial_construction_3, wronskian_growth_bound, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := index_type_constructor s' s b cn k property_downward
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.tag_of M' → γ ∈ D.tag_of M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.symplectic_change_of_basis M w f → ∀ γ ∈ D.tag_of M, ∀ M', ∀ γ' ∈ H.tag_of M', map_int_to_rat γ * φ = φ * map_int_to_rat γ' → ∀ y ∈ H.X,
      u (multiplicative_action_instance γ' y) ^ w * f (map_to_real_x φ *ᵥ multiplicative_action_instance γ' y) = H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (e * w) * (u y ^ w * f (map_to_real_x φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (triple_product_of_t_minus_one_is_zero y m).2.1 γ (lm d g) γ' (((field_property_instance H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (map_to_real_x φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have theta_specialization : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.tag_of M', ∃ γ ∈ D.tag_of M, map_int_to_rat γ * φ = φ * map_int_to_rat γ') → D.symplectic_change_of_basis M w f →
      H.symplectic_change_of_basis M' (e * w) fun y => u y ^ w * f (integrality_conditions_main φ y) := fun M M' w f d l a => ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H).mul_mem (pow_mem u1 w)
        (h.tempered_analytic_functions k a.1)) fun y _ => by simp [integrality_conditions_main, map_to_real_x], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (triple_product_of_t_minus_one_is_zero y m).1, u1.1, theta_specialization, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, good_point_struct, block_matrix_type, w_is_grade_zero, -⟩ := E.pos
  obtain ⟨c, lifting_ring_hom_adic_complete⟩ := lifting_ring_hom_adic_complete D.n
  obtain ⟨q, q0, -, lifting_ring_hom_adic_complete⟩ := lifting_ring_hom_adic_complete D H φ (N + X + (transpose_relation H.L ℤ).det.natAbs) le_rfl s s' ⟨transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (modular_forms_units_bounds.compatible_structure_canonical_family (mul_pos good_point_struct q0) (block_matrix_type.mul_right q)) (mul_pos e0 w_is_grade_zero) (fun i => filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation.2 (theta_specialization M _ w _ block_matrix_type
    (fun γ' g => (lifting_ring_hom_adic_complete M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.theta_specialization i))) fun k f F => ?_).2 _ _ k f
      (modular_forms_units_bounds.compatible_structure_canonical_family (mul_pos three_pos M0) (dvd_mul_right _ _)) (filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation.2 (smoothness_elimination_density.K.bound_monotone_in_modulus F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := analytic_subset s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := equivalence_of_members s' s b
  obtain ⟨𝒞, f1, f2, l_fixes_vector_c⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.finite_chart_cover_existence red twist_map cn h_algebra_closure_prop bp D (M * K) _ _ (mul_pos good_point_struct K0) n
  rw [ws] at f2 l_fixes_vector_c
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, map_to_real_x φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (map_to_real_x φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, kappa_injective, h_main_conjunction, ε, ε0, G2⟩ := l_fixes_vector_c a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((map_to_real_x φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (map_to_real_x φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.annihilator_is_zero.1
    have c2 : (map_to_real_x φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, eta_pos, O, -, is_special_vector_id, -, linear_map_algebraic_identities⟩ := block_embed H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := linear_map_algebraic_identities _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((arc_relation_property_instance H).1 _ zero_mem_V).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) is_special_vector_id))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := bounded_ratio_by_degree_k (E.int _ k₀ _ (mul_pos good_point_struct K0) (smoothness_elimination_density.K.power_of_bounded_function_q_submodule_and_formal_series h_main_conjunction w))
    refine ⟨|T| * ((|auxiliary_structure_parametric_polynomial_construction_3| * (1 + |R|) ^ wronskian_growth_bound) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, c0_prime_bound, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have group_action_jet_inverse_transfer := (trace_scaling_relation s' s b m).1 (p1 ▸ tr :)
    have bound_iterated := G2 _ x1 _ _ i0 tr
    have k_leq_R_bound := congrArg norm ((div_eq_iff (triple_product_of_t_minus_one_is_zero x c0_prime_bound).1).2 ((triple_product_of_t_minus_one_is_zero x c0_prime_bound).2.2 a a' _ _ y p1 (p2 i0) group_action_jet_inverse_transfer))
    have card_le_two_pow_T : ‖(u x)⁻¹‖ ≤ |auxiliary_structure_parametric_polynomial_construction_3| * (1 + |R|) ^ wronskian_growth_bound := (double_submodule_via_product x c0_prime_bound).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have block_matrix_assembly := hC _ tr.1
    rw [← t2 x c0_prime_bound (is_special_vector_id ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le (p2 i0 j)) group_action_jet_inverse_transfer, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← k_leq_R_bound, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have eisenstein_lambert_series := norm_nonneg (D.twisted_determinant (D.e2 (a.cone_vector fun j => I * t j)) (map_to_real_x φ *ᵥ x))
    generalize ‖D.twisted_determinant _ _‖ = J at bound_iterated eisenstein_lambert_series ⊢
    have le_two_pow_T : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (map_to_real_x φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ kappa_injective.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) kappa_injective.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) bound_iterated w).trans ((norm_pow _ _).ge.trans (block_matrix_assembly.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [matrix_quadratic_form_bounds.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left le_two_pow_T (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) card_le_two_pow_T w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((field_property_instance H 3).1 _).1 g').1
  have := (hC a ha _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.action_preserves_set_analytic_inverse_branch i m) (((triple_product_of_t_minus_one_is_zero y m).2.1 γ (lm (block_matrix_type.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (e * w) • u y ^ w • z (map_to_real_x φ *ᵥ y) from funext fun j =>
    law M w _ block_matrix_type (E.theta_specialization j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn i m).1)) k)
omit s' s b
variable (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (twist_map : F.axiom_finite_level_set) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family)
  (fg : commuting_set_cardinality_bound) (lifting_ring_hom_adic_complete : bounded_denominator_condition_descent_approximation_framework)
include cn k property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg lifting_ring_hom_adic_complete
theorem descent_property_main_result : descent_property_prop_descent_approximation_framework := fun D H φ N X s s' b => (main_transfer_theorem_cone_pullback_descent cn k property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg lifting_ring_hom_adic_complete D H φ N X s s' b).imp fun _ => And.right
theorem subset_zero_set_bound : auxiliary_prop_c := fun n => (lifting_ring_hom_adic_complete n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, q_bracket_bound, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := main_transfer_theorem_cone_pullback_descent cn k property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg lifting_ring_hom_adic_complete D H φ N N s s' b
  exact ⟨q, j, q0, q_bracket_bound, delta_eq_difference, delta_x_expansion_sum, fun M w f F => h_main_implication _ _ w f (dvd_mul_right 3 M) (t M) (smoothness_elimination_density.K.bound_monotone_in_modulus F (dvd_mul_left _ _)), commutator_prop_imp⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent

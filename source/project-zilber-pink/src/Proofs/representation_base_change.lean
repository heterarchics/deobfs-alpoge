import Proofs.intertwining_definiteness
import Proofs.quaternion_skew_relations
import Proofs.eigenvalue_denominator_bounds
import Proofs.galois_dense_subgroup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem representation_commutation_with_base_change {n : ℕ} (ρ : vec_2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, mod_p_map K (f x) = f' (mod_p_map K x))
    (x : vec_2 n K) : block_embed (f.toLinearMap ∘ₗ ρ) K x = f' (block_embed ρ K x) := by
  simp only [block_embed, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem free_algebra_lift_commutes_with_alg_hom {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev two_pow_d_le_D (K : Type) [CommRing K] := evaluate_group_homomorphism_at_point (Equiv.refl (ι × Fin 2)) K
theorem bound_two_a : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, mod_p_map K i * two_pow_d_le_D K x = two_pow_d_le_D K x * mod_p_map K i) ∧
    ∀ (c : ℂ) x, (1 + c • mod_p_map ℂ i) * two_pow_d_le_D ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], mod_p_map K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ mod_p_map K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), two_pow_d_le_D K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [khatri_rao_transpose, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
structure e7_structure (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  sc_inv_lam_pow_c : D.stewart_theorem_identity U y
  inj : Set.InjOn ρ U
  commutator_x : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  cast_to_complex : J * J = -1 ∧ (-(mod_p_map ℝ S * J)).PosDef ∧ ∀ x ∈ real_span_lie U, J * block_embed ρ ℝ x - block_embed ρ ℝ x * J = (2 : ℝ) • block_embed ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • mod_p_map ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => mod_p_map ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (unit_conjugate (int_to_rat_coe x))) p = 0
  mem : ∀ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.exists_commute U) → J ∈ Algebra.adjoin ℝ {block_embed ρ ℝ a, mod_p_map ℝ i}
theorem e7_structure.representation_data_extension {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : e7_structure y U ρ i S J) {G : ℕ} (E : lie_algebra_map_structure S G) :
    ∃ τ, matrix_quadratic_form_bounds.cast_to_complex τ = E.Ψ ℝ J ∧ submodule_extension_structure y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := scaled_y0 (by rw [← map_mul, h.cast_to_complex.1, map_neg, map_one]) (E.pos J h.cast_to_complex.2.1)
  have x := representation_commutation_with_base_change ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.sc_inv_lam_pow_c, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.commutator_x a b).1, fun c d => ?_⟩,
    block_embed _ ℝ, representation_to_matrix_rational _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.commutator_x a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.cast_to_complex.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.commutator_x a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← free_algebra_lift_commutes_with_alg_hom, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show lie_adjoint_and_bilinear_forms.ext _ ℝ a = _ from x a, show matrix_quadratic_form_bounds.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : killing_implies_complemented_lattice) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) {𝔢 : nat_le_mul_class D.n} (h : structure_block_decomposition y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, is_integer_matrix_integer_matrix_properties S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ e7_structure y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := convex_set_univ (fun _ => galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2) t
  have nat_log_eval : Set.InjOn (block_embed ρ ℂ) (cons_bit U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((field_descent_valuation_3 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := four_point_cayley_matrix t.1 d s nat_log_eval w c
  have ce : ∀ a, y - a ∈ real_span_lie (D.exists_commute U) → ∀ x ∈ real_span_lie U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := mem_span_iff_ad_zero.1 b x e
    rwa [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (le_H_plus_one_times_pi D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := property_weighted_restriction t.1 d s nat_log_eval p hH a1 (ce a a0)
  obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hr _ rfl
  obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := bound_two_a (ι := Fin m)
  have good_dim : ∀ (K : Type) [Field K] [CharZero K] (x : sq_matrix m ℚ), mod_p_map K (two_pow_d_le_D ℚ x) = two_pow_d_le_D K (mod_p_map K x) := fun K _ _ =>
    alg_hom_kronecker_submatrix_map_commutes _ _ Rat.cast_zero
  have neg_twice_imag_part := representation_commutation_with_base_change ρ _ _ (good_dim ℝ)
  have j_sigma_mul_epsilon_sigma : two_pow_d_le_D ℝ (block_embed ρ ℝ a * aeval (block_embed ρ ℝ a * block_embed ρ ℝ a) r) = two_pow_d_le_D ℝ (block_embed ρ ℝ a) * aeval (two_pow_d_le_D ℝ (block_embed ρ ℝ a) * two_pow_d_le_D ℝ (block_embed ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have over_matrix_identity := fun x (k : x * block_embed ρ ℝ a = block_embed ρ ℝ a * x) => commuting_with_polynomial_eval k r
  generalize block_embed ρ ℝ a * aeval (block_embed ρ ℝ a * block_embed ρ ℝ a) r = j at delta_x_expansion_sum delta_eq_difference j_sigma_mul_epsilon_sigma over_matrix_identity
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = two_pow_d_le_D ℝ j + (1 + two_pow_d_le_D ℝ j * two_pow_d_le_D ℝ j) * mod_p_map ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := left_kernel_of_one_minus_eps ▸ toC_tau_squared_neg_one (iterate_three_eq_compose ℝ j) (by simpa only [map_mul, map_neg] using congrArg (two_pow_d_le_D ℝ) delta_x_expansion_sum)
    (by rw [← rat_matrix_det_mul, i_two_ge_one, ← rat_matrix_det_one ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ real_span_lie U, J * two_pow_d_le_D ℝ (block_embed ρ ℝ x) - two_pow_d_le_D ℝ (block_embed ρ ℝ x) * J = (2 : ℝ) • two_pow_d_le_D ℝ (block_embed ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      two_pow_d_le_D ℝ (block_embed ρ ℝ (left_mult_conjugation D.L y *ᵥ x)) * J = J * two_pow_d_le_D ℝ (block_embed ρ ℝ x) := fun x e => by
    have e1 := ad_real_span_closure t.1.2.2 x e
    have e2 := ad_real_span_closure t.1.2.2 _ e1
    have g_inverse_lipschitz := ad_y_squared_neg_one t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := delta_eq_difference _ ⟨e1, x, rfl⟩
    obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := delta_eq_difference _ ⟨e2, _, rfl⟩
    rw [g_inverse_lipschitz, map_neg] at l_fixes_vector_c bracket_mul_vec_commute_phi
    have bracket_c_a_zero := over_matrix_identity _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← representation_bracket_commutator s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, g_inverse_lipschitz, add_neg_cancel, map_zero])))
    have := commutator_identity_lifted (j := two_pow_d_le_D ℝ j) (K := two_pow_d_le_D ℝ (block_embed ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := two_pow_d_le_D ℝ (block_embed ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := two_pow_d_le_D ℝ (block_embed ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, bracket_c_a_zero, map_mul]) (iterate_three_eq_compose ℝ _) (iterate_three_eq_compose ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, l_fixes_vector_c, map_neg]) (by rw [← map_mul, bracket_mul_vec_commute_phi, neg_neg])
    rwa [← left_kernel_of_one_minus_eps, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← ad_L_action_identity] at this
  have h_integrable_7 : (mod_p_map ℝ i)ᵀ = -mod_p_map ℝ i := (congrArg (mod_p_map ℝ) inv_gamma_mul_eq_one).trans (Matrix.map_neg _ Rat.cast_neg _)
  have insert_erase_image : mod_p_map ℝ i * J = J * mod_p_map ℝ i := by
    have := iterate_three_eq_compose ℝ j
    rw [left_kernel_of_one_minus_eps]; linear_combination (norm := noncomm_ring) this + (this * two_pow_d_le_D ℝ j + two_pow_d_le_D ℝ j * this) * mod_p_map ℝ i
  obtain ⟨S, S', integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := to_mvpolynomial (insert i (two_pow_d_le_D ℚ '' (ρ '' U))) (alg_hom_kronecker_submatrix_pos_def _ p) sq
    (left_kernel_of_one_minus_eps ▸ skew_adjoints_preserved_under_construction (by
      rw [alg_hom_kronecker_submatrix_transpose, ← map_mul, ← map_mul, hH a a1, ad_L_action_identity, ← ce a a0 a a1, ad_self_zero, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [h_integrable_7, neg_mul, iterate_three_eq_compose, neg_add_cancel]) (iterate_three_eq_compose ℝ _) r j_sigma_mul_epsilon_sigma)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [h_integrable_7, neg_mul, ← mul_assoc, iterate_three_eq_compose, mul_assoc, insert_erase_image, mul_assoc, neg_add_cancel]
      · rw [good_dim, mod_p_map, ← representation_to_matrix_real, ← mul_assoc, alg_hom_kronecker_submatrix_transpose, ← map_mul, hH _ (coe_mem_real_span e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (coe_mem_real_span e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (two_pow_d_le_D ℚ '' (ρ '' U)), (mod_p_map ℝ g)ᵀ * mod_p_map ℝ S + mod_p_map ℝ S * mod_p_map ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine left_kernel_of_one_minus_eps ▸ skew_adjoints_preserved_under_construction ?_ (k' i (.inl rfl)) (iterate_three_eq_compose ℝ _) r j_sigma_mul_epsilon_sigma
      rw [← neg_twice_imag_part]
      exact (real_span_le_iff (W := LinearMap.ker ((LinearMap.mulRight ℝ (mod_p_map ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (mod_p_map ℝ S)) ∘ₗ block_embed _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, representation_to_matrix_real]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have adjusted_quadratic_form : Function.Injective (mod_p_map (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (two_pow_d_le_D ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, integer_matrix_one, total_scale, power_p_minus_one_in_closure, t, fun x e z f o => ?_,
    fun x e => ⟨four_vector_interleave _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), iterate_three_eq_compose ℚ _, fun z f => ?_⟩, ⟨i_two_ge_one, four_vector_interleave _ (.inl rfl)⟩,
    ⟨sq, convexity_bound, fun x e => by rw [neg_twice_imag_part, neg_twice_imag_part, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := nat_log_eval (maps_into.2 (coe_mem_real_span e)) (maps_into.2 (coe_mem_real_span f)) (by rw [cast_hom_composition, cast_hom_composition, representation_to_matrix_rational, representation_to_matrix_rational, alg_hom_kronecker_submatrix_injective _ (fun _ => 0) o])
    rw [cast_hom_composition, cast_hom_composition] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change two_pow_d_le_D ℚ (ρ _) = two_pow_d_le_D ℚ (ρ x) * two_pow_d_le_D ℚ (ρ z) - two_pow_d_le_D ℚ (ρ z) * two_pow_d_le_D ℚ (ρ x)
    rw [← map_mul (two_pow_d_le_D ℚ), ← map_mul (two_pow_d_le_D ℚ), ← map_sub]
    have := representation_bracket_commutator s (coe_mem_real_span e) (coe_mem_real_span f)
    rw [ad_real_mulVec_coe, representation_to_matrix_real, representation_to_matrix_real, representation_to_matrix_real, ← rat_matrix_det_mul, ← rat_matrix_det_mul, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [adjusted_quadratic_form this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, maps_into.2 (coe_mem_real_span x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (iterate_four_eq_compose (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← free_algebra_lift_commutes_with_alg_hom, ← free_algebra_lift_commutes_with_alg_hom]
      congr 3; ext1 x
      exact ((good_dim ℂ _).trans (congrArg _ ((congrArg _ (cast_hom_composition _)).trans (representation_to_matrix_rational ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← free_algebra_lift_commutes_with_alg_hom]
    simp only [g, l _ (maps_into.2 (coe_mem_real_span (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (lift_uniqueness_mod_p t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {two_pow_d_le_D ℝ (block_embed ρ ℝ a'), mod_p_map ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [neg_twice_imag_part, left_kernel_of_one_minus_eps, j_sigma_mul_epsilon_sigma]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem exp_action_on_X (w : killing_implies_complemented_lattice) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) : unitary_finite_order_is_real := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, integer_matrix_one, total_scale, power_p_minus_one_in_closure, p⟩ := pre w a2 le_H_plus_one_times_pi field_descent_valuation_3 h
    obtain ⟨E, -⟩ := pair_shift S S' integer_matrix_one total_scale power_p_minus_one_in_closure
    obtain ⟨τ, -, u⟩ := p.representation_data_extension E
    obtain ⟨r, c⟩ := is_rat_of U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end almost_complex_lattice_automorphic.integer_matrix_properties

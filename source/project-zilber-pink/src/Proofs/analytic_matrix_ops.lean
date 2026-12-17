import Proofs.complex_structure_pair

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.complex_structure_analytic_matrices
open Matrix Complex automorphic_forms Finset automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

open matrix_quadratic_form_bounds (toC evaluated_family_in_kernel real_part_scaled_conjugate co inverse_cayley_shift conjugate_tau slice extract_row_from_torus tau_matrix)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def matrix_entrywise_analytic_complex_structure_analytic_matrices (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.const (A : Matrix κ μ ℂ) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun _ => A) x := fun _ _ => analyticAt_const
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.add {f f' : E → Matrix κ μ ℂ} (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) (h' : matrix_entrywise_analytic_complex_structure_analytic_matrices f' x) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_2 {f f' : E → Matrix κ μ ℂ} (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) (h' : matrix_entrywise_analytic_complex_structure_analytic_matrices f' x) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) (h' : matrix_entrywise_analytic_complex_structure_analytic_matrices f' x) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.iInf_mem_x [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.linear_combination_of_evaluations [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.iInf_mem_x
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.det (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices.action_preserves_membership (h : matrix_entrywise_analytic_complex_structure_analytic_matrices f x) (d : (f x).det ≠ 0) : matrix_entrywise_analytic_complex_structure_analytic_matrices (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem lie_adjugation_intertwining (h : J₀ ∈ special_mu_set L) : unitary_embedding L J₀ * (unitary_embedding L J₀ * unitary_embedding L J₀) = -unitary_embedding L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [unitary_embedding, ← ad_map_ofReal_compat]
  exact this

theorem independent_evaluations_bound (h : J₀ ∈ special_mu_set L) : ∃ (B : Matrix (Fin n) (Fin (good_dim L J₀)) ℂ) (C : Matrix (Fin (good_dim L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, unitary_embedding L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((unitary_embedding L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ unitary_embedding L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((unitary_embedding L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [unitary_embedding, ← ad_map_ofReal_compat]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have i_two_ge_one : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have inv_gamma_mul_eq_one : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have cayley_transform_cayley_transform_exponential : ∀ y : Fin n → ℝ, (unitary_embedding L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [unitary_embedding, ← ad_map_ofReal_compat]; simp [mulVec, dotProduct]
    refine ⟨⟨unitary_embedding L J₀ *ᵥ unitary_embedding L J₀ *ᵥ (fun i => (y i : ℂ)) + I • unitary_embedding L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        lie_adjugation_intertwining h, neg_mulVec]
    · show ((unitary_embedding L J₀ *ᵥ unitary_embedding L J₀ *ᵥ (fun i => (y i : ℂ)) + I • unitary_embedding L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [cayley_transform_cayley_transform_exponential, cayley_transform_cayley_transform_exponential]
      simp)
  have d : Module.finrank ℂ F = good_dim L J₀ := by
    rw [good_dim, Matrix.rank, ← inv_gamma_mul_eq_one, LinearMap.finrank_range_of_inj i_two_ge_one, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem eigenvector_separation {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem lifted_char_poly_eval (pt : hodge_locus_property) (surj_onto_image : local_trivialization_exists) : analytic_torsor_property := by
  intro g n m L J₀ c h
  obtain ⟨B, C, tuple_x, hB⟩ := independent_evaluations_bound h
  have e0 : unitary_embedding L J₀ * B = I • B := eigenvector_separation fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (continuous_linear_map_pi_proj ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (rho_linear_map_injective c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : triplet_structure g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.h_lift_zmod c.τ₀, continuous_linear_map_pi_proj ℂ c (ζ s) = evaluated_family_in_kernel c.τ₀ s ∧
      unitary_embedding L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (tau_matrix (conjugate_tau c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (extract_row_from_torus (conjugate_tau c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (evaluated_family_in_kernel c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have orthogonal_complement_factorization : transpose_relation L ℂ * unitary_embedding L J₀ = -((unitary_embedding L J₀)ᵀ * transpose_relation L ℂ) := eq_neg_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ ζ).domRestrict (slice c.h_lift_zmod c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ transpose_relation L ℂ *ᵥ unitary_embedding L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ transpose_relation L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, orthogonal_complement_factorization, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ transpose_relation L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (unitary_embedding L J₀ *ᵥ unitary_embedding L J₀ *ᵥ v + I • unitary_embedding L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            lie_adjugation_intertwining h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have integer_matrix_one := a (B *ᵥ w)
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_antisymmetric_simultaneous_diagonalization_lie, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at integer_matrix_one
        linear_combination (-I / 2) * integer_matrix_one - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ transpose_relation L ℂ *ᵥ v) * I_sq
      have total_scale : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (M_nonsingular h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [total_scale, map_zero] at r
      exact Subtype.ext (((matrix_quadratic_form_bounds.slice_lie_algebra_structure_instance g _ c.mem).2.1 0 (zero_mem _) (by simp [anti_commutes_with_J])).unique
        ⟨(split c s.2).1, by rw [real_part_scaled_conjugate, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [real_part_scaled_conjugate, evaluated_family_in_kernel]⟩))
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, -⟩ := matrix_quadratic_form_bounds.cayley_transform_continuity_main g _ c.mem
  let U : period_domain_seminorm_axiom_bundle L J₀ → Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (unitary_embedding L J₀ * unitary_embedding L J₀ + I • unitary_embedding L J₀)) * of F
  let S : period_domain_seminorm_axiom_bundle L J₀ → triplet_structure g := fun F => ((slice c.h_lift_zmod c.τ₀).subtype ∘ₗ μ) ((1 + unitary_embedding L J₀ * unitary_embedding L J₀) * of F * (U F)⁻¹)
  have index_three : denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [m_divisible_by_three, map_zero, denominator_bound_bound_expression_positivity, ad_eq_linear_map, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.morphism_compatibility_structure τ x → matrix_factorization_of_submodule L J₀ x (denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * transpose_relation L ℂ * (denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) * B) = Bᴴ * transpose_relation L ℂ * B ∧ ∀ F, matrix_factorization_of_submodule L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := p_adic_lift_bound o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨i_two_ge_one, hc⟩ := hc _ r
    have mu : ((slice c.h_lift_zmod c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : unitary_embedding L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * unitary_embedding L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← ad_antisymmetry_lie_algebra_adjoint_properties, z, ad_eq_linear_map, ad_eq_linear_map, map_neg, map_smul]
    have ex : denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [denominator_bound_bound_expression_positivity, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : unitary_embedding L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : unitary_embedding L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize denominator_bound_bound_expression_positivity L (-ζ (co c.τ₀ τ)) = X' at i_two_ge_one
    generalize denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) = X at i_two_ge_one hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (unitary_embedding L J₀ * unitary_embedding L J₀ + I • unitary_embedding L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + unitary_embedding L J₀ * unitary_embedding L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have make_tuple : Bᴴ * transpose_relation L ℂ * unitary_embedding L J₀ = I • (Bᴴ * transpose_relation L ℂ) := by
      rw [Matrix.mul_assoc, orthogonal_complement_factorization, Matrix.mul_neg, ← Matrix.mul_assoc, show (unitary_embedding L J₀)ᵀ = (unitary_embedding L J₀)ᴴ by
        rw [unitary_embedding, ← ad_map_ofReal_compat]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => embed_injective_lie_algebra_adjoint_properties c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact eigenvector_separation fun v => by
        rw [ad_map_ofReal_compat, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 i_two_ge_one, Matrix.one_mul, tuple_x, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * transpose_relation L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * transpose_relation L ℂ = K at make_tuple
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, make_tuple,
        Matrix.smul_mul I K, make_tuple, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have off_diag_param : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, i_two_ge_one, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := eigenvector_separation fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [off_diag_param, mulVec_mulVec, unitary_embedding, ← ad_map_ofReal_compat, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, tuple_x, one_mulVec, u, off_diag_param]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, tuple_x, Matrix.one_mul]
    have l_fixes_vector_c : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := of_stab f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ l_fixes_vector_c, f2.symm ▸ f1⟩
    show ((slice c.h_lift_zmod c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ l_fixes_vector_c.isUnit]
  have denominator_nonzero_modular_units_actions : ∀ F, matrix_entrywise_analytic_complex_structure_analytic_matrices U F := fun F => (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth F)
  refine ⟨fun τ => (denominator_bound_bound_expression_positivity L (ζ (co c.τ₀ τ)) * B :), fun F => inverse_cayley_shift c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (denominator_nonzero_modular_units_actions F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - conjugate_tau c.τ₀).det ≠ 0 := fun e => (choice_q_H_pi_bound _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := matrix_entrywise_analytic_complex_structure_analytic_matrices.linear_combination_of_evaluations (ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ ζ) (((((matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth τ).sub_2 (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _)).action_preserves_membership d)).sub_2 (matrix_entrywise_analytic_complex_structure_analytic_matrices.const (c.τ₀ - conjugate_tau c.τ₀)⁻¹))
    exact (((((matrix_entrywise_analytic_complex_structure_analytic_matrices.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := surj_onto_image g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : matrix_entrywise_analytic_complex_structure_analytic_matrices S F := matrix_entrywise_analytic_complex_structure_analytic_matrices.linear_combination_of_evaluations _ (((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth F)).mul ((denominator_nonzero_modular_units_actions F).action_preserves_membership e2))
    exact ((matrix_entrywise_analytic_complex_structure_analytic_matrices.const (conjugate_tau c.τ₀)).add (((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).add a).action_preserves_membership
      (by rw [e1]; exact (choice_q_H_pi_bound _ (l1 _ o.1.1).1).2.2))).iInf_mem_x.analyticWithinAt
  · show (denominator_bound_bound_expression_positivity L _ * B)ᴴ * _ * (denominator_bound_bound_expression_positivity L _ * B) = (denominator_bound_bound_expression_positivity L _ * B)ᴴ * _ * (denominator_bound_bound_expression_positivity L _ * B)
    rw [index_three]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, g_inverse_lipschitz⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (inverse_cayley_shift c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, g_inverse_lipschitz, rfl⟩

end automorphic_forms_lie_algebra.complex_structure_analytic_matrices

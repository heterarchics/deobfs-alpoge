import Proofs.modular_form_good_decomposition
import Proofs.graded_eigenvector_decomposition
import Proofs.automorphic_approximation_transfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_path_structure
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Set Filter Topology
open theta_series_lie_algebra (exp_decay_factor real_cast_bound_at_level)
section
variable {ι κ κ' type_var : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def matrix_structured_properties (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def vector_entries_in_subalgebra (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem ring_hom_agreement_on_vanishing_elements (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem sum_preserves_S {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem matrix_structured_properties.c (A : Matrix κ κ' ℂ) : matrix_structured_properties 𝓡 fun _ => A := fun _ _ => ring_hom_agreement_on_vanishing_elements _
theorem vector_entries_in_subalgebra.c (A : κ → ℂ) : vector_entries_in_subalgebra 𝓡 fun _ => A := fun _ => ring_hom_agreement_on_vanishing_elements _
theorem matrix_structured_properties.transpose_2 (h : matrix_structured_properties 𝓡 M) : matrix_structured_properties 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem matrix_structured_properties.add (h : matrix_structured_properties 𝓡 M) (h' : matrix_structured_properties 𝓡 M') : matrix_structured_properties 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem matrix_structured_properties.submatrix_2 (h : matrix_structured_properties 𝓡 M) (c : ℂ) : matrix_structured_properties 𝓡 fun x => c • M x := fun i j => mul_mem (ring_hom_agreement_on_vanishing_elements c) (h i j)
theorem vector_entries_in_subalgebra.add (h : vector_entries_in_subalgebra 𝓡 v) (h' : vector_entries_in_subalgebra 𝓡 v') : vector_entries_in_subalgebra 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem vector_entries_in_subalgebra.sub_2 (h : vector_entries_in_subalgebra 𝓡 v) (h' : vector_entries_in_subalgebra 𝓡 v') : vector_entries_in_subalgebra 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem vector_entries_in_subalgebra.submatrix_2 (h : vector_entries_in_subalgebra 𝓡 v) (c : ℂ) : vector_entries_in_subalgebra 𝓡 fun x => c • v x := fun i => mul_mem (ring_hom_agreement_on_vanishing_elements c) (h i)
theorem vector_entries_in_subalgebra.ad {n : ℕ} (L : structure_alt_jac n) {v : ι → vec_2 n ℂ} (h : vector_entries_in_subalgebra 𝓡 v) : matrix_structured_properties 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]; exact sum_preserves_S fun l => mul_mem (h l) (ring_hom_agreement_on_vanishing_elements _)
variable [Fintype κ']
theorem matrix_structured_properties.mul {N : ι → Matrix κ' type_var ℂ} (h : matrix_structured_properties 𝓡 M) (h' : matrix_structured_properties 𝓡 N) : matrix_structured_properties 𝓡 fun x => M x * N x := fun i j => sum_preserves_S fun l => mul_mem (h i l) (h' l j)
theorem matrix_structured_properties.map_submodule_by_linear {u : ι → κ' → ℂ} (h : matrix_structured_properties 𝓡 M) (h' : vector_entries_in_subalgebra 𝓡 u) : vector_entries_in_subalgebra 𝓡 fun x => M x *ᵥ u x := fun i => sum_preserves_S fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem matrix_structured_properties.det (h : matrix_structured_properties 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact sum_preserves_S fun σ => mul_mem (ring_hom_agreement_on_vanishing_elements _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem matrix_structured_properties.action_preserves_membership (h : matrix_structured_properties 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : matrix_structured_properties 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : matrix_structured_properties 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [ring_hom_agreement_on_vanishing_elements _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def growth_subalgebra (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem growth_bound_membership_graded_complex_eigenspace {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ growth_subalgebra S t :=
  ⟨C, k, p, h⟩
theorem growth_domination {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ growth_subalgebra S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ growth_subalgebra S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem growth_polynomial_of_subanalytic {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : vector_entries_in_subalgebra (growth_subalgebra S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ growth_subalgebra S t := by
  push_cast
  refine mul_mem (ring_hom_agreement_on_vanishing_elements _) (pow_mem (add_mem (ring_hom_agreement_on_vanishing_elements _) (growth_domination (sum_preserves_S (s := Finset.univ) fun i => growth_domination (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' x y s : vec_2 n ℂ} {J : vec_2 n ℝ} {a b : sq_matrix n ℝ} {B B' B₁ : period_domain_seminorm_axiom_bundle D μ₀} {χ : vec_2 n ℚ}
  {A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ}
theorem bounded_factorial_instance {m : ℕ} {N : sq_matrix n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem p_adic_frobenius_identity (h : matrix_factorization_of_submodule D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem at_J0_eq_one (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (h : μ ∈ affine_set D μ₀) : affine_set D μ = affine_set D μ₀ ∧ good_dim D μ = good_dim D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ affine_set D μ₀ → good_dim D μ₀ ≤ good_dim D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := local_analytic_chart_existence_holds n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (p_adic_frobenius_identity (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : affine_set D μ = affine_set D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem cast_to_complex (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : structural_axioms) (h : μ₀ ∈ special_mu_set D) : bound_predicate D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := local_analytic_chart_existence_holds n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => bounded_factorial_instance (x := fun i => B' i j) (p_adic_frobenius_identity u) (by rw [u.2.2, rank_transpose, ← (at_J0_eq_one local_analytic_chart_existence_holds u.1).2, good_dim])
    (funext fun i => congrFun₂ (p_adic_frobenius_identity u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem vanishing_set_iff_equiv_invariant (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : structural_axioms) : equivariance_criterion := fun _ _ _ h _ W A => (cast_to_complex local_analytic_chart_existence_holds aut h).vanishing_set_iff_equiv_invariant A W
theorem ad_J_is_idempotent_cubed (h : is_admissible_sub D J) (x) : ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x = ad D.L ℂ (complex_vector_construction D J) *ᵥ x := by
  rw [← c_vertex_element (D := D) x]
  simp only [mulVec_add, ad_action_cubed_on_eigenspace_zero h (zero_ring_subsingleton x), (ad_action_maps_eigenspace_one h (identity_map_ofReal x)).1.2, ad_action_negates_eigenspace_two h (double_poly_map x), mulVec_neg, neg_neg]
theorem root_system_properties_root_system_killing_form (h : is_admissible_sub D J) (u : ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -x) (v : ad D.L ℂ (complex_vector_construction D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [twisted_discriminant, u, v, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg]; module
  have := ad_J_is_idempotent_cubed h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem group_action_adds_element (h : is_admissible_sub D J) (u : s ∈ G D ℂ 2) : nonunit_iff_valuation_lt_one D s *ᵥ complex_vector_construction D J = complex_vector_construction D J + s := by rw [nonunit_iff_valuation_lt_one, add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_action_negates_eigenspace_two h u, neg_neg]
theorem product_upper_set {χ : vec_2 n ℝ} (P : hermitian_complex_structure D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, special_element_data D J x → c * ‖x‖ ^ 2 ≤ -imaginary_part_pairing D χ x := by
  refine (((isCompact_sphere (0 : vec_2 n ℂ) 1).inter_right (t := {x | special_element_data D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -imaginary_part_pairing D χ x) (Continuous.continuousOn (by
      unfold imaginary_part_pairing ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.neg_2 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, imaginary_part_pairing]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [form_scalar_mult, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure data_structure_bundle (J : vec_2 n ℝ) (A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (B₁ : period_domain_seminorm_axiom_bundle D μ₀) : Prop extends bound_predicate D μ₀ where
  pu : is_admissible_sub D J
  fr : matrix_factorization_of_submodule D μ₀ (complex_vector_construction D J) B₁
  hA : ∀ c, ad D.L ℂ (complex_vector_construction D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  surjectivity_alpha : ∀ x, ad D.L ℂ (complex_vector_construction D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ eigenframe_def D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ affine_set D μ₀, ∃ J' ∈ has_relatively_compact_range D J, poly_p D ℂ *ᵥ μ = complex_vector_construction D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖real_cast_bound_at_level a *ᵥ complex_vector_construction D J‖) ^ N
def matrix_to_complex (J : vec_2 n ℝ) (A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : vec_2 (good_dim D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ complex_vector_construction D J
def inverse_determinant_scalar (A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : vec_2 n ℝ) (A : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (χ : vec_2 n ℚ) (B : period_domain_seminorm_axiom_bundle D μ₀) : ℂ := exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ lie_adjoint_and_bilinear_forms D ℂ *ᵥ A *ᵥ matrix_to_complex J A B)
theorem transpose_of_scaled_B (h : sq_matrix n ℂ) : (of (map_submodule_by_linear h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem transpose_of_group_action_B (g) : (of (entropy_bound_m B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem subalgebra_membership_of_solution {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → period_domain_seminorm_axiom_bundle D μ₀} (h : matrix_structured_properties 𝓡 fun x => of (β x)) (d : (fun x => inverse_determinant_scalar A (β x)) ∈ 𝓡) :
    vector_entries_in_subalgebra 𝓡 fun x => matrix_to_complex J A (β x) := ((h.transpose_2.mul (.c A)).action_preserves_membership d).map_submodule_by_linear (h.transpose_2.map_submodule_by_linear (.c _))
variable (K : data_structure_bundle J A B₁)
include K
theorem data_structure_bundle.solution_characterization (m : B ∈ eigenframe_def D μ₀) {c} : matrix_to_complex J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ complex_vector_construction D J :=
  ⟨fun e => by rw [← e, matrix_to_complex, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [matrix_to_complex, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem data_structure_bundle.scalar_mul_A_eq_A (u : s ∈ G D ℂ 2) : nonunit_iff_valuation_lt_one D s * A = A := eigenvector_separation fun c => by
  rw [← mulVec_mulVec, nonunit_iff_valuation_lt_one, add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_eigenvector_annihilates_s K.pu (K.hA c) u, neg_zero, add_zero]
theorem data_structure_bundle.transform_B_invariance (m : B ∈ eigenframe_def D μ₀) {g} (d : g.det ≠ 0) : matrix_to_complex J A (entropy_bound_m B g) = matrix_to_complex J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.solution_characterization ⟨μ, eigenvalue_preserved_under_right_mult d u⟩, transpose_of_group_action_B, ← mulVec_mulVec, ← mulVec_mulVec, (K.solution_characterization ⟨μ, u⟩).1 rfl]
theorem data_structure_bundle.matrix_vector_shift_by_s (m : B ∈ eigenframe_def D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ matrix_to_complex J A (map_submodule_by_linear (nonunit_iff_valuation_lt_one D s) B) = A *ᵥ matrix_to_complex J A B + s := by
  obtain ⟨σ, rfl⟩ := K.surjectivity_alpha s (ad_action_negates_eigenspace_two K.pu u)
  rw [← mulVec_add, (K.solution_characterization (m.elim fun _ v => ⟨_, K.neg_action_preserves_relation u v⟩) (c := matrix_to_complex J A B + σ)).2]
  rw [transpose_of_scaled_B, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.scalar_mul_A_eq_A u, group_action_adds_element K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.solution_characterization m).1 rfl]
theorem data_structure_bundle.analytic (m : B ∈ eigenframe_def D μ₀) : inverse_determinant_scalar A ∈ analytic B ∧ vector_entries_in_subalgebra (analytic B) (matrix_to_complex J A) :=
  have h : matrix_structured_properties (analytic_path_structure.analytic B) fun x => of x := coefficient_analytic B
  have d : inverse_determinant_scalar A ∈ analytic_path_structure.analytic B := AnalyticAt.inv (h.transpose_2.mul (.c A)).det (K.tr B m)
  ⟨d, subalgebra_membership_of_solution h d⟩
theorem data_structure_bundle.at_zero_graded_complex_eigenspace_2 : poly_degree_bound_structure D μ₀ 1 0 (inverse_determinant_scalar A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.analytic m).1, fun B _ g d => by
  rw [inverse_determinant_scalar, transpose_of_group_action_B, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, inverse_determinant_scalar], fun s u B _ => by
  rw [inverse_determinant_scalar, transpose_of_scaled_B, Matrix.mul_assoc, K.scalar_mul_A_eq_A u, inverse_determinant_scalar]; simp [exp_decay_factor, bounded_of_le, dotProduct]⟩
theorem data_structure_bundle.for_all_chi (χ) : poly_degree_bound_structure D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ analytic_path_structure.analytic _ from
  sum_preserves_S fun i => mul_mem (ring_hom_agreement_on_vanishing_elements _) ((matrix_structured_properties.c _).map_submodule_by_linear ((matrix_structured_properties.c A).map_submodule_by_linear (K.analytic m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.transform_B_invariance m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.matrix_vector_shift_by_s m u, mulVec_add, (e_operators_on_grade_two u).2.2, dotProduct_add, add_mul_single_index_vector_analyticity, mul_comm, ex]⟩
theorem data_structure_bundle.property_N (u : preserves_structure D μ₀ a) : fixed_weight_structure D a := ⟨u.2.1, fun _ => involution_fixes_G2_complex u, by
  obtain ⟨J', -, e⟩ := K.pt _ (transition_matrix_preserves_eigenspace u K.fr.1)
  have := congrArg star e
  rw [← coe_real_complex_maps_agree.1, star_commutes_real_matrix_mul, star_commutes_real_matrix_mul, star_J, star_J, coe_real_complex_maps_agree.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem data_structure_bundle.of_symm_c (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x - ad D.L ℂ (complex_vector_construction D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.surjectivity_alpha ((2 : ℂ)⁻¹ • (ad D.L ℂ (complex_vector_construction D J) *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ x - ad D.L ℂ (complex_vector_construction D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, ad_J_is_idempotent_cubed K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (complex_vector_construction D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem data_structure_bundle.modular_form_norm_estimates (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) : ∃ C : ℝ, ∀ a b, preserves_structure D μ₀ a → preserves_structure D μ₀ b → a * b = 1 → ∃ J' η, is_admissible_sub D J' ∧
    poly_p D ℂ *ᵥ real_cast_bound_at_level a *ᵥ complex_vector_construction D J = complex_vector_construction D J' ∧ ‖inverse_determinant_scalar A (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖inverse_determinant_scalar A (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖⁻¹ ^ 2 ∧ special_element_data D J η ∧
    (∀ χ, hermitian_complex_structure D J (bounded_of_le ℝ (-χ)) → ‖ex J A χ (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖ ≤ Real.exp (imaginary_part_pairing D (bounded_of_le ℝ (-χ)) η)) ∧
    ad D.L ℂ (complex_vector_construction D J') *ᵥ (poly_q D ℂ *ᵥ real_cast_bound_at_level a *ᵥ bounded_of_le ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := uniform_bound_on_J_prime K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (transition_matrix_preserves_eigenspace u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.property_N u) (K.property_N v) e p q
  have abs_le_one_cases := det_is_involution K.pu (K.property_N v)
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := exists_valuation K.pu (K.property_N u) (K.property_N v) e (η := -(A *ᵥ matrix_to_complex J A (map_submodule_by_linear (real_cast_bound_at_level b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.of_symm_c (real_cast_bound_at_level b *ᵥ (complex_vector_construction D J + -(A *ᵥ matrix_to_complex J A (map_submodule_by_linear (real_cast_bound_at_level b) B₁))))
    rw [mulVec_mulVec _ _ (real_cast_bound_at_level b), ← transpose_of_scaled_B, mulVec_add (of _)ᵀ, mulVec_neg, (K.solution_characterization (reachable_set_preserved_by_transition v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖inverse_determinant_scalar A (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖⁻¹ = ‖(1 + projection_matrix D J * (real_cast_bound_at_level b - 1)).det‖ * ‖(1 + q_bracket_bound D J * (real_cast_bound_at_level b - 1)).det‖ := by
    rw [inverse_determinant_scalar, norm_inv, inv_inv, ← norm_mul, ← bounded_det K.pu (K.property_N v), show projection_matrix D J + q_bracket_bound D J + lie_adjoint_and_bilinear_forms D ℂ = A * (of B₁)ᵀ from eigenvector_separation fun x => by
      rw [← mulVec_mulVec, K.of_symm_c]
      conv_rhs => rw [← c_vertex_element (D := D) x]
      simp only [projection_matrix, q_bracket_bound, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (ad_action_maps_eigenspace_one K.pu (identity_map_ofReal x)).1.2,
        ad_action_negates_eigenspace_two K.pu (double_poly_map x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, transpose_of_scaled_B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from eigenvector_separation fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, has_relatively_compact_range.nondegenerate_implies_pure p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 abs_le_one_cases), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ eta2_over_eta3_cubed⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) abs_le_one_cases) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show unit_conjugate (bounded_of_le ℝ (-χ)) = -bounded_of_le ℂ χ from funext fun i => by simp [unit_conjugate, bounded_of_le], mulVec_neg _ (lie_adjoint_and_bilinear_forms D ℂ), neg_dotProduct_neg] at this
    rw [ex, norm_graded_complex_eigenspace, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem data_structure_bundle.for_ex_J_A_chi (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (P : hermitian_complex_structure D J (bounded_of_le ℝ (-χ))) : main_structure_graded_algebra_evaluation_complex B₁ 0 χ (ex J A χ) := ⟨K.for_all_chi χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.modular_form_norm_estimates cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem data_structure_bundle.at_zero_graded_complex_eigenspace_3 (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (i) : main_structure_graded_algebra_evaluation_complex B₁ 0 0 fun B => ((1 - lie_adjoint_and_bilinear_forms D ℂ) *ᵥ A *ᵥ matrix_to_complex J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((matrix_structured_properties.c _).map_submodule_by_linear ((matrix_structured_properties.c A).map_submodule_by_linear (K.analytic m).2) i), fun B m g d => by
    rw [K.transform_B_invariance m d, pow_zero, mul_one], fun s u B m => by
    rw [K.matrix_vector_shift_by_s m u, mulVec_add, sub_mulVec _ _ s, (e_operators_on_grade_two u).2.2]; simp [exp_decay_factor, bounded_of_le, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.modular_form_norm_estimates cone
  obtain ⟨C, N, -, q⟩ := (matrix_structured_properties.c (1 - lie_adjoint_and_bilinear_forms D ℂ)).map_submodule_by_linear ((matrix_structured_properties.c A).map_submodule_by_linear (subalgebra_membership_of_solution (J := J) (A := A) (𝓡 := growth_subalgebra {a | preserves_structure D μ₀ a} weight_function_sieve_bilinear_intersection_axioms) (β := fun a => map_submodule_by_linear (real_cast_bound_at_level a) B₁)
    (matrix_structured_properties.mul (matrix_structured_properties.transpose_2 (M := real_cast_bound_at_level) fun i j => growth_bound_membership_graded_complex_eigenspace 1 1 zero_le_one fun a _ => by simpa [real_cast_bound_at_level] using .inr (z_le_gamma a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (matrix_norm_at_least_one a) ▸ q a v⟩
theorem data_structure_bundle.c_vertex_element (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (P : hermitian_complex_structure D J (bounded_of_le ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∃ s ∈ G D ℝ 2,
    weight_function_sieve_bilinear_intersection_axioms (a * nonunit_iff_valuation_lt_one D s) * ‖(inverse_determinant_scalar A * ex J A χ) (map_submodule_by_linear (real_cast_bound_at_level a) B₁)‖ ^ (N + 1) ≤ C ∧ weight_function_sieve_bilinear_intersection_axioms (a * nonunit_iff_valuation_lt_one D s)⁻¹ * ‖(inverse_determinant_scalar A * ex J A χ) (map_submodule_by_linear (real_cast_bound_at_level a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.modular_form_norm_estimates cone
  obtain ⟨κ, kappa_witness, q⟩ := product_upper_set P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 abs_le_one_cases main_result_step_three linear_bound_coefficient main_result_final main_classification_result using fun b (v : preserves_structure D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : sq_matrix n ℝ → ℝ, ∀ a, ‖(inverse_determinant_scalar A * ex J A χ) (map_submodule_by_linear (real_cast_bound_at_level a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, preserves_structure D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖inverse_determinant_scalar A (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (reachable_set_preserved_by_transition v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖ := norm_pos_iff.2 (ne_zero_graded_complex_eigenspace _)
    have x1 := main_result_final b v χ P
    have c0_prime_bound := x1.trans (Real.exp_le_one_iff.2 ((linear_bound_coefficient b v).le P))
    have n0_times_c0_cubed_bound := abs_le_one_cases b v
    have delta_le_v0_times_two_pow_T := (le_inv_mul_iff₀ kappa_witness).2 ((q _ (linear_bound_coefficient b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le n0_times_c0_cubed_bound).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ n0_times_c0_cubed_bound x0.le c0_prime_bound, (main_result_step_three b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le c0_prime_bound))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖inverse_determinant_scalar A (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖ * ‖ex J A χ (map_submodule_by_linear (real_cast_bound_at_level b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : vector_entries_in_subalgebra (growth_subalgebra {a | preserves_structure D μ₀ a} fun a => (ε a)⁻¹) fun b => complex_vector_construction D (Y b) := (vector_entries_in_subalgebra.submatrix_2 (v := fun b => unit_conjugate (Y b)) (fun i => growth_bound_membership_graded_complex_eigenspace _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).sub_2 (.c _)
  have v2 := (v1.ad D.L).map_submodule_by_linear (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : vector_entries_in_subalgebra (growth_subalgebra {a | preserves_structure D μ₀ a} fun a => (ε a)⁻¹) fun b => poly_q D ℂ *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ bounded_of_le ℂ D.w := fun i => growth_domination (add_mem (v2 i)
    (growth_domination (f := fun b => star (ad D.L ℂ (complex_vector_construction D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := main_classification_result b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, star_ad_mul_v, ← coe_real_complex_maps_agree.2.1, star_commutes_real_matrix_mul, star_commutes_real_matrix_mul, ← real_complex_coe_ring_hom_agrees, star_coe_real_eq_self, real_complex_coe_ring_hom_agrees, coe_real_complex_maps_agree.2.1, star_J, ad_subtractive_simultaneous_diagonalization_lie, ad_negation_simultaneous_diagonalization_lie, sub_mulVec, neg_mulVec, ← W,
        group_G_membership.1 (identity_map_ofReal _), star_zero] at k'
      exact congrArg (‖· i‖) (show poly_q D ℂ *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ bounded_of_le ℂ D.w = ad D.L ℂ (complex_vector_construction D (Y b)) *ᵥ η b + star (ad D.L ℂ (complex_vector_construction D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, schwarz_form_and_metric_smoothness, x⟩ := growth_polynomial_of_subanalytic ((v1.add ((v1.ad D.L).map_submodule_by_linear v3)).sub_2 (((v3.ad D.L).map_submodule_by_linear ((v1.ad D.L).map_submodule_by_linear v3)).submatrix_2 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (double_poly_map (b⁻¹ *ᵥ bounded_of_le ℝ D.w))
  have u' := (K.grp _ _ u (K.gamma_in_level3_implies_L_property m)).1
  have k := (K.property_N u).commutator_x (bounded_of_le ℂ D.w) (complex_vector_construction D J)
  rw [← W, group_G_membership.1 (element_in_zero_eigenspace K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have matrix_right_inverse := congrArg (poly_q D ℂ *ᵥ ·) k
  have matrix_left_inverse := congrArg (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ·) k
  simp only [(commutator_span (real_cast_bound_at_level b⁻¹ *ᵥ _) _).2, (K.property_N u).w, ← W.eq_1, c2 b v, group_G_membership.1 (identity_map_ofReal _), group_G_membership.1 (double_poly_map _), mulVec_zero, ad_antisymmetric_simultaneous_diagonalization_lie _ (complex_vector_construction D (Y b)),
    ad_action_negates_eigenspace_two (c1 b v) (double_poly_map _), Nat.cast_one, one_smul] at matrix_right_inverse matrix_left_inverse
  have integer_matrix_one := z _ u'
  rw [conj_mul_multiplicative, conj_cayley_transform_commutes, ← mulVec_mulVec, group_action_adds_element K.pu (real_to_complex_G_embedding m), mulVec_add, involution_fixes_G2_complex u (real_to_complex_G_embedding m), ← S.c_vertex_element (D := D) (real_cast_bound_at_level b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show lie_adjoint_and_bilinear_forms D ℂ *ᵥ _ + unit_conjugate _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (poly_q D ℂ *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ bounded_of_le ℂ D.w) *ᵥ poly_q D ℂ *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ complex_vector_construction D J) by
      rw [show unit_conjugate _ = (2 : ℂ)⁻¹ • lie_adjoint_and_bilinear_forms D ℂ *ᵥ real_cast_bound_at_level b⁻¹ *ᵥ bounded_of_le ℂ D.w by
        rw [← real_complex_coe_ring_hom_agrees, ← coe_real_complex_maps_agree.2.2, real_cast_bound_at_level, real_cast_bound_at_level, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding]; exact funext fun i => by simp [unit_conjugate, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • matrix_left_inverse, add_neg_eq_zero.1 matrix_right_inverse.symm, ← sub_eq_add_neg] at integer_matrix_one
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : sq_matrix n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → weight_function_sieve_bilinear_intersection_axioms a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (matrix_norm_at_least_one a))).trans ?_
    rw [weight_function_sieve_bilinear_intersection_axioms, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • lie_adjoint_and_bilinear_forms D ℝ *ᵥ b⁻¹ *ᵥ bounded_of_le ℝ D.w = σ at m u' integer_matrix_one
  rw [show b * nonunit_iff_valuation_lt_one D (-σ) = (b⁻¹ * nonunit_iff_valuation_lt_one D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * nonunit_iff_valuation_lt_one D (-σ) = nonunit_iff_valuation_lt_one D (-σ) * b by rw [nonunit_iff_valuation_lt_one, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (nonunit_iff_valuation_lt_one D σ), cayley_transform_neg_mul m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (integer_matrix_one i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (integer_matrix_one i j)).trans x1⟩
omit K
theorem eventually_in_graded_complex_eigenspace {ψ : vec_2 n ℚ} (P : hermitian_complex_structure D J (bounded_of_le ℝ (-ψ))) (χ : vec_2 n ℚ) : ∀ᶠ m : ℕ in atTop, hermitian_complex_structure D J (bounded_of_le ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (bounded_of_le ℝ χ)).const_sub (bounded_of_le ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (predicate_local_constancy P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show bounded_of_le ℝ (-(χ + m • ψ)) = (m : ℝ) • (bounded_of_le ℝ (-ψ) - (m : ℝ)⁻¹ • bounded_of_le ℝ χ) from funext fun i => by
    simp [bounded_of_le, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def matrix_inverse_data (D : theta_structure_torus_fourier_theta_series n) (μ : vec_2 n ℂ) (X : Set (vec_2 n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (vec_2 m ℂ)) (Φ : _ → vec_2 n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem mem_open_map_mul (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : structural_axioms) (h : μ₀ ∈ special_mu_set D) : ∃ B₀ : period_domain_seminorm_axiom_bundle D μ₀, ∃ k χ E, good_data_structure_graded_complex_eigenspace B₀ k χ E := by
  have c := cast_to_complex local_analytic_chart_existence_holds aut h
  obtain ⟨J, v₀, s₀, pu, boolean_component_weight, hs, e0⟩ := id h
  have dq := fun μ => height_bound_iff_monic_polynomial (μ := μ) pu boolean_component_weight hs
  rw [← show μ₀ = iterated_twist D J v₀ s₀ from e0] at dq
  have m : complex_vector_construction D J ∈ affine_set D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := transform_action_identities pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.c_vertex_element (D := D) (iterated_twist D J 0 0), a, b, c, show unit_conjugate (0 : vec_2 n ℝ) = 0 from funext fun _ => ofReal_zero, complex_vector_construction]; simp⟩
  obtain ⟨de, indicator_vec⟩ := at_J0_eq_one local_analytic_chart_existence_holds m
  obtain ⟨B₀, A, Ω, Φ, op, commutator_maps_B_to_L, hA, ad_orthogonality, f⟩ : matrix_inverse_data D (complex_vector_construction D J) (affine_set D μ₀) (good_dim D μ₀) := by
    rw [← de, ← indicator_vec]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, -⟩ := local_analytic_chart_existence_holds n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, fun w v => ⟨(a3 w v).continuousAt, (iterate_ack_four_le_ack_six w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, preserves_structure D (complex_vector_construction D J) a ↔ preserves_structure D μ₀ a from fun a => by simp only [preserves_structure, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (complex_vector_construction D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have mul_e2_eq_self : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, ad_orthogonality, transpose_one, one_mulVec]
  obtain ⟨fb, ratio_sequence, d_dx2, f1, f2⟩ : ∃ fb : _ → period_domain_seminorm_axiom_bundle D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, matrix_factorization_of_submodule D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ complex_vector_construction D J = B₀ᵀ *ᵥ complex_vector_construction D J - w := by
    refine ⟨fun w => map_submodule_by_linear (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨commutator_maps_B_to_L.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : matrix_structured_properties (analytic x) fun w => ad D.L ℂ (-(A *ᵥ w)) := vector_entries_in_subalgebra.ad _ fun i => neg_mem
        ((matrix_structured_properties.c A).map_submodule_by_linear (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((matrix_structured_properties.c 1).add a).add ((a.mul a).submatrix_2 _)).transpose_2.mul (.c B₀)) i j
    all_goals simp only [transpose_of_scaled_B, Equiv.apply_symm_apply, mul_e2_eq_self, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg,
      root_system_properties_root_system_killing_form pu (hA' _) (hA' _), ad_antisymmetric_simultaneous_diagonalization_lie _ (complex_vector_construction D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have l_fixes_vector_c : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => eigenvector_separation fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = entropy_bound_m (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := commutator_maps_B_to_L.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (d_dx2 w v) u
    rw [transpose_of_group_action_B, Matrix.mul_assoc, l_fixes_vector_c, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := commutator_maps_B_to_L.surjOn m
  have K : data_structure_bundle J A (fb w₀) := ⟨c, pu, e1 ▸ d_dx2 w₀ o, hA', f1 w₀, fun x u => bounded_factorial_instance (N := ad D.L ℂ (complex_vector_construction D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [l_fixes_vector_c] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans indicator_vec.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (transform_action_identities (has_relatively_compact_range.nondegenerate_implies_pure a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → B₀ᵀ *ᵥ complex_vector_construction D J - matrix_to_complex J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ complex_vector_construction D J - matrix_to_complex J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = entropy_bound_m (fb (B₀ᵀ *ᵥ complex_vector_construction D J - matrix_to_complex J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show matrix_to_complex J A B = B₀ᵀ *ᵥ complex_vector_construction D J - w by
      rw [v.2.2.2, K.transform_B_invariance ⟨_, d_dx2 w v.1⟩ v.2.2.1, K.solution_characterization ⟨_, d_dx2 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (predicate_local_constancy (show hermitian_complex_structure D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : hermitian_complex_structure D J (bounded_of_le ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, inverse_determinant_scalar A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ complex_vector_construction D J - matrix_to_complex J A B, fun B => ((of B)ᵀ * A)ᵀ, op, ratio_sequence,
    fun w v => ⟨_, d_dx2 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((vector_entries_in_subalgebra.c _).sub_2 (K.analytic ⟨μ, u⟩).2), ((matrix_structured_properties.transpose_2 (𝓡 := analytic B) (M := fun x => of x)
      (coefficient_analytic B)).mul (.c A)).transpose_2.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.at_zero_graded_complex_eigenspace_2.mul (K.for_all_chi (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (ne_zero_graded_complex_eigenspace _), K.c_vertex_element cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, schwarz_form_and_metric_smoothness, q⟩ := (((matrix_structured_properties.c (of (fb w₀))ᵀ).mul (N := fun a => real_cast_bound_at_level a⁻¹) (𝓡 := growth_subalgebra {a | preserves_structure D μ₀ a} fun a => 1 + ‖real_cast_bound_at_level a *ᵥ complex_vector_construction D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := continuous_bounded_on_ball_graded_complex_eigenspace (φ := fun μ : vec_2 n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (commutator_maps_B_to_L.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := real_imag_parts_preserve_G s1
    have a2 := (c.grp _ _ a1 (c.gamma_in_level3_implies_L_property p1)).1
    have s2 := (G D ℂ 2).smul_mem I (real_to_complex_G_embedding t1)
    have at_5 : star (I • unit_conjugate t') = -(I • unit_conjugate t') := by rw [star_smul, star_coe_real_eq_self, star_def, conj_I, neg_smul]
    rw [← nonunit_iff_valuation_lt_one, ← cayley_transform_additive (real_to_complex_G_embedding p1) s2, ← conj_cayley_transform_commutes, ← mul_assoc, ← real_cast_bound_at_level, ← conj_mul_multiplicative] at e
    generalize a * nonunit_iff_valuation_lt_one D p = a' at a2 e
    generalize I • unit_conjugate t' = σ at s2 at_5 e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, star_commutes_real_matrix_mul, ← (K.property_N a2).commutator_x, group_action_adds_element pu s2, star_add, at_5, star_J, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (involution_fixes_G2_complex a2 s2)
      simp only [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, ad_self_zero, ad_on_w_gives_negative_scalar (element_in_zero_eigenspace pu), ad_on_w_gives_negative_scalar s2, ad_action_negates_eigenspace_two pu s2, ad_antisymmetric_simultaneous_diagonalization_lie σ (complex_vector_construction D J)]
      module
    have one_le_y_x := c.neg_action_preserves_relation (neg_mem s2) (eigenvalue_transfer_under_matrix (of_real_implies_complex (c.grp _ _ a2 a2).2.2.1) (det_of_transition_matrix_nonzero (c.grp _ _ a2 a2).2) (transition_matrix_preserves_eigenspace a2 m)
      (by rw [mulVec_mulVec, ← conj_mul_multiplicative, nonsing_inv_mul _ a2.1.isUnit, one_is_one, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← involution_commutes_cayley a2 s2, ← e] at one_le_y_x
    obtain ⟨g, d, y2⟩ := c.two _ _ _ one_le_y_x (d_dx2 y v)
    have h_zero_set_cover := congrArg det (l_fixes_vector_c y)
    rw [y2, transpose_of_group_action_B, transpose_of_scaled_B, transpose_of_scaled_B, Matrix.mul_assoc, Matrix.mul_assoc, K.scalar_mul_A_eq_A (neg_mem s2), det_mul, det_transpose, det_one] at h_zero_set_cover
    have def_delta_weighted_term := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, group_action_adds_element pu s2, mulVec_add, involution_fixes_G2_complex a2 s2, add_sub_cancel_right] at def_delta_weighted_term
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, def_delta_weighted_term.1, (inv_eq_of_mul_eq_one_right h_zero_set_cover).symm ▸ (q _ a2).trans def_delta_weighted_term.2⟩
  · have s : A *ᵥ matrix_to_complex J A B' - A *ᵥ matrix_to_complex J A B ∈ G D ℂ 2 := by
      have : (1 - lie_adjoint_and_bilinear_forms D ℂ) *ᵥ A *ᵥ matrix_to_complex J A B = (1 - lie_adjoint_and_bilinear_forms D ℂ) *ᵥ A *ᵥ matrix_to_complex J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.at_zero_graded_complex_eigenspace_3 cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = lie_adjoint_and_bilinear_forms D ℂ *ᵥ (A *ᵥ matrix_to_complex J A B' - A *ᵥ matrix_to_complex J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact double_poly_map _
    have := (st _ _ (c.neg_action_preserves_relation s u)).2.1
    rw [← mul_e2_eq_self (matrix_to_complex _ _ _), K.matrix_vector_shift_by_s ⟨_, u⟩ s, add_sub_cancel, mul_e2_eq_self, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, cayley_transform_neg_mul s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((eventually_in_graded_complex_eigenspace P χ).and (eventually_in_graded_complex_eigenspace P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.for_ex_J_A_chi cone u, K.for_ex_J_A_chi cone v, fun _ _ => ne_zero_graded_complex_eigenspace _, fun _ _ => ne_zero_graded_complex_eigenspace _⟩
theorem holds_graded_complex_eigenspace_3 (cone : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : structural_axioms) : separation_and_eigenvalue_conditions := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := mem_open_map_mul cone local_analytic_chart_existence_holds aut h; K.analytic_implies_invariance_instance A
end automorphic_transfer_framework.analytic_path_structure

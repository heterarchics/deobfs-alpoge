import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma differentiable_on_determinant {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma inverse_matrix_differentiable_on {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((differentiable_on_determinant h).inv hd).mul (differentiable_on_determinant fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma difference_of_elements_nonsingular (block_decomp_2 : block_matrix_decomposition_2) {τ₀ τ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (h : τ ∈ symm_implies g) :
    (τ - conjugate_tau τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := block_decomp_2 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - conjugate_tau τ₀)⁻¹ + co τ₀ τ = (τ - conjugate_tau τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def second_order_difference {m : ℕ} (b : Fin m → triplet_structure g) (c : Fin m → ℂ) : triplet_structure g := ∑ k, c k • b k

private def deformation_map_matrix_quadratic_form_bounds (τ₀ : triplet_structure g) (W : indexed_function g ℂ) (s : triplet_structure g) : triplet_structure g :=
  tau_matrix τ₀ * (1 - evaluated_family_in_kernel τ₀ s) * primrec_fst_of_tuple W (filter_mul_step τ₀ + (2 : ℂ) • evaluated_family_in_kernel τ₀ s) * (1 + evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀

private lemma bilinear_map_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : indexed_function g R) (Y : matrix_over g R) :
    (primrec_fst_of_tuple v Y).map f = primrec_fst_of_tuple (v.map f) (Y.map f) := by
  ext i j
  simp [primrec_fst_of_tuple, map_sum, map_mul]

private lemma exists_polynomial_eval_matching_deformation {m : ℕ} (τ₀ : triplet_structure g) (b : Fin m → triplet_structure g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) ⊕ Fin m) ℂ,
      ∀ (W : indexed_function g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = deformation_map_matrix_quadratic_form_bounds τ₀ W (second_order_difference b c) p.1 p.2 := by
  classical
  let main_structure_valuation_subgroup_factorization : ℂ →+* MvPolynomial (((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) ⊕ Fin m) ℂ := C
  let right_block_submatrix := ∑ k, (X (Sum.inr k) : MvPolynomial (((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) ⊕ Fin m) ℂ) • (b k).map main_structure_valuation_subgroup_factorization
  let minor_determinant_height_and_lattice_definitions := (extract_row_from_torus (conjugate_tau τ₀)).map main_structure_valuation_subgroup_factorization * right_block_submatrix * (tau_matrix (conjugate_tau τ₀)).map main_structure_valuation_subgroup_factorization
  let WP : indexed_function g (MvPolynomial (((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let polynomial_expression_quadratic_form_packing_bounds := (tau_matrix τ₀).map main_structure_valuation_subgroup_factorization * (1 - minor_determinant_height_and_lattice_definitions) * primrec_fst_of_tuple WP ((filter_mul_step τ₀).map main_structure_valuation_subgroup_factorization + main_structure_valuation_subgroup_factorization 2 • minor_determinant_height_and_lattice_definitions) * (1 + minor_determinant_height_and_lattice_definitions) * (extract_row_from_torus τ₀).map main_structure_valuation_subgroup_factorization
  refine ⟨fun p => polynomial_expression_quadratic_form_packing_bounds p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map main_structure_valuation_subgroup_factorization).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [main_structure_valuation_subgroup_factorization]
  have hs : right_block_submatrix.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = second_order_difference b c := by
    ext i j
    simp [right_block_submatrix, second_order_difference, main_structure_valuation_subgroup_factorization, Matrix.sum_apply]
  have hxi : minor_determinant_height_and_lattice_definitions.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = evaluated_family_in_kernel τ₀ (second_order_difference b c) := by
    simp only [minor_determinant_height_and_lattice_definitions, Matrix.map_mul, hC, hs, evaluated_family_in_kernel]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : polynomial_expression_quadratic_form_packing_bounds.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = deformation_map_matrix_quadratic_form_bounds τ₀ W (second_order_difference b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (minor_determinant_height_and_lattice_definitions i j) = evaluated_family_in_kernel τ₀ (second_order_difference b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - minor_determinant_height_and_lattice_definitions).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - evaluated_family_in_kernel τ₀ (second_order_difference b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + minor_determinant_height_and_lattice_definitions).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + evaluated_family_in_kernel τ₀ (second_order_difference b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((filter_mul_step τ₀).map main_structure_valuation_subgroup_factorization + main_structure_valuation_subgroup_factorization 2 • minor_determinant_height_and_lattice_definitions).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        filter_mul_step τ₀ + (2 : ℂ) • evaluated_family_in_kernel τ₀ (second_order_difference b c) := by
      ext i j; simp [main_structure_valuation_subgroup_factorization, hx]
    simp only [polynomial_expression_quadratic_form_packing_bounds, deformation_map_matrix_quadratic_form_bounds, Matrix.map_mul, hC, bilinear_map_commutes_with_ring_hom, hW, h1, h2, h3]
  show eval _ (polynomial_expression_quadratic_form_packing_bounds p.1 p.2) = _
  rw [← key]; rfl

private lemma map_additive_matrix_quadratic_form_bounds (W : indexed_function g ℂ) (Y Z : matrix_over g ℂ) : primrec_fst_of_tuple W (Y + Z) = primrec_fst_of_tuple W Y + primrec_fst_of_tuple W Z := by
  ext i j
  simp [primrec_fst_of_tuple, mul_add, Finset.sum_add_distrib]

private lemma map_homogeneous_matrix_quadratic_form_bounds (W : indexed_function g ℂ) (e : ℂ) (Y : matrix_over g ℂ) : primrec_fst_of_tuple W (e • Y) = e • primrec_fst_of_tuple W Y := by
  ext i j
  simp [primrec_fst_of_tuple, Finset.mul_sum, mul_left_comm]

private lemma linear_map_scalar_mul_matrix_quadratic_form_bounds (τ₀ s : triplet_structure g) (e : ℂ) : evaluated_family_in_kernel τ₀ (e • s) = e • evaluated_family_in_kernel τ₀ s := by
  simp [evaluated_family_in_kernel, Matrix.mul_smul, Matrix.smul_mul]

private lemma deformation_cubic_expansion (τ₀ : triplet_structure g) (W : indexed_function g ℂ) (s : triplet_structure g) (e : ℂ) :
    deformation_map_matrix_quadratic_form_bounds τ₀ W (e • s) = tau_matrix τ₀ * primrec_fst_of_tuple W (filter_mul_step τ₀) * extract_row_from_torus τ₀ +
      e • (tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) + primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀)) *
        extract_row_from_torus τ₀) +
      e ^ 2 • (tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s)) -
        evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀) +
      e ^ 3 • (tau_matrix τ₀ * (-(evaluated_family_in_kernel τ₀ s * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s)) * evaluated_family_in_kernel τ₀ s)) * extract_row_from_torus τ₀) := by
  simp only [deformation_map_matrix_quadratic_form_bounds, linear_map_scalar_mul_matrix_quadratic_form_bounds, map_additive_matrix_quadratic_form_bounds, map_homogeneous_matrix_quadratic_form_bounds]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma deformation_has_derivative_at_zero (τ₀ : triplet_structure g) (W : indexed_function g ℂ) (s : triplet_structure g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => deformation_map_matrix_quadratic_form_bounds τ₀ W (e • s) i j)
      ((tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) + primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀)) *
        extract_row_from_torus τ₀) i j) 0 := by
  simp_rw [deformation_cubic_expansion]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) + primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀)) *
    extract_row_from_torus τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((tau_matrix τ₀ * primrec_fst_of_tuple W (filter_mul_step τ₀) * extract_row_from_torus τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s)) -
        evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((tau_matrix τ₀ * (-(evaluated_family_in_kernel τ₀ s * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s)) * evaluated_family_in_kernel τ₀ s)) * extract_row_from_torus τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma eval_of_mapped_matrix_sum {m : ℕ} (A₀ : triplet_structure g) (b : Fin m → triplet_structure g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + second_order_difference b c := by
  ext i j
  simp [second_order_difference, Matrix.sum_apply, map_sum]

private lemma exists_polynomial_root_for_inverse_entry {m : ℕ} (A₀ B : triplet_structure g) (b : Fin m → triplet_structure g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + second_order_difference b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + second_order_difference b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have is_unit_preserved_under_ring_map : AP.map (eval c) = A₀ + second_order_difference b c := eval_of_mapped_matrix_sum A₀ b c
  have differentiability_of_matrix_determinant : eval c AP.det = (A₀ + second_order_difference b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, is_unit_preserved_under_ring_map]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + second_order_difference b c).adjugate p.1 p.2 := by
    rw [← is_unit_preserved_under_ring_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, differentiability_of_matrix_determinant] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, differentiability_of_matrix_determinant, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end matrix_quadratic_form_bounds

open Matrix Complex MvPolynomial matrix_quadratic_form_bounds in
theorem matrix_quadratic_form_bounds.group_action_height_bounds.hypotheses_for_monodromy : matrix_quadratic_form_bounds.block_matrix_decomposition_2 → matrix_quadratic_form_bounds.transfer_data_structure_lie_adjugation_intertwining → matrix_quadratic_form_bounds.saturation_subalgebra → matrix_quadratic_form_bounds.transcendence_degree_submodule_bound → matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds → matrix_quadratic_form_bounds.real_part_adjoint_identity → matrix_quadratic_form_bounds.analytic_diophantine_approximation := by
  intro block_decomp_2 intertwining_data saturation_subalgebra_3 h_admissible_5 h_component_3 boolean_component_adm g 𝔥 𝔩 N v τ w hτ hw hrk hw0 boolean_component_weight hadm h_dom h_intro_b
  classical
  set τ₀ := τ 0 with h_tau0_nonneg
  have h₀ : τ₀ ∈ symm_implies g := hadm.1
  obtain ⟨co_intertwining, h_intertwining_2, h_intertwining_4, -⟩ := block_decomp_2 g τ₀ h₀
  obtain ⟨h_mu_bound_2, h_weyl_norm, h_vf_bound⟩ := boolean_component_adm g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((intertwining_data g τ₀ h₀).2.2.2 𝔩 h_dom).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → triplet_structure g := fun k => (b k : triplet_structure g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g := fun t ht => (h_intro_b t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (saturation_subalgebra_3 g 𝔩 τ₀ h_dom (τ t) (hsg t ht)).1 (h_intro_b t ht).1
  have h_second_order_diff_eq : ∀ x ∈ slice 𝔩 τ₀, second_order_difference bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, second_order_difference bv (c t) = co τ₀ (τ t) :=
    fun t ht => h_second_order_diff_eq _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← h_tau0_nonneg, h_intertwining_4]
  have hc : smooth_decay_condition c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine inverse_matrix_differentiable_on (A := fun t => τ t - conjugate_tau τ₀) (fun a b' => ?_)
      (fun t ht => difference_of_elements_nonsingular block_decomp_2 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := exists_polynomial_eval_matching_deformation τ₀ bv
  have jacobian_nondegenerate : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (matrix_eq_entrywise w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := co_intertwining (τ t) (hsg t ht)
    have hk : good_matrix_predicate (w t) (inverse_cayley_shift τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (h_intro_b t ht).2
    have h0 := h_weyl_norm _ hd.1 (w t) hk
    rw [show matrix_eq_entrywise w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [deformation_map_matrix_quadratic_form_bounds, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] triplet_structure g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = second_order_difference bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have homogeneous_poly_deriv_at_zero : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (matrix_eq_entrywise w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := second_order_difference bv y with hs
    have group_action_jet_smoothness : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : indexed_function g ℂ := v.map (Int.cast : ℤ → ℂ)
    have h_sum_elim_eq : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (matrix_eq_entrywise w 0) (c 0 + e • y)) (E p)) =
        fun e => deformation_map_matrix_quadratic_form_bounds τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show matrix_eq_entrywise w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [second_order_difference, hs, Finset.smul_sum, smul_smul]
    have hD : tau_matrix τ₀ * ((2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) + primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀)) *
        extract_row_from_torus τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [h_sum_elim_eq, (deformation_has_derivative_at_zero τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (h_vf_bound 𝔥 N v hadm boolean_component_weight).1
    have hinner : (2 : ℂ) • primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) + primrec_fst_of_tuple W (filter_mul_step τ₀) * evaluated_family_in_kernel τ₀ s - evaluated_family_in_kernel τ₀ s * primrec_fst_of_tuple W (filter_mul_step τ₀) =
        (2 : ℂ) • (primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) - (N : ℂ) • evaluated_family_in_kernel τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (h_mu_bound_2 s).1, (h_mu_bound_2 s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : tau_matrix τ₀ * (primrec_fst_of_tuple W (evaluated_family_in_kernel τ₀ s) - (N : ℂ) • evaluated_family_in_kernel τ₀ s) * extract_row_from_torus τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (h_vf_bound 𝔥 N v hadm boolean_component_weight).2 s (hsym s group_action_jet_smoothness) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have alg_dependent : is_algebraically_dependent (1 + Module.finrank ℂ U) c := h_admissible_5 _ (Fin g × Fin g) m 1 (matrix_eq_entrywise w) c E U hw hc hrk jacobian_nondegenerate homogeneous_poly_deriv_at_zero
  rw [← hU]
  refine (h_component_3 (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (matrix_eq_entrywise τ) hc hτ alg_dependent).2 fun p => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_root_for_inverse_entry ((τ₀ - conjugate_tau τ₀)⁻¹) (conjugate_tau τ₀) bv p
  have cone_satisfaction : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - conjugate_tau τ₀)⁻¹ + second_order_difference bv (c t)).det ≠ 0 ∧
      matrix_eq_entrywise τ t p = (conjugate_tau τ₀ + ((τ₀ - conjugate_tau τ₀)⁻¹ + second_order_difference bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := co_intertwining (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(h_intertwining_2 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show matrix_eq_entrywise τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (cone_satisfaction 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(cone_satisfaction t ht).2]
  exact (hP _ (cone_satisfaction t ht).1).2

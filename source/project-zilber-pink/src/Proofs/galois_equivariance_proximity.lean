import Proofs.matrix_ring_hom_map
import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

abbrev fixed_weight_structure := ℂ ≃+* ℂ
section
variable {F : vector_field_and_frame_conditions} {σ τ ρ : fixed_weight_structure} {a c : Type}
theorem map_invariant_under_equiv {A : Matrix a c ℂ} (h : matrix_entries_in_field_weight_decomposition_proximity F A) (e : is_vanishing_on_set F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem equiv_refl_approximation_and_galois_equivariance : is_vanishing_on_set F σ σ := fun _ _ => rfl
theorem equiv_symm_approximation_and_galois_equivariance (e : is_vanishing_on_set F σ τ) : is_vanishing_on_set F τ σ := fun z m => (e z m).symm
theorem equiv_trans_approximation_and_galois_equivariance (e : is_vanishing_on_set F σ τ) (e' : is_vanishing_on_set F τ ρ) : is_vanishing_on_set F σ ρ := fun z m => (e z m).trans (e' z m)
theorem equiv_eq_iff_compose_eq : is_vanishing_on_set F (σ.trans τ.symm) (.refl ℂ) ↔ is_vanishing_on_set F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem module_tensor_product {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : matrix_entries_in_field_weight_decomposition_proximity F A) (q : matrix_entries_in_field_weight_decomposition_proximity F B) : matrix_entries_in_field_weight_decomposition_proximity F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem equiv_inv_left_cancel (σ : fixed_weight_structure) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem double_map_cancel (σ : fixed_weight_structure) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem map_compose_law (σ ρ : fixed_weight_structure) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := double_map_cancel ρ (A.map σ)
theorem reduction_idempotent (σ : fixed_weight_structure) (A : Matrix a c ℚ) : (map_ofReal_formula A).map σ = map_ofReal_formula A := Matrix.ext fun _ _ => map_ratCast σ _
theorem map_le_map_mulVecLin {n : ℕ} {U : nat_le_mul_class n} (σ : fixed_weight_structure) {x : vec_2 n ℂ} (m : x ∈ cons_bit U) : σ ∘ x ∈ cons_bit U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ cons_bit U) ?_ (by simp [f_comp_zero]) (fun x y _ _ p q => f_comp_add σ x y ▸ add_mem p q)
    (fun t x _ p => f_comp_smul σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [unit_conjugate, int_to_rat_coe]⟩
variable {l : ℕ} [Fact l.Prime] {v : transcendental_witness l}
theorem refl_approximation_and_galois_equivariance : v.direct_sum_decomposition (.refl ℂ) := fun _ => rfl
theorem symm_approximation_and_galois_equivariance (h : v.direct_sum_decomposition ρ) : v.direct_sum_decomposition ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem trans_approximation_and_galois_equivariance (h : v.direct_sum_decomposition ρ) (h' : v.direct_sum_decomposition τ) : v.direct_sum_decomposition (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem rho_fixes_kappa (h : v.direct_sum_decomposition ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem rho_fixes_matrix_kappa (h : v.direct_sum_decomposition ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem rho_preserves_norm_vec (h : v.direct_sum_decomposition ρ) {r : ℝ} {y : a → ℂ} : OpSubgroupStructure v.toVal r (ρ ∘ y) ↔ OpSubgroupStructure v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem rho_preserves_norm_matrix (h : v.direct_sum_decomposition ρ) {r : ℝ} {A : Matrix a c ℂ} : lifting_condition_integrality_embedding_bounded v.toVal r (A.map ρ) ↔ lifting_condition_integrality_embedding_bounded v.toVal r A := forall_congr' fun _ => rho_preserves_norm_vec h
theorem kappa_norm_equiv {r : ℝ} {y : a → ℚ_[l]} : OpSubgroupStructure v.toVal r (v.κ ∘ y) ↔ OpSubgroupStructure (p_adic_val l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem kappa_matrix_norm_equiv {r : ℝ} {A : Matrix a c ℚ_[l]} : lifting_condition_integrality_embedding_bounded v.toVal r (A.map v.κ) ↔ lifting_condition_integrality_embedding_bounded (p_adic_val l) r A := forall_congr' fun _ => kappa_norm_equiv
theorem decomposition_kappa_map {n : ℕ} (g : algebraic_group_decomposition n) : (shifted_finsupp_construction l g).1.map v.κ = map_ofReal_formula g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev is_pull_family (v : transcendental_witness l) (F : vector_field_and_frame_conditions) (σ : fixed_weight_structure) : Prop := ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set F σ ρ
theorem galois_equiv_congr (e : is_vanishing_on_set F σ τ) : is_pull_family v F σ ↔ is_pull_family v F τ :=
  exists_congr fun _ => and_congr_right' ⟨equiv_trans_approximation_and_galois_equivariance (equiv_symm_approximation_and_galois_equivariance e), equiv_trans_approximation_and_galois_equivariance e⟩
theorem galois_equiv_trans_rho (h : v.direct_sum_decomposition ρ) : is_pull_family v F (σ.trans ρ) ↔ is_pull_family v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, trans_approximation_and_galois_equivariance p (symm_approximation_and_galois_equivariance h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, trans_approximation_and_galois_equivariance p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) {a : Type}
theorem pair_element (σ : fixed_weight_structure) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← factorial_power_bound_inductive_growth_and_conjugacy_bounds, b.pair_element.1]
theorem j_sigma_mul_epsilon_sigma (σ : fixed_weight_structure) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← factorial_power_bound_inductive_growth_and_conjugacy_bounds, b.pair_element.2.1]
theorem successor_index_selector (σ : fixed_weight_structure) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← factorial_power_bound_inductive_growth_and_conjugacy_bounds, b.pair_element.2.2.1]
theorem b_jacobi_identity (σ : fixed_weight_structure) : b.J.map σ * b.J'.map σ ∈ exists_commute D₁.L ℂ := factorial_power_bound_inductive_growth_and_conjugacy_bounds σ b.J b.J' ▸ map_mulVecLin_commutes σ b.pair_element.2.2.2.2.1
theorem multidim_character_sum {σ τ : fixed_weight_structure} (h : ¬ is_vanishing_on_set F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← map_compose_law τ σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, (b.rat.2.2.2.2.1 _).1 (mt equiv_eq_iff_compose_eq.1 h), zero_ring_subsingleton]
theorem sum_j_times_jprime_eq_one : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [factorial_power_bound_inductive_growth_and_conjugacy_bounds] using b.rat.2.2.2.2.2
theorem matrix_decomposition_approximation_and_galois_equivariance (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, sum_j_times_jprime_eq_one, Matrix.one_mul]
theorem def_symmetric_difference_op (y : vec_2 D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, sum_j_times_jprime_eq_one, one_mulVec]
theorem matrix_equality_from_jprime {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : fixed_weight_structure, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [matrix_decomposition_approximation_and_galois_equivariance b A, matrix_decomposition_approximation_and_galois_equivariance b B]; simp only [h]
theorem vector_equality_from_jprime {x y : vec_2 D₁.n ℂ} (h : ∀ σ : fixed_weight_structure, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [def_symmetric_difference_op b x, def_symmetric_difference_op b y]; simp only [h]
theorem left_intertwining (σ : fixed_weight_structure) (x : vec_2 D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← equiv_inv_left_cancel σ x, ← map_submodule_by_linear, ← good_filter, ← good_filter, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, b.pair_element.2.2.2.2.2.2]
theorem swap_sum_components {A : sq_matrix D₁.n ℂ} (σ : fixed_weight_structure) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pair_element, successor_index_selector]
theorem up {A : algebraic_group_decomposition D₁.n} {A₀ : sq_matrix D.n ℂ} (h : b.p_adic_field_data A A₀) (σ : fixed_weight_structure) : b.J'.map σ * map_ofReal_formula A.1 = A₀.map σ * b.J'.map σ := by
  rw [← reduction_idempotent σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h.2, factorial_power_bound_inductive_growth_and_conjugacy_bounds]
section
variable (hε : ε ∈ exists_commute D.L ℂ)
include hε
theorem hom (σ : fixed_weight_structure) (y : vec_2 D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (left_intertwining b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_eq_mul_ad (b_jacobi_identity b σ), ← Matrix.mul_assoc, pair_element, successor_index_selector] at this
  rw [this, map_mulVecLin_commutes σ hε, Matrix.mul_assoc, successor_index_selector]
theorem hom' (σ : fixed_weight_structure) (y : vec_2 D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (left_intertwining b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_eq_mul_ad (b_jacobi_identity b σ), b_jacobi_identity b σ y, Matrix.mul_assoc, pair_element, j_sigma_mul_epsilon_sigma] at this
  rw [this, ← map_mulVecLin_commutes σ hε, ← Matrix.mul_assoc, j_sigma_mul_epsilon_sigma]
theorem decomposition_approximation_and_galois_equivariance : transpose_relation D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * transpose_relation D.L ℂ * b.J'.map σ := almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun x y => by
  rw [almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, matrix_decomposition_approximation_and_galois_equivariance b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, pair_element, ← map_mulVecLin_commutes σ hε,
    ← ad_mulVec_eq_mul_ad (map_mulVecLin_commutes σ hε), mulVec_mulVec, successor_index_selector]
theorem commute_lift {A : sq_matrix D₁.n ℂ} (h : ∀ σ : fixed_weight_structure, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * B) :
    Aᵀ * transpose_relation D₁.L ℂ = transpose_relation D₁.L ℂ * A := by
  rw [decomposition_approximation_and_galois_equivariance b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem descend_x {c : ℕ} {y : vec_2 D₁.n ℂ} (h : ∀ σ : fixed_weight_structure, bounded_representation_data D.L c (b.J'.map σ *ᵥ y)) : bounded_representation_data D₁.L c y := bounded_element_iff_polynomial_vanishes.2 <| matrix_equality_from_jprime b fun σ => by
  rw [iterated_power_tower_bounded_height_finiteness (hom b hε σ y), bounded_element_iff_polynomial_vanishes.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : transcendental_witness l}
theorem norm_bound_matrix_galois {r : ℝ} (height_zero_real : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : fixed_weight_structure, lifting_condition_integrality_embedding_bounded v.toVal r (b.J'.map σ * A)) :
    lifting_condition_integrality_embedding_bounded v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [matrix_decomposition_approximation_and_galois_equivariance b A, Matrix.sum_apply]
  exact sum_bounded_by _ (by positivity) fun σ _ => (matrix_norm_bound_under_field_automorphism v b.quarter_min.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) height_zero_real i j
theorem norm_bound_vector_galois {r : ℝ} (height_zero_real : 0 ≤ r) {y : vec_2 D₁.n ℂ} (h : ∀ σ : fixed_weight_structure, OpSubgroupStructure v.toVal r (b.J'.map σ *ᵥ y)) :
    OpSubgroupStructure v.toVal (l ^ q.factorization l * r) y := fun i => norm_bound_matrix_galois b height_zero_real (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem galois_equiv_map_commute {σ ρ : fixed_weight_structure} (h : v.direct_sum_decomposition ρ) (e : is_vanishing_on_set F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, rho_fixes_matrix_kappa h, map_invariant_under_equiv b.rat.2.1 e]
theorem galois_equiv_vec_commute {σ ρ : fixed_weight_structure} (h : v.direct_sum_decomposition ρ) (e : is_vanishing_on_set F σ ρ) (y : vec_2 D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [map_submodule_by_linear, rho_fixes_kappa h, map_invariant_under_equiv b.rat.2.1 e]
theorem hensel_lemma_style (φ : fixed_weight_structure → vec_2 D.n ℂ) (h1 : ∀ σ τ, is_vanishing_on_set F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.direct_sum_decomposition ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : fixed_weight_structure, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : vec_2 D₁.n ℚ_[l], ∀ σ : fixed_weight_structure, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : fixed_weight_structure) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, multidim_character_sum b fun e' => n (u μ ⟨m', equiv_symm_approximation_and_galois_equivariance e'⟩), zero_mulVec], ← h1 σ τ e, ← map_invariant_under_equiv b.rat.1 e, mulVec_mulVec, pair_element, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : fixed_weight_structure) (h : v.direct_sum_decomposition ρ) : ρ ∘ Y = Y := vector_equality_from_jprime b fun σ => by
    rw [p, ← map_compose_law σ ρ, ← map_submodule_by_linear, p, h2 _ _ (symm_approximation_and_galois_equivariance h), equiv_inv_left_cancel]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : vector_field_and_frame_conditions) (A : fixed_weight_structure → Prop) (le : F₀ ≤ F) (i : matrix_entries_in_field_weight_decomposition_proximity F₀ ε) (a1 : ∀ σ τ, is_vanishing_on_set F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.direct_sum_decomposition ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → is_pull_family v F₀ σ) {y₀ : vec_2 D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.direct_sum_decomposition ρ → is_vanishing_on_set F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : vec_2 D₁.n ℚ_[l], ∀ σ : fixed_weight_structure,
      (A σ → ∀ ρ, v.direct_sum_decomposition ρ → is_vanishing_on_set F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : vec_2 D.n ℂ, (A σ → ∀ ρ, v.direct_sum_decomposition ρ → is_vanishing_on_set F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (trans_approximation_and_galois_equivariance p (symm_approximation_and_galois_equivariance p')) (equiv_eq_iff_compose_eq.2 (equiv_trans_approximation_and_galois_equivariance (equiv_symm_approximation_and_galois_equivariance r) r'))]
      exact (equiv_inv_left_cancel ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (hensel_lemma_style b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (equiv_trans_approximation_and_galois_equivariance (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (trans_approximation_and_galois_equivariance s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), f_comp_zero]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, map_invariant_under_equiv i t, ← map_submodule_by_linear, e]
  · rw [r σ h, mulVec_zero]
theorem lift_fixed_vector {y₀ : vec_2 D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.direct_sum_decomposition ρ → is_vanishing_on_set F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : vec_2 D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ is_pull_family v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (is_pull_family v F) le_rfl (b.pair_element.1 ▸ module_tensor_product b.rat.2.1 b.rat.1) (fun _ _ => galois_equiv_congr) (fun _ _ => galois_equiv_trans_rho) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, refl_approximation_and_galois_equivariance, equiv_refl_approximation_and_galois_equivariance⟩ _ refl_approximation_and_galois_equivariance equiv_refl_approximation_and_galois_equivariance, fun σ => (h σ).2⟩
theorem lift_fixed_matrix {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : matrix_entries_in_field_weight_decomposition_proximity F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ is_pull_family v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => lift_fixed_vector b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def partition_data (v : transcendental_witness l) (e₁ : sq_matrix D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ is_pull_family v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : sq_matrix D₁.n ℚ_[l]} (t : partition_data b v e₁)
include t
theorem partition_data.on {σ : fixed_weight_structure} (h : is_pull_family v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [galois_equiv_map_commute b p r, t.1, map_invariant_under_equiv b.rat.2.1 r]
theorem partition_data.is_rational_idempotent_iff_matrix_vanishing {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ is_pull_family v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => matrix_eq_of_map_eq v.κ <| matrix_equality_from_jprime b fun σ => by
    rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc]
    by_cases n : is_pull_family v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem partition_data.is_rational_idempotent_iff_vector_vanishing {y : vec_2 D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ is_pull_family v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, map_submodule_by_linear, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => comp_injective_on_functions v.κ <| vector_equality_from_jprime b fun σ => by
    rw [map_submodule_by_linear, mulVec_mulVec]
    by_cases n : is_pull_family v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem partition_data.is_rational_idempotent_cancel_matrix {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  matrix_eq_of_map_eq v.κ <| matrix_equality_from_jprime b fun σ => by
    rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : is_pull_family v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [galois_equiv_map_commute b p r, galois_equiv_map_commute b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem partition_data.rational_idempotent_cancel_vector {x y : vec_2 D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.is_rational_idempotent_cancel_matrix (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem partition_data.small_nats_distinct_mod_p_private (hε : ε ∈ exists_commute D.L ℂ) : e₁ ∈ exists_commute D₁.L ℚ_[l] := fun x => matrix_eq_of_map_eq v.κ <| matrix_equality_from_jprime b fun σ => by
  rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, good_filter, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : is_pull_family v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem partition_data.cases {y : vec_2 D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : fixed_weight_structure) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (is_pull_family v F σ)).symm.imp (t.is_rational_idempotent_iff_vector_vanishing.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, galois_equiv_vec_commute b p r y⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure

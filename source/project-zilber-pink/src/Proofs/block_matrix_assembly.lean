import Proofs.period_domain_seminorm_axioms
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def grid_pair (g r : ℕ) : fin_g_coproduct (g + r) ⊕ fin_g_coproduct (g + r) ≃ fin_g_coproduct ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g r g r).sumCongr (box_add_rearrangement g r g r))
def block_index_injection (s : Bool) (a : fin_g_coproduct (g + r)) : fin_g_coproduct ((g + g) + (r + r)) := grid_pair g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def block_extract_lower_right (s t : Bool) (Y : matrix_over ((g + g) + (r + r)) R) : matrix_over (g + r) R := Y.submatrix (block_index_injection s) (block_index_injection t)
def block_matrix_assembly (Y : Bool → Bool → matrix_over (g + r) R) : matrix_over ((g + g) + (r + r)) R :=
  reindex (grid_pair g r) (grid_pair g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem block_extract_assemble_inverse (s t : Bool) (Y : Bool → Bool → matrix_over (g + r) R) : block_extract_lower_right s t (block_matrix_assembly Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [block_extract_lower_right, block_matrix_assembly, block_index_injection]
theorem block_matrix_ext {Y Z : matrix_over ((g + g) + (r + r)) R} (h : ∀ s t, block_extract_lower_right s t Y = block_extract_lower_right s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (grid_pair g r).surjective a
  obtain ⟨b, rfl⟩ := (grid_pair g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def block_diag (A : Bool → matrix_over (g + r) R) : matrix_over ((g + g) + (r + r)) R := map_finset_sum_matrix (A false) (A true)
theorem block_diag_extract (s t : Bool) (A : Bool → matrix_over (g + r) R) : block_extract_lower_right s t (block_diag A) = if s = t then A s else 0 :=
  block_extract_assemble_inverse s t fun s t => if s = t then A s else 0
theorem block_mul (s t : Bool) (Y Z : matrix_over ((g + g) + (r + r)) R) :
    block_extract_lower_right s t (Y * Z) = block_extract_lower_right s false Y * block_extract_lower_right false t Z + block_extract_lower_right s true Y * block_extract_lower_right true t Z := by
  ext a b
  simp only [block_extract_lower_right, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (grid_pair g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem block_diag_mul_left (s t : Bool) (A : Bool → matrix_over (g + r) R) (Y) : block_extract_lower_right s t (block_diag A * Y) = A s * block_extract_lower_right s t Y := by
  rw [block_mul, block_diag_extract, block_diag_extract]; cases s <;> simp
theorem block_diag_mul_right (s t : Bool) (A : Bool → matrix_over (g + r) R) (Y) : block_extract_lower_right s t (Y * block_diag A) = block_extract_lower_right s t Y * A t := by
  rw [block_mul, block_diag_extract, block_diag_extract]; cases t <;> simp
def block_extract_linear_map (s t : Bool) : matrix_over ((g + g) + (r + r)) R →ₗ[R] matrix_over (g + r) R := ⟨⟨block_extract_lower_right s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem block_sub (s t : Bool) (Y Z : matrix_over ((g + g) + (r + r)) R) : block_extract_lower_right s t (Y - Z) = block_extract_lower_right s t Y - block_extract_lower_right s t Z := rfl
theorem block_add (s t : Bool) (Y Z : matrix_over ((g + g) + (r + r)) R) : block_extract_lower_right s t (Y + Z) = block_extract_lower_right s t Y + block_extract_lower_right s t Z := rfl
theorem block_smul (s t : Bool) (c : R) (Y : matrix_over ((g + g) + (r + r)) R) : block_extract_lower_right s t (c • Y) = c • block_extract_lower_right s t Y := rfl
theorem graded_pair_map {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → matrix_over (g + r) R) :
    (block_diag A).map f = block_diag fun j => (A j).map f := block_matrix_ext fun s t => by
  change (block_extract_lower_right s t (block_diag A)).map f = _
  rw [block_diag_extract, block_diag_extract]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem block_diag_of_identity : J (Fin ((g + g) + (r + r))) R = block_diag fun _ => J (Fin (g + r)) R := block_matrix_ext fun s t => by
  rw [block_diag_extract]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [block_extract_lower_right, block_index_injection, grid_pair, J, one_apply]
theorem block_diag_of_symplectic_form : imag_det_def (g + g) (r + r) R = block_diag fun _ => imag_det_def g r R := block_matrix_ext fun s t => by
  have h1 : ∀ a, indicator_vec (g + g) (r + r) R (box_add_rearrangement g r g r (.inl a)) = indicator_vec g r R a := fun a => by
    induction a using Fin.addCases <;> simp [box_add_rearrangement, indicator_vec]
  have h2 : ∀ a, indicator_vec (g + g) (r + r) R (box_add_rearrangement g r g r (.inr a)) = indicator_vec g r R a := fun a => by
    induction a using Fin.addCases <;> simp [box_add_rearrangement, indicator_vec]
  rw [block_diag_extract]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [block_extract_lower_right, block_index_injection, grid_pair, imag_det_def, diagonal_apply, h1, h2]
theorem block_matrix_is_scalar_iff {c : R} {Y : matrix_over ((g + g) + (r + r)) R} : good_data c Y ↔ ∀ s t,
    (block_extract_lower_right t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * block_extract_lower_right s t Y = 0 ∧
      block_extract_lower_right s t Y * imag_det_def g r R = c • if s = t then imag_det_def g r R else 0 := by
  have e1 : ∀ s t, block_extract_lower_right s t (Yᵀ * J _ R + J _ R * Y) = (block_extract_lower_right t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * block_extract_lower_right s t Y :=
    fun s t => by rw [block_diag_of_identity, block_add, block_diag_mul_left, block_diag_mul_right]; rfl
  have e2 : ∀ s t, block_extract_lower_right s t (Y * imag_det_def _ _ R) = block_extract_lower_right s t Y * imag_det_def g r R := fun s t => by rw [block_diag_of_symplectic_form, block_diag_mul_right]
  have g_inverse_lipschitz : ∀ s t, block_extract_lower_right s t (c • imag_det_def (g + g) (r + r) R) = c • if s = t then imag_det_def g r R else 0 := fun s t => by
    rw [block_diag_of_symplectic_form, block_smul, block_diag_extract]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, g_inverse_lipschitz]⟩,
    fun h => ⟨block_matrix_ext fun s t => by rw [e1, (h s t).1]; rfl, block_matrix_ext fun s t => by rw [e2, g_inverse_lipschitz, (h s t).2]⟩⟩
theorem block_diag_is_scalar_of_components {c : R} {A : Bool → matrix_over (g + r) R} (h : ∀ j, good_data c (A j)) : good_data c (block_diag A) := block_matrix_is_scalar_iff.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [block_diag_extract, if_true]; exact h s
  · simp [block_diag_extract, e, Ne.symm e]
theorem good_data.block_extract_lower_right {c : R} {Y : matrix_over ((g + g) + (r + r)) R} (h : good_data c Y) (s : Bool) : good_data c (block_extract_lower_right s s Y) := by
  have := block_matrix_is_scalar_iff.1 h s s
  rwa [if_pos rfl] at this
theorem neg_one_involution_property : good_data (-1 : R) (pp g r R - imag_det_def g r R) :=
  ⟨by rw [anti_commutes_with_J, transpose_sub, right_diag_symmetric, left_diag_symmetric, mul_sub, J_commutes_right_left_diag, J_commutes_left_right_diag]; noncomm_ring, by rw [sub_mul, right_diag_times_left_diag_zero, left_diag_idempotent_mul]; simp⟩
end
theorem period_domain_seminorm_axiom_bundle.prod_additive (F : period_domain_seminorm_axiom_bundle) {T : Bool → triplet_structure (g + r)} (h : ∀ j, T j ∈ extended_siegel_domain g r) :
    combine_integrals (T false) (T true) ∈ extended_siegel_domain (g + g) (r + r) ∧ to_onnf_abbrev (combine_integrals (T false) (T true)) = block_diag fun j => to_onnf_abbrev (T j) :=
  have k := (F.card_bound_2 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* multiplicative_submultiplicative (g + r)} {π : Bool → G →* multiplicative_submultiplicative g} {𝒯 : Set (Bool → triplet_structure (g + r))}
theorem commutator_decomposition_lie_subalgebra_constructions_and_rational_maps (F : period_domain_seminorm_axiom_bundle) (M : triangular_structure ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, is_block_upper_triangular Y → ∀ s t, (to_onnf_abbrev (T s) - to_onnf_abbrev (T' s)) * matrix_map_K_to_C ℂ (block_extract_lower_right s t Y) - matrix_map_K_to_C ℂ (block_extract_lower_right s t Y) * (to_onnf_abbrev (T t) - to_onnf_abbrev (T' t)) =
      ∑ i, c i • (coord_is_special ℂ (ρ s (γ i)) * matrix_map_K_to_C ℂ (block_extract_lower_right s t Y) * coord_is_special ℂ (ρ t (γ i))⁻¹ - matrix_map_K_to_C ℂ (block_extract_lower_right s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (block_extract_linear_map s t) (k Y hY)
  rw [map_sum, (F.prod_additive (M.mem T h)).2, (F.prod_additive (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = block_extract_lower_right s t _
    simp only [sub_mul, mul_sub, block_sub, block_diag_mul_left, block_diag_mul_right]; rfl
  · change c i • matrix_map_K_to_C ℂ (block_extract_lower_right s t ((block_diag fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (block_diag fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [graded_pair_map _ Int.cast_zero, graded_pair_map _ Int.cast_zero, block_sub, block_diag_mul_right, block_diag_mul_left, map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, matrix_cast_mul, matrix_cast_mul,
      ← map_perm_matrix (K := ℂ), ← map_perm_matrix (K := ℂ)]
    rfl

theorem sub_module_action_property (F : period_domain_seminorm_axiom_bundle) (M : triangular_structure ρ π 𝒯) {𝔲 : Sub r} (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, theta_series_lie_algebra.compatible_tau_lie (intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true))) (T true) := fun T hT => by
  have le : intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)) ≤ lie_subalgebra_construction 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, mul_right_one] at this
  have st : ∀ γ, ∀ A ∈ intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)), conjugate_by_gamma_group_action_analytic_solution ℚ (ρ true γ) A ∈ intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)) :=
    fun γ A h δ => by rw [← mul_right_mul, ← map_mul]; exact h _
  have matrix_right_inverse : ∀ T ∈ 𝒯, ∀ A ∈ intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)), (to_onnf_abbrev (T true) - to_onnf_abbrev (s true)) * matrix_map_K_to_C ℂ A -
      matrix_map_K_to_C ℂ A * (to_onnf_abbrev (T true) - to_onnf_abbrev (s true)) ∈ theta_series_lie_algebra.cons_bit (intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := commutator_decomposition_lie_subalgebra_constructions_and_rational_maps F M hT hs
    obtain ⟨d, hd⟩ := iff_decomposition.1 (membership_in_ideal_characterization.1 (le hA)).2
    have := k (block_diag fun _ => A) (iff_decomposition.2 ⟨d, block_diag_is_scalar_of_components fun _ => hd⟩) true true
    rw [block_diag_extract, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (complexification_of_lie_element hA))
    have := complexification_of_lie_element (st (γ i) A hA)
    rwa [map_commutes_with_group_rep] at this
  refine ⟨M.mem T hT _, fun A hA => (membership_in_ideal_characterization.1 (le hA)).2, fun A hA => ?_⟩
  have matrix_left_inverse : to_onnf_abbrev (s true) * matrix_map_K_to_C ℂ A - matrix_map_K_to_C ℂ A * to_onnf_abbrev (s true) ∈ theta_series_lie_algebra.cons_bit (intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true))) :=
    lie_complex_extension_criterion.2 fun l γ => by
      rw [← map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_2]
      refine lie_complex_extension_criterion.1 ?_ l
      rw [conjugation_map_preserves_bracket, ← map_commutes_with_group_rep, ← (F.action_preserves_cartan_and_transforms_image (M.mem s hs _) (M.h_fixes_low_vectors true γ).1).2]
      convert add_mem (span_le_iff le (matrix_right_inverse _ (M.lift_matrix_invariance γ s hs) _ (st γ A hA)))
        ((F.top_divides_y0 (F.predicate_holds_on_subalgebra (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * matrix_map_K_to_C ℂ _ - matrix_map_K_to_C ℂ _ * _)
      noncomm_ring
  convert add_mem (matrix_right_inverse T hT A hA) matrix_left_inverse using 1
  change _ * matrix_map_K_to_C ℂ _ - matrix_map_K_to_C ℂ _ * _ = _
  noncomm_ring
end
theorem matrix_block_embedding (F : period_domain_seminorm_axiom_bundle) : combined_implications := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)), fun _ => Iff.rfl,
  sub_module_action_property F M u hs, fun _ hT => F.centralizer_inclusion (M.mem s hs _) u ⟨hT.1, span_le_iff (fun A h => by
    have := h 1
    rwa [map_one, mul_right_one] at this) hT.2⟩, fun _ => F.normalizer_implies_membership (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (of_symm_c : p * q = 0) (qp : q * p = 0)
theorem assoc_rewriting {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq of_symm_c qp
theorem commutator_difference_formula {u D₁ D₂ : A} {c : ℂ} (relation_B_unique : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (hd_one_one : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (blocks_eq : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, of_symm_c, qp, relation_B_unique, pu, assoc_rewriting pp, assoc_rewriting qq,
      assoc_rewriting of_symm_c, assoc_rewriting qp, assoc_rewriting relation_B_unique, assoc_rewriting pu, d₁.1, d₁.2, d₂.1, d₂.2, assoc_rewriting d₁.1, assoc_rewriting d₁.2, assoc_rewriting d₂.1, assoc_rewriting d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, hd_one_one, blocks_eq, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩, ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩, a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, of_symm_c, qp, relation_B_unique, pu, assoc_rewriting pp, assoc_rewriting qq,
    assoc_rewriting of_symm_c, assoc_rewriting qp, assoc_rewriting relation_B_unique, assoc_rewriting pu, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, assoc_rewriting a1, assoc_rewriting a2, assoc_rewriting a3, assoc_rewriting a_le_t_minus_invR_times_J_with_Q, assoc_rewriting ackermann_bound_by_A, assoc_rewriting iterate_ack_four_le_ack_six,
    assoc_rewriting a7, assoc_rewriting iterated_ackermann_bound_galois_descent_iterated_bounds, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem scalar_identity_commutator {y w : A} (finite_product : y * q = 0) (one_point_to_pair_snd : p * y = 0) (hy : y = y * p + q * y - q * y * p) (theta_power_homogeneous_poly : w * q = -q)
    (nat_poly_bound_growth_bound_predicates : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, of_symm_c, qp, finite_product, one_point_to_pair_snd, theta_power_homogeneous_poly, nat_poly_bound_growth_bound_predicates, assoc_rewriting pp, assoc_rewriting qq,
    assoc_rewriting of_symm_c, assoc_rewriting qp, assoc_rewriting finite_product, assoc_rewriting one_point_to_pair_snd, assoc_rewriting theta_power_homogeneous_poly, assoc_rewriting nat_poly_bound_growth_bound_predicates, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def module_restriction_map (R : Type) [CommRing R] : matrix_over (g + r) R →ₗ[R] matrix_over g R := ⟨⟨submatrix_top_left_sum_type, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem implies_projection {γ δ : multiplicative_submultiplicative (g + r)} {γ₀ δ₀ : multiplicative_submultiplicative g} (h : fixes_low_vectors γ) (k : fixes_low_vectors δ) (e : γ₀.1 = submatrix_top_left_sum_type γ.1) (f : δ₀.1 = submatrix_top_left_sum_type δ.1) :
    (γ₀ * δ₀).1 = submatrix_top_left_sum_type (γ * δ).1 := by
  have z : coord_is_special ℤ δ = δ.1 := by ext; simp [coord_is_special]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    block_mul_decomposition (X := 1) (Y := 1) (by rw [unit_iff_mul.1 h, mul_one]) (by rw [← z, unit_mul_pp k, one_mul])]
theorem low_in_set_truncated_gauge_approximation_3 {𝔥 : Lie (g + r)} {w : matrix_over (g + r) ℚ} (hw : w ∈ 𝔥) (w_of_EE_identity : good_data (-1) w) (w_of_WEx_identity : submatrix_top_left_sum_type w = 0) {y : matrix_over (g + r) ℂ}
    (one_le_y_x : good_data 0 y) (y2 : submatrix_top_left_sum_type y = 0) (k : y * matrix_map_K_to_C ℂ w - matrix_map_K_to_C ℂ w * y ∈ theta_series_lie_algebra.cons_bit 𝔥) : y ∈ theta_series_lie_algebra.cons_bit 𝔥 := by
  have W_cubed_zero := w_of_EE_identity.matrix_map_K_to_C (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [scalar_identity_commutator (p_composition_eq_inter g r ℂ) (left_diag_idempotent_mul g r ℂ) (right_diag_times_left_diag_zero g r ℂ) (left_diag_times_right_diag_zero g r ℂ) (by simpa using one_le_y_x.2) (by simpa using one_le_y_x.p) (decomposition_when_map_zero one_le_y_x y2)
    (by simpa using W_cubed_zero.2) (by simpa using W_cubed_zero.p) (decomposition_when_map_zero W_cubed_zero (by change matrix_map_K_to_C ℂ (submatrix_top_left_sum_type w) = 0; rw [w_of_WEx_identity, map_zero_matrix]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (bilinear_on_spans (fun _ a _ b => ad_real_span_closure a b) _ k _ (complexification_of_lie_element hw))

theorem tau_difference_formula (F : period_domain_seminorm_axiom_bundle) : nonarchimedean_approximation := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs matrix_conjugate T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.h_fixes_low_vectors j γ).1
  have key : ∀ T' ∈ 𝒯, to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false)) ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, good_data 0 (to_onnf_abbrev (T j) - to_onnf_abbrev (T' j)) := fun j => by
      simpa using (F.complex_structure_on_cartan (M.mem T hT j)).sub_2 (F.complex_structure_on_cartan (M.mem T' hT' j))
    have x1 : good_data 0 (to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false))) := by simpa using (d true).sub_2 (d false)
    have c0_prime_bound : submatrix_top_left_sum_type (to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false))) =
        real_cast_bound_at_level (cast_to_complex (delta_i (T true)) - cast_to_complex (delta_i (T' true)) - (cast_to_complex (delta_i (T false)) - cast_to_complex (delta_i (T' false)))) := by
      simp only [sub_lie_subalgebra_constructions_and_rational_maps, map_sub_distributive, F.projection_of_cartan_image (M.mem T hT _), F.projection_of_cartan_image (M.mem T' hT' _)]
    have s1 : ∀ y ∈ lie_subalgebra_construction 𝔲 (s true), submatrix_top_left_sum_type y = 0 → (to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false))) * matrix_map_K_to_C ℂ y -
        matrix_map_K_to_C ℂ y * (to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false))) ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 (s true)) := by
      intro y hy y0_in_domain_X
      obtain ⟨c, hc⟩ := iff_decomposition.1 (membership_in_ideal_characterization.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := commutator_decomposition_lie_subalgebra_constructions_and_rational_maps F M hT hT'
      have matrix_right_inverse := k (block_diag fun _ => pp g r ℚ - imag_det_def g r ℚ) (iff_decomposition.2 ⟨_, block_diag_is_scalar_of_components fun _ => neg_one_involution_property⟩)
      have matrix_left_inverse := k (block_matrix_assembly fun s t => cond s (cond t 0 (1 - pp g r ℚ - imag_det_def g r ℚ)) (cond t (pp g r ℚ + imag_det_def g r ℚ - 1) 0))
        (iff_decomposition.2 ⟨0, block_matrix_is_scalar_iff.2 fun s t => by
          cases s <;> cases t <;>
            simp [block_extract_assemble_inverse, right_diag_symmetric, left_diag_symmetric, sub_mul, add_mul, mul_sub, mul_add, J_commutes_right_left_diag, J_commutes_left_right_diag, right_diag_times_left_diag_zero, left_diag_idempotent_mul] <;> abel⟩)
      have hd_one_one := matrix_right_inverse false false
      have blocks_eq := matrix_right_inverse true true
      have h21 := matrix_left_inverse true false
      have h12 := matrix_left_inverse false true
      simp only [block_diag_extract, block_extract_assemble_inverse, if_true, cond_true, cond_false, map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, map_add_matrix, map_one_matrix_lie_subalgebra_constructions_and_rational_maps, commute_with_base_change_pp, commute_with_base_change_Q] at hd_one_one blocks_eq h21 h12
      have c' := hc.matrix_map_K_to_C (K := ℂ)
      rw [commutator_difference_formula (p_composition_eq_inter g r ℂ) (left_diag_idempotent_mul g r ℂ) (right_diag_times_left_diag_zero g r ℂ) (left_diag_times_right_diag_zero g r ℂ) c'.2 c'.p
        (decomposition_when_map_zero c' (by change matrix_map_K_to_C ℂ (submatrix_top_left_sum_type y) = 0; rw [y0_in_domain_X, map_zero_matrix])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨unit_mul_R (hP _ _), unit_mul_pp (hP _ _)⟩,
          ⟨unit_mul_R (units_inv (hP _ _)), unit_mul_pp (units_inv (hP _ _))⟩, ⟨unit_mul_R (hP _ _), unit_mul_pp (hP _ _)⟩,
          unit_mul_R (units_inv (hP _ _)), unit_mul_pp (units_inv (hP _ _))⟩) hd_one_one blocks_eq h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (complexification_of_lie_element hy))
      have := (membership_equiv_under_lie_correspondence (matrix_conjugate (γ i)) _).1 (complexification_of_lie_element hy)
      rwa [conjugate_by_gamma_group_action_analytic_solution, _root_.mul_inv_rev, inv_inv, norm_mul_group_action_estimates, norm_mul_group_action_estimates] at this
    have kappa_injective := M.pure.key false true (double_coset_image (π true) (π false) Set.univ 1)
      (fun γ => stab_closed_under_conjugation_by_group (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (cast_mem_image y_in_stabilizer_set)
    rw [cast_one_2, bracket_expand, mul_one, one_mul, ← polar_sub] at kappa_injective
    obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := F.exponential_integral_bound ms'
    have hw : w ∈ lie_subalgebra_construction 𝔲 (s true) := F.level_bound_propagation ms' u ((le_sup_left : theta_series_lie_algebra.minimal_sub_object _ ≤ combined_lie_algebra 𝔲 _) w_is_grade_zero)
    generalize to_onnf_abbrev (T true) - to_onnf_abbrev (T' true) - (to_onnf_abbrev (T false) - to_onnf_abbrev (T' false)) = x at *
    generalize cast_to_complex (delta_i (T true)) - cast_to_complex (delta_i (T' true)) - (cast_to_complex (delta_i (T false)) - cast_to_complex (delta_i (T' false))) = x₀ at *
    have cancellation_mod_three : ∀ A ∈ lie_subalgebra_construction 𝔲 (s true), x * matrix_map_K_to_C ℂ A - matrix_map_K_to_C ℂ A * x ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := iff_decomposition.1 (membership_in_ideal_characterization.1 hA).2
      have c' := hc.matrix_map_K_to_C (K := ℂ)
      have s2 : primrec_fst_of_tuple (commutator_kronecker x₀) (matrix_map_K_to_C ℝ (submatrix_top_left_sum_type A)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ ((lie_subalgebra_construction 𝔲 (s true)).toSubmodule.map (module_restriction_map ℚ)) :=
        cast_image_submodule_extension ⟨⟨fun y => primrec_fst_of_tuple y (matrix_map_K_to_C ℝ (submatrix_top_left_sum_type A)), fun _ _ => lin_map_add _ _ _⟩, fun _ _ => lin_map_smul _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change primrec_fst_of_tuple (Matrix.map (kronecker_conjugation_matrix _ * 1 * kronecker_conjugation_matrix _) _) _ ∈ _
          rw [mul_one, ← matrix_rep_mul_group_action_estimates, action_eq_conjugation, ← map_commutes_with_group_rep, ← map_compatible_with_action hc (units_mul (hP true γ) (units_inv (hP false γ)))
            (implies_projection (hP _ _) (units_inv (hP _ _)) (M.h_fixes_low_vectors _ _).2 (by simpa only [map_inv] using (M.h_fixes_low_vectors false γ⁻¹).2))]
          exact map_mem_extension ⟨_, (mem_lie_iff_algebra_map (matrix_conjugate γ) A).1 hA, rfl⟩) _ kappa_injective
      rw [lin_map_commutator, ← real_matrix_lifts_to_complex, map_sub_distributive, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, map_commutes_with_complexification, ← c0_prime_bound] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 (s true))).map (module_restriction_map ℂ) :=
        linear_map_preserves_extension LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, complexification_of_lie_element hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := complex_lie_element_has_scalar_property (fun _ h => (membership_in_ideal_characterization.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (complexification_of_lie_element hw))
      have W_cubed_zero := w_of_EE_identity.matrix_map_K_to_C (K := ℂ)
      have := low_in_set_truncated_gauge_approximation_3 hw w_of_EE_identity w_of_WEx_identity (y := x * matrix_map_K_to_C ℂ A - matrix_map_K_to_C ℂ A * x - (A' + e • matrix_map_K_to_C ℂ w))
        (by simpa using (x1.commutator_x c').sub_2 (he.add (W_cubed_zero.smul e)))
        (by rw [sub_lie_subalgebra_constructions_and_rational_maps, sub_lie_subalgebra_constructions_and_rational_maps, add_lie_subalgebra_constructions_and_rational_maps, map_smul_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar x1 c', map_mul_of_scalar c' x1, show submatrix_top_left_sum_type A' = _ from a2,
              show submatrix_top_left_sum_type (matrix_map_K_to_C ℂ w) = matrix_map_K_to_C ℂ (submatrix_top_left_sum_type w) from rfl, w_of_WEx_identity, map_zero_matrix, smul_zero, add_zero]; exact sub_self _)
        (by
          have bound_iterated := s1 _ (ad_real_span_closure hA hw) (by rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar hc w_of_EE_identity, map_mul_of_scalar w_of_EE_identity hc, w_of_WEx_identity]; simp)
          have k_leq_R_bound := bilinear_on_spans (fun _ a _ b => ad_real_span_closure a b) _ (s1 w hw w_of_WEx_identity) _ (complexification_of_lie_element hA)
          have card_le_two_pow_T := bilinear_on_spans (fun _ a _ b => ad_real_span_closure a b) _ a3 _ (complexification_of_lie_element hw)
          rw [map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, matrix_cast_mul, matrix_cast_mul] at bound_iterated
          convert sub_mem (add_mem bound_iterated k_leq_R_bound) card_le_two_pow_T using 1
          generalize A' + e • matrix_map_K_to_C ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact lie_complex_extension_criterion.2 fun l => F.normalizer_implies_membership ms' u (iff_decomposition.2 ⟨_, x1.weight_div_mul_left l⟩) (normalizer_iff_bracket_in_subalgebra.2 fun A hA => by
      have := lie_complex_extension_criterion.1 (cancellation_mod_three A hA) l
      rwa [linear_map_sub_lie_subalgebra_constructions_and_rational_maps, linear_map_mul_left, linear_map_mul_right] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → triplet_structure (g + r) => to_onnf_abbrev (τ j)) {τ | ∀ j, τ j ∈ extended_siegel_domain g r} := fun j =>
    F.cartan_image_continuous.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(theta_series_lie_algebra.cons_bit _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G

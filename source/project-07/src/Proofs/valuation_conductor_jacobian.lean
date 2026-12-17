module
public import Proofs.minpoly_height_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm
public import Proofs.adjoin_finite_generation
public import Proofs.valuation_aeval_commutation
public import Proofs.jacobian_solution_uniqueness
public import Proofs.jacobian_determinant_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
namespace valuation_conductor_and_jacobian
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z hp, valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z hq,
    valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
  exact z.φ.map_one

theorem val_zero_implies_zero {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra kernel_nonzero
  have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hp hi
  rw [mul_inv_cancel₀ kernel_nonzero, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at this
  exact one_ne_zero this

theorem rel_inv_eq_inv_val {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hp hi
    rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [valuation_aeval_commutation.val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem conductor_well_defined {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    height_sum_diophantine_approximation_framework_2_2 j u a b = height_sum_diophantine_approximation_framework_2_2 j' u' a' b' := by
  unfold height_sum_diophantine_approximation_framework_2_2
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem monotone_in_e_valuation_conductor_and_jacobian_2 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) : main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem monotone_in_e_valuation_conductor_and_jacobian_3 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : bounded_dependence_with_constant e y p) : bounded_dependence_with_constant e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, monotone_in_e_valuation_conductor_and_jacobian_2 h hPb, hPe⟩

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def build_aux_poly {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem auxiliary_poly_satisfies_condition {ι : Type} (n : ℕ) (α : Fin n → ι) : main_estimates_and_descent (n + n) (build_aux_poly n α) := by
  obtain ⟨-, -, hX, -⟩ := bounded_poly_closure_properties_hold (ι ⊕ Unit) (Fin n) 0 0 0 0
  have log_height_bound_2 : ∀ k : Fin n, main_estimates_and_descent n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, house_pow_le_pow_house, -⟩ := bounded_poly_closure_properties_hold (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      bounded_poly_closure_properties_hold (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := bounded_poly_closure_properties_hold (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (house_pow_le_pow_house (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bounded_poly_closure_properties_hold (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => log_height_bound_2 k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem eval_and_derivative_of_auxiliary_poly {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (build_aux_poly n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (build_aux_poly n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [build_aux_poly, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [build_aux_poly, hc, mul_assoc]

theorem valuation_preservation_of {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (boolean_component_weight : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    cauchy_determinant x' v' I ∈ z.A ∧ z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (boolean_component_weight _ _).1 (hxi _), ?_⟩
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _ _).1 (hxi _), rel_inv_eq_inv_val z (hx _).1 (hxi _), (boolean_component_weight _ _).2, (hx _).2]
  have h := valuation_aeval_commutation.val_respects_aeval z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [aeval_determinant_commute.aeval_matrix_det_commutes, aeval_determinant_commute.aeval_matrix_det_commutes] at h
  simpa [cauchy_determinant, W] using h

theorem jacobian_criterion_for_algebraic_independence (h_equivariant_perm : Field.field_jacobian_criterion) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (shift_deriv : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      trivial_square_zero_spec ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (adjoin_field_generation.flatness_restrict x' ∘ I ∘ (Fintype.equivFin σ).symm)) = cauchy_determinant x' v' I := by
  open adjoin_field_generation in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := flatness_restrict x'
  have hcomp : ι ∘ x₀ = x' := algebraMap_gen_comp_coe_eq_id x'
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [ring_hom_comm_aeval, hcomp]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [homogeneous_form_eval_diophantine_approximation_main_2, hzero', map_zero])
  have det_bound_divisibility : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [homogeneous_form_eval_diophantine_approximation_main_2]
  have h_alg_indep_7 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := h_equivariant_perm σ ν (gen x') ρ x₀ (gen_of_gen_eq_top x') house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility h_alg_indep_7
  obtain ⟨-, -, hδ, hsum⟩ := homogeneous_poly_deriv_at_zero
  refine ⟨fun s l => ι (shift_deriv s (x₀ l)), shift_deriv.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2]
  · rw [wronskian_determinant_diophantine_approximation_framework_2_2, RingHom.map_det, cauchy_determinant, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end valuation_conductor_and_jacobian

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function valuation_conductor_and_jacobian
open Fintype (card)

theorem lift_quadruple_property_transfer_instance : lift_quadruple_property_transfer := by
  classical
  intro h_mult_jacobian h_exists_base hMin h_equivariant_perm G G₁ H G' h_twenty_over_r_lt_a f_is_additive a_mem_q h_17 h_intro_67 h_transfer_step g σ ν _ _ _ _ ρ hcard hρ F _ _ total_coeff_degree x v a b hT
    hS h_val_lt_one_3 h_j_eq_comp h_zero_condition
  obtain ⟨complexification_tensor_lift, hGH, hL2⟩ := h_twenty_over_r_lt_a
  have hG : good_function_structure_probabilistic_independence_bounds G := complexification_tensor_lift.1
  have hH : good_function_structure_probabilistic_independence_bounds H := hL2.1
  have h_iterate_le_3 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((complexification_tensor_lift.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with g_zero_def
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.lower_tail_sup g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.frame_growth_lower_bound g)
    exact hH.entropy_subadditive (hH.entropy_subadditive h2 h1) (hH.up h1 (by norm_num))
  have iterate_bound_3 : H g₀ ≤ H^[4] g := hH.iterate_bound_apply_g hg₀
  set S : ℝ := ∑ l, ht (x l) with h_s_def_2
  have h_diff_implies_strict : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up iterate_bound_3 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.frame_growth_lower_bound g₀; omega : 1 ≤ H g₀)) h_diff_implies_strict
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => height_nonneg_height_reduction_main_theorem _) (Finset.mem_univ l)
  have h_succ_embedding : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast total_coeff_degree
    have hx0 := height_nonneg_height_reduction_main_theorem (x t.1)
    have hxt := hxS t.1
    have g_eq : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [g_zero_def]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [g_eq]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, h_x_nonneg⟩ := h_exists_base
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, h_x_bound, hg₁, hX⟩ := h_transfer_step X₀ g₀ S _ ω hτ hω (h_x_nonneg H g₀ S h_diff_implies_strict)
  have h_g_leq : g ≤ g₁ := le_trans (by nlinarith) h_x_bound
  have h_remainder_4 : g₁ ≤ H^[4] g := hg₁.trans iterate_bound_3
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (h_iterate_le_3 k g₁).trans ((hH.1.iterate k h_remainder_4).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.size_bound_class g₁ := hX.1
  have degree_bounded_result : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => eval_and_derivative_of_auxiliary_poly (minpoly ℚ (x l)) (g + 1) (degree_bounded_result l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, over_field, hD, hx', complex_sign_to_zmod2, hgen⟩ := h_17 X g₁ (σ ⊕ ν) F x
    (fun l => build_aux_poly (g + 1) fun k => α (l, k)) hXs
    (fun l => monotone_in_e_valuation_conductor_and_jacobian_2 (by nlinarith) (auxiliary_poly_satisfies_condition _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans h_g_leq)
  set g₂ := G^[3] g₁
  have h_intro_hypothesis_2 : ∀ k, k ≤ 96 → X.existence_condition_embedding_conditions_and_enumeration G (G^[k] g₁) S := fun k hk =>
    h_mult_jacobian G G₁ X g₁ (G^[k] g₁) k S hG (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g₁) le_rfl
      (fun c _ => (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl).trans (complexification_tensor_lift.2 c)) hX
  have hX₂ : X.existence_condition_embedding_conditions_and_enumeration G g₂ S := h_intro_hypothesis_2 3 (by norm_num)
  have kernel_nonzero : ¬ has_small_degree_annihilator (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, h_last_component_5⟩ := h_intro_hypothesis_2 4 (by norm_num)
    exact fun h => h_last_component_5 (Or.inl h)
  have symplectic_faithful : exponent_bound_membership (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g₁)).resolve_left kernel_nonzero
  have h_alg_ind_indep : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, h_alg_ind_indep⟩
  have term_kudfom : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, bounded_dependence_with_constant (G g₁) E.y (x' l) := fun l => (hx' l).1
  have h_integral_element : ∀ l, bounded_dependence_with_constant (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (f_is_additive.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (bounded_poly_closure_properties_hold (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, bounded_dependence_with_constant (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (f_is_additive.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, monotone_in_e_valuation_conductor_and_jacobian_2 (h_g_leq.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g₁)) (hρ i), house_one_le_one_house_function_and_theta_polynomials, by simp, by simp⟩
  have hri : ∀ i, bounded_dependence_with_constant (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (f_is_additive.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → bounded_dependence_with_constant (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    symplectic_faithful p (monotone_in_e_valuation_conductor_and_jacobian_3 (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have inv_x_in_z_a : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (h_integral_element l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    val_zero_implies_zero z (valuation_aeval_commutation.val_respects_aeval z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(valuation_aeval_commutation.val_respects_aeval z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : val_in_adjoin x' x := fun p hp => by
    rw [← (valuation_aeval_commutation.val_respects_aeval z x' x hxA p).2, hp, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have hdet' := jacobian_nondegeneracy_transfer_theorem σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := f_is_additive.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨term_kudfom.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g₁), h_succ_embedding.trans (h_g_leq.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, monotone_in_e_valuation_conductor_and_jacobian_2 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (valuation_aeval_commutation.val_respects_aeval z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at this
    exact this.symm
  exfalso
  obtain ⟨v', shift_deriv, h_eventually_all_2, nonvanishing_log_representation⟩ := jacobian_criterion_for_algebraic_independence h_equivariant_perm ρ x' hzero' hdet' hind
  obtain ⟨-, h_val_pos, h_j_in_q⟩ := a_mem_q g₁ σ ν K₁ ρ x' v' (hcard.trans h_g_leq) (fun i => monotone_in_e_valuation_conductor_and_jacobian_2 h_g_leq (hρ i)) h_eventually_all_2
  have integrality_under_hasse_derivative_property : ∀ s l, bounded_dependence_with_constant (G (G g₁)) E.y (v' s l) := fun s l =>
    (f_is_additive.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_val_pos s l)
  have hsj : ∀ I, bounded_dependence_with_constant (G (G g₁)) E.y (cauchy_determinant x' v' I) := fun I =>
    (f_is_additive.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_j_in_q I)
  have h_exists_poly : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (integrality_under_hasse_derivative_property s l)
  have h_mul_self_sqrt := field_solution_compatibility_under_embedding solution_uniqueness_field_lifting_and_implicit_function_3 σ ν K₁ F ρ z x' v' x v h_eventually_all_2 hT hxA h_exists_poly
  have left_kernel_of_one_minus_eps := fun I => valuation_preservation_of z x' v' x v hxA inv_x_in_z_a (fun s l => ⟨h_exists_poly s l, h_mul_self_sqrt s l⟩) I
  let B := {I : σ → σ ⊕ ν // cauchy_determinant x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => adjoin_field_generation.flatness_restrict x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have card_lt_bound : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 h_g_leq
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.c_plus_8_le_C (i := 0) (h_succ_embedding.trans h_g_leq) (hcard.trans h_g_leq)
    exact hG.up (hG.c_plus_8_le_C h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → bounded_dependence_with_constant (G^[k] g₁) E.y p → bounded_dependence_with_constant g₂ E.y p := fun hk hp =>
    monotone_in_e_valuation_conductor_and_jacobian_3 (hG.iterate_monotone_in_exponent_height_bounds_transfer hk le_rfl) hp
  have hfr := h_intro_67 X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (adjoin_field_generation.flatness_restrict x')
    (card σ) shift_deriv B u hX₂ over_field hD (adjoin_field_generation.gen_of_gen_eq_top x') card_lt_bound
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (left_kernel_of_one_minus_eps β.1).2
        rw [← nonvanishing_log_representation β.1] at h
        change z.val (algebraMap (gen x') K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))) = _ at h
        rw [h0, map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at h
        exact h.symm), by
      change bounded_dependence_with_constant g₂ E.y (algebraMap (gen x') K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (adjoin_field_generation.flatness_restrict x' ∘ β.1 ∘ _)))
      rw [nonvanishing_log_representation β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z symplectic_faithful (fun y hy => (complex_sign_to_zmod2 y hy).2) (fun w => ⟨a w, h_val_lt_one_3 w⟩) (fun w => ⟨b w, h_j_eq_comp w⟩)
  have heq : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b =
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (algebraMap (gen x') K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, h_val_lt_one_3 w⟩) (fun w => ⟨b w, h_j_eq_comp w⟩) := by
    refine conductor_well_defined _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (adjoin_field_generation.flatness_restrict x' ∘ a w ∘ _)))
      rw [nonvanishing_log_representation, (left_kernel_of_one_minus_eps _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (adjoin_field_generation.flatness_restrict x' ∘ b w ∘ _)))
      rw [nonvanishing_log_representation, (left_kernel_of_one_minus_eps _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [h_s_def_2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast h_g_leq.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_sum_in_span : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h_sum_in_span
  rw [heq, hsum] at h_zero_condition
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end bounded_height_framework.V.height_bound_framework_2.weighted_family

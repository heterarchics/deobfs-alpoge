import Proofs.symplectic_basis_row_selection
import Proofs.rational_entrywise_bound
import Proofs.bounded_complex_properties_2
import Proofs.diophantine_approx_bounds_2
import Proofs.complex_lift_transform_identities

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.E
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Filter
open automorphic_transfer_framework.S hiding alternating_form_hyperbolic_basis hermitian_complex_structure
open fast_growing_bounds_algebraic (growth_param_conditions A vanishing_ideal_cone_geometry coordinate_integrality derivation_basis_structure to_lex_ordering theta_series_sum_theta_series_lie_algebra)
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over)
open theta_series_lie_algebra (submodule_of_sub seminorm_axioms)
variable {s : Sc} {n m g r i j l R : ℕ} {D : theta_structure_torus_fourier_theta_series n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance C_map_subtype_commutes {x : vec_2 n ℚ} [algebraic_element ℚ s x j] : algebraic_element K s (bounded_of_le K x) (j + 1) := ⟨fun y => (algebraic_element.proportional_entries_from (q := x y.1)).al y.2⟩
instance countable_mv_polynomial {A : Matrix σ τ ℚ} [algebraic_element ℚ s A j] : algebraic_element K s (map_int_poly_to_rat K A) (j + 1) := .rat_matrix_cast
instance embed_inr_to_complex : algebraic_element K s (2 : sq_matrix n K) 2 := ⟨one_add_one_eq_two (R := sq_matrix n K) ▸ cons_bit s 2⟩
instance vec_to_int : algebraic_element ℚ s (J (Fin g) ℚ) 2 := matrix_eq_entrywise (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact property_z_monotone_in_R s _)
theorem c_i_in_E [sc_reaches_class s g i] {c : ℚ} {a : matrix_over g ℚ} {v : theta_series_lie_algebra.is_product_function g r ℚ} {S : theta_series_lie_algebra.neighborhood_structure r ℚ} [algebraic_element ℚ s c i] [algebraic_element ℚ s a i] [algebraic_element ℚ s v i] [algebraic_element ℚ s S i] :
    fast_growing_bounds_algebraic.neighborhood_structure (s.tower_10_pow_100 (i + 6)) (submodule_of_sub c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective y <;>
    simp only [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact property_z_monotone_in_R s _
variable [u : bounded_by_s_class s D.L 0] [algebraic_element ℚ s D.w 0]
instance W_divisibility_four : algebraic_element K s (W D K) 4 := ⟨by unfold W; exact cons_bit s _⟩
instance divisibility_nine_divisibility_bounds_2 : algebraic_element K s (poly_p D K) 9 := have := u.dim; ⟨by unfold poly_p; exact cons_bit s _⟩
instance coordinate_projection_idempotent : algebraic_element K s (poly_q D K) 9 := have := u.dim; ⟨by unfold poly_q; exact cons_bit s _⟩
instance divisibility_nine_divisibility_bounds_4 : algebraic_element K s (lie_adjoint_and_bilinear_forms D K) 9 := have := u.dim; ⟨by unfold lie_adjoint_and_bilinear_forms; exact cons_bit s _⟩
instance divisibility_fifteen {χ : vec_2 n ℚ} [algebraic_element ℚ s χ 0] : algebraic_element ℚ s (analytic_path_structure D ℚ χ) 15 := have := u.dim; ⟨by unfold analytic_path_structure; exact cons_bit s _⟩
instance c_k_in_T {x : vec_2 n ℚ} [algebraic_element ℚ s x j] : algebraic_element ℚ s (iterated_power_tower_bounded_height_finiteness D ℚ x) (j + 14) := by
  have := u.dim
  have : algebraic_element ℚ s (D.w ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w) 8 := ⟨cons_bit s _⟩
  have : algebraic_element ℚ s ((D.w ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w)⁻¹ • transpose_relation D.L ℚ *ᵥ D.w) 10 := ⟨cons_bit s _⟩
  exact ⟨by unfold iterated_power_tower_bounded_height_finiteness; exact cons_bit s _⟩
instance cone_membership_divisibility {α : Type} [derivation_basis_structure ℝ α] {f : α → vec_2 n ℝ} [h : strong_transcendental_witness ℝ s f i] [sc_reaches_class s l 0] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ∈ to_onnf_abbrev D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (class_bounded_equivalence.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem existence_of_structured_sequence [sc_reaches_class s r 0] {J₀ : vec_2 n ℝ} (h : is_admissible_sub D J₀) (χ : Fin r → vec_2 n ℚ) [algebraic_element ℚ s χ 0] (p : ∀ j, S.hermitian_complex_structure D J₀ (bounded_of_le ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : automorphic_data_structure_automorphic_equivariance_bounds D g r, k.χ = χ ∧ ∀ j, algebraic_element ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * analytic_path_structure D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → vec_2 n ℚ) →ₗ[ℚ] (Fin r → vec_2 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ analytic_path_structure D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (analytic_path_structure D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (poly_q D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, identity_map_ofReal]
  have inverse_jacobian_column : ∀ {t x y}, algebraic_element ℚ s x (t + 20) → algebraic_element ℚ s y (t + 20) → algebraic_element ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ cons_bit s _⟩
  obtain ⟨g, shifted_finsupp_construction, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := alternating_form_hyperbolic_basis B (fun u v => by
      simp only [hB, skew_form_bilinear_identity, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, dotProduct_neg])
    (fun t => {x | algebraic_element ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : algebraic_element _ _ _ _) y (b : algebraic_element _ _ _ _) =>
      ⟨have := inverse_jacobian_column b a; ⟨cons_bit s _⟩, fun z (c : algebraic_element _ _ _ _) => have := inverse_jacobian_column a c; have := inverse_jacobian_column b c; ⟨cons_bit s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (e_operators_on_grade_one (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => vec_2 n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change vanishing_ideal_cone_geometry _ (Pi.single (M := fun _ => vec_2 n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact property_z_monotone_in_R s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : analytic_path_structure D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (analytic_path_structure D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1] at this
        rwa [skew_form_bilinear_identity])
      have m' : bounded_of_le ℝ (v j) ∈ G D ℝ 1 := G_map_ring_hom (Rat.castHom ℝ) (m j trivial)
      have := skew_form_bilinear_identity (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ bounded_of_le ℝ (v j)) (bounded_of_le ℝ (v j))
      rw [← skew_form_base_change, map_rational_matrix_mulVec, e, (e_operators_on_grade_one m').2.1, (e_operators_on_grade_one (ad_preserves_grading (j := 0) h.1 m')).2.1, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f_i_nonzero, f1, f2, l_fixes_vector_c⟩ : ∃ F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ, (∀ j, algebraic_element ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ analytic_path_structure D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (analytic_path_structure D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => matrix_eq_entrywise fun a i => (bound_iterated i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((bound_iterated i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← k_leq_R_bound, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, analytic_path_structure D ℚ (χ j) * poly_q D ℚ = analytic_path_structure D ℚ (χ j) ∧ (poly_q D ℚ)ᵀ * analytic_path_structure D ℚ (χ j) = analytic_path_structure D ℚ (χ j) := fun j =>
    ⟨matrix_bilinear_form_injective fun u v => by rw [← mulVec_mulVec, skew_form_bilinear_identity, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1], matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, skew_form_bilinear_identity, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1]⟩
  have pair_element : ∀ M : Matrix (fin_g_coproduct g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have algebraic_extension_formally_etale : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j))) = if i = j then poly_q D ℚ else 0 := fun i j => eigenvector_separation fun v => by
    have := congrFun (card_le_two_pow_T ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j))) *ᵥ v) - Pi.single j (poly_q D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => vec_2 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, l_fixes_vector_c, mulVec_mulVec, pair_element, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, shifted_finsupp_construction, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j)), F, ?_, algebraic_extension_formally_etale, fun i j => ?_⟩, rfl, fun j => ⟨f_i_nonzero j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, l_fixes_vector_c, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, pair_element, ← Matrix.mul_assoc, ← transpose_mul, algebraic_extension_formally_etale]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem solution_divisibility_and_nonvanishing [sc_reaches_class s g 0] [sc_reaches_class s r 0] (k : automorphic_data_structure_automorphic_equivariance_bounds D g r) [algebraic_element ℚ s k.χ 0] [∀ j, algebraic_element ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * analytic_path_structure D ℚ (k.χ j))) (x : vec_2 n ℚ) [algebraic_element ℚ s x 1] :
    algebraic_element ℚ s (k.s ℚ x) 30 ∧ fast_growing_bounds_algebraic.neighborhood_structure (s.tower_10_pow_100 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, algebraic_element ℚ s (k.E j) 19 := fun j => ⟨e j ▸ cons_bit s _⟩
  have : algebraic_element ℚ s (k.s ℚ x) 30 := ⟨cons_bit s _ (b := diagonal fun j => 2 * bounded_of_le ℚ (k.χ j) ⬝ᵥ lie_adjoint_and_bilinear_forms D ℚ *ᵥ x)⟩
  have : algebraic_element ℚ s (k.v ℚ x) 30 := ⟨cons_bit s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : algebraic_element ℚ s (k.a ℚ x) 30 := ⟨cons_bit s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - iterated_power_tower_bounded_height_finiteness D ℚ x • 1)⟩
  have : algebraic_element ℚ s (-iterated_power_tower_bounded_height_finiteness D ℚ x) 30 := ⟨cons_bit s _⟩
  have : sc_reaches_class s g 30 := ⟨count_in_set s _ _⟩
  exact ⟨inferInstance, c_i_in_E (i := 30)⟩
end diophantine_approximation_bounds_7.E

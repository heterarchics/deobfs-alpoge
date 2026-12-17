import Proofs.cyclotomic_adjoin_bounds
import Proofs.p_adic_approximation_3
import Proofs.lie_adjugation_intertwining_3
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial NumberField
open E (vector_field_and_frame_conditions)
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem rank_mul [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : is_integer_matrix_shimura_heights_and_zariski_topology p A) (y : is_integer_matrix_shimura_heights_and_zariski_topology q B) : is_integer_matrix_shimura_heights_and_zariski_topology (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem matrix_rank_map_invariant {A : Matrix a b ℂ} (x : is_integer_matrix_shimura_heights_and_zariski_topology q A) (σ : fixed_weight_structure) : is_integer_matrix_shimura_heights_and_zariski_topology q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem matrix_rank_sum_bound {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, is_integer_matrix_shimura_heights_and_zariski_topology q (A i)) : is_integer_matrix_shimura_heights_and_zariski_topology q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem rational_matrix_rank_scaling {A : sq_matrix n ℚ} (x : is_integer_matrix_shimura_heights_and_zariski_topology q (map_ofReal_formula A)) : ∃ B, frobenius_lift_framework.map_int_to_rat B = (q : ℚ) • A := by
  choose B h using fun i j => rational_integral_if_all_padic_norms_bounded (r := q * A i j) (by simpa [map_ofReal_formula] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem matrix_product_composition_filtered_ring_approximation (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : vec_2 k ℝ) : integrality_conditions_main A (integrality_conditions_main B y) = integrality_conditions_main (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (factorial_power_bound_inductive_growth_and_conjugacy_bounds (Rat.castHom ℝ) A B).symm)
theorem rational_cast_mem_iff {U : nat_le_mul_class n} {x : vec_2 n ℚ} : Rat.castHom ℂ ∘ x ∈ cons_bit U ↔ x ∈ U :=
  ⟨fun h => almost_complex_lattice_automorphic.L.coe_mem_real_span_iff.1 (almost_complex_lattice_automorphic.L.toR_mem_span_toR.2 fun φ => by
    simpa [Function.comp_def, int_to_rat_coe] using almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem span_le_iff {U : nat_le_mul_class n} {V : Submodule ℂ (vec_2 n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : cons_bit U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem lie_submodule_from_sub {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} (h : D.Sub U) : Lie.Sub D.L (cons_bit U) := fun x p y r => by
  rw [Lie.commutator_x, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie]
  refine neg_mem (span_le_iff (V := (cons_bit U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ cons_bit U from ?_) p)
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie]
  refine neg_mem (span_le_iff (V := (cons_bit U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ cons_bit U from ?_) r)
  rw [← good_filter, ← map_submodule_by_linear]; exact rational_cast_mem_iff.2 (h x p y r)
end

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
theorem left_cancel_J_mul_Jprime (σ : fixed_weight_structure) : b.J'.map σ * map_ofReal_formula (matrix_int_cast ℚ b.ι) = ε.map σ := by
  rw [← reduction_idempotent σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, show map_ofReal_formula (matrix_int_cast ℚ b.ι) = matrix_int_cast ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.pair_element.2.2.2.1
  simp only [← Matrix.mul_assoc, b.pair_element.1, b.pair_element.2.2.1] at this
  rw [this]
theorem rank_condition_from_galois_data {A : algebraic_group_decomposition D₁.n} {t : GL (Fin D.n) ℂ} (u : b.p_adic_field_data A t.1) {p : ℕ} (p0 : 0 < p) (x : is_integer_matrix_shimura_heights_and_zariski_topology p t.1) (y : is_integer_matrix_shimura_heights_and_zariski_topology p t⁻¹.1) :
    is_clearable_by_scaling (q * (p * q)) A.1 := by
  have H {B : sq_matrix D₁.n ℚ} {s} (e : b.J' * map_ofReal_formula B = s * b.J') (x : is_integer_matrix_shimura_heights_and_zariski_topology p s) := rational_matrix_rank_scaling (A := B) (q := q * (p * q)) (by
    rw [matrix_decomposition_approximation_and_galois_equivariance b (map_ofReal_formula B)]
    exact matrix_rank_sum_bound fun σ _ => rank_mul (matrix_rank_map_invariant b.rat.2.2.1 σ) (by rw [← reduction_idempotent σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, e]; exact matrix_rank_map_invariant (rank_mul x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show map_ofReal_formula A.1 * map_ofReal_formula A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.quarter_min.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem eq_of_map_f_eq {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : sq_matrix D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [transfer_data_structure_weight_decomposition_proximity.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem coprime_with_N_implies_in_set (hE : algebra_extension_step) (hA : q_properties) (hε : ε ∈ exists_commute D.L ℂ) (M : ℕ) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) :
    ∀ γ ∈ D.tag_of M, ∃ β ∈ D₁.tag_of M, matrix_int_cast ℚ b.ι * frobenius_lift_framework.map_int_to_rat γ.1 = frobenius_lift_framework.map_int_to_rat β.1 * matrix_int_cast ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 block_matrix_type).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 block_matrix_type).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.quarter_min.2.2.1.2.2.2.1 _ y0_in_domain_X, by
    rw [matrix_product_composition_filtered_ring_approximation, e, ← matrix_product_composition_filtered_ring_approximation]; exact b.quarter_min.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ y0_in_domain_X)⟩, fun l => by
      have H (k : G D.L ℚ) (h : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (shifted_finsupp_construction l k.1).1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(M : ℚ_[l])‖| ((shifted_finsupp_construction l k.1).1 - 1)) :
          lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (shifted_finsupp_construction l (Φ k).1).1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(M : ℚ_[l])‖| ((shifted_finsupp_construction l (Φ k).1).1 - 1) := by
        rw [show (shifted_finsupp_construction l (Φ k).1).1 = b.ext _ (shifted_finsupp_construction l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (eq_of_map_f_eq b _ _), ext_sub_one_identity]
        exact ⟨ext_preserves_valuation_rank b one_pos.le h.1, ext_preserves_valuation_rank b (abs_nonneg _) h.2⟩
      refine membership_near_identity_iff.2 ⟨G_map_ring_hom _ (Φ _).2, H _ (membership_near_identity_iff.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (membership_near_identity_iff.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem galois_descent_criterion_approximation_and_galois_equivariance (fx : ∀ (F : vector_field_and_frame_conditions) [FiniteDimensional ℚ F] z, (∀ σ : fixed_weight_structure, is_vanishing_on_set F σ (.refl ℂ) → σ z = z) → z ∈ F) : lie_adjugation_intertwining.main_implication_chain_lie_adjugation_intertwining := by
  intro hC hO hT hR hD hB hE hA D h_remaining_16
  obtain ⟨c_k_in_T, hT⟩ := hT D
  obtain ⟨nat_matrix_to_real, hR⟩ := hR D h_remaining_16
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨sigma_embedding_s_component, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨inverse_jacobian_column, hB⟩ := hB D h_remaining_16 ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨inverse_jacobian_column, (((c_k_in_T + 2) * nat_matrix_to_real + 2) * sigma_embedding_s_component + 2) * inverse_jacobian_column + ((c_k_in_T + 2) * nat_matrix_to_real + (((c_k_in_T + 2) * nat_matrix_to_real + 2) * sigma_embedding_s_component + 2) * inverse_jacobian_column) + 1, fun y U B am bounded_of_succ max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am bounded_of_succ max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨R, q, hq, scaling_factor_existence, dg, real_span_lie⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := root_set_product_with_cyclotomic (minpoly.ne_zero_of_finite ℚ δ) q0 real_span_lie
  obtain ⟨M, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ : ∃ M : vector_field_and_frame_conditions, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, C_times_plus_T_pow, hS⟩, fd, rk, cm⟩ := pair_action_identity (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) scaling_factor_existence.pt.2.1 r2 derivation_mul_valuation_bound_valuation_quadratic_form_bounds
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_prim : ζ ∈ M := derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_matrix_prox (j) : matrix_entries_in_field_weight_decomposition_proximity M (R.π j) := fun a c => derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((scaling_factor_existence.pr j).2.2.1 a c)
  have obtain_laurent := hζ.ne_zero q0.ne'
  have is_integral_zeta_pow (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, alpha_fun, mF⟩ : ∃ F : vector_field_and_frame_conditions, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ filtration_structure_valuation_eval_degree_root_set, inf_le_left, fun _ => Iff.rfl⟩
  have isderm_implies {A : sq_matrix D.n ℂ} (p : matrix_entries_in_field_weight_decomposition_proximity M A) (r : A.map (starRingAut : fixed_weight_structure) = A) : matrix_entries_in_field_weight_decomposition_proximity F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion alpha_fun).toLinearMap (IntermediateField.inclusion alpha_fun).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : fixed_weight_structure) = R.π (R.star_pair_index j) := (scaling_factor_existence.pr j).2.2.2.2.1
  have conjecture_implies_weak_conjecture : cons_bit 𝔱 ≤ cons_bit U := Submodule.span_mono (Set.image_mono le)
  have block_extract_lower_right {a} (m : a ∈ cons_bit U) := invariant_submodule_projection_dichotomy R (fun s p => lie_submodule_from_sub am.2.1 s (conjecture_implies_weak_conjecture p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_remaining_16.1 (comp_injective_on_functions Complex.ofRealHom (((almost_complex_lattice_automorphic.L.ad_trivial_kernel D.mem
    (eigenvector_separation fun a => ((R.span_covers_top _ (transform_preserves_nonvanishing_and_bounds_height R le_rfl e.elim)).1 _ (transform_preserves_nonvanishing_and_bounds_height R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (f_comp_zero _).symm))
  obtain ⟨ε, hε, e1, e2, g_inverse_lipschitz⟩ := real_form_eigenvalue_property R D.mem i
  have h_map_ring_hom_eq {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := eigenvector_separation fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have eventually_property_c_at_top (σ : fixed_weight_structure) (g : is_vanishing_on_set F σ (.refl ℂ)) : ε * ε.map σ = ε := (g_inverse_lipschitz _ (map_mulVecLin_commutes σ hε) 1 (by
    have p : (R.π i + R.π (R.star_pair_index i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.existence_of_commuting_projection i).2.1, (R.existence_of_commuting_projection i).2.2.1 _ fun e => by have := matrix_entry_negation_under_involution R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.star_pair_index i)).map σ = R.π i + R.π (R.star_pair_index i) := map_invariant_under_equiv (isderm_implies (A := R.π i + R.π (R.star_pair_index i)) (fun a c => add_mem (h_matrix_prox _ a c) (h_matrix_prox _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, involution_is_involutive_approximation_and_galois_equivariance R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_add, h_map_ring_hom_eq e1, h_map_ring_hom_eq e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (alpha_fun m) σ).1, by
      rw [← (cm z (alpha_fun m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion alpha_fun).toLinearMap) (IntermediateField.inclusion alpha_fun).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← eventually_property_c_at_top σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, factorial_power_bound_inductive_growth_and_conjugacy_bounds, double_map_cancel, orthogonal_symmetry D (map_mulVecLin_commutes σ hε) hε, eventually_property_c_at_top σ g,
        eventually_property_c_at_top σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (eventually_property_c_at_top _ equiv_refl_approximation_and_galois_equivariance)
    (fun z => (R.existence_of_commuting_projection i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commuting_element_diagonalizes R (fun s _ => c s) i).2.imp (g_inverse_lipschitz ω c)
  have vector_x {A : sq_matrix D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ cons_bit 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : is_integer_matrix_shimura_heights_and_zariski_topology q A := fun a c => by
    rw [decompose_linear_map R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (matrix_rank_sum_bound (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((is_integral_zeta_pow _).sub isIntegral_one).mul ((scaling_factor_existence.pr j).2.1 a c)
  have : ∀ j, ∃ A : algebraic_group_decomposition D₁.n, (D₁.Hom D₁ A.1 ∧ is_clearable_by_scaling (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ matrix_int_cast ℚ b.ι *ᵥ a = matrix_int_cast ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ matrix_int_cast ℚ b.ι *ᵥ a = matrix_int_cast ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ cons_bit U) := fun j => by
    obtain ⟨ν, n1, shift_two⟩ : ∃ ν, (R.z j ∉ cons_bit U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ cons_bit U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ cons_bit U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (rank_le_dim R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lie_submodule_from_sub am.2.1)
          (fun k m => (block_extract_lower_right (map_le_map_mulVecLin starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← map_submodule_by_linear, (R.existence_of_commuting_projection k).2.1, ← f_comp_zero (starRingAut : fixed_weight_structure)]; exact mt (comp_injective_on_functions _) (R.existence_of_commuting_projection k).1
    obtain ⟨t, g, t1, t2⟩ := exists_group_element_eigenvalue R ν obtain_laurent
    have trans_basis_subset : ∀ s ∈ cons_bit U, t.1 *ᵥ s = s := fun s m => transform_preserves_nonvanishing_and_bounds_height R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (block_extract_lower_right m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (shift_two k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [decompose_linear_map R t1 t2]
      refine isderm_implies (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_prim _) (one_mem _)) (h_matrix_prox k a c)
      · rw [Matrix.map_add _ (map_add _), identity_map_ofReal]
        refine congrArg _ ((map_sum (starRingAut : fixed_weight_structure).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (involution_is_involutive_approximation_and_galois_equivariance R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, matrix_entry_negation_under_involution, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ cons_bit U, map_ofReal_formula A.1 *ᵥ map_ofReal_formula (matrix_int_cast ℚ b.ι) *ᵥ s = map_ofReal_formula (matrix_int_cast ℚ b.ι) *ᵥ s := fun s m => vector_equality_from_jprime b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, left_cancel_J_mul_Jprime, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← (group_G_membership.1 g).2 _ hε, ← equiv_inv_left_cancel σ s, ← map_submodule_by_linear, ← map_submodule_by_linear,
        ← mulVec_mulVec, trans_basis_subset _ (map_le_map_mulVecLin σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ integrality_conditions_main C w = map_ofReal_formula C *ᵥ (Complex.ofRealHom ∘ w) :=
      (map_submodule_by_linear _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have Y_main := b.quarter_min.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, Y_main, ?_⟩)).2.2, rank_condition_from_galois_data b u scaling_factor_existence.pt.2.1 (vector_x t1 t2)
      (vector_x (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => stabilizer_membership.1 (inv_mem (stabilizer_membership.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => comp_injective_on_functions (Rat.castHom ℂ) (by rw [map_submodule_by_linear, map_submodule_by_linear]; exact fU _ (rational_cast_mem_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [comp_injective_on_functions Complex.ofRealHom (x := integrality_conditions_main A.1 (integrality_conditions_main _ y)) (y := integrality_conditions_main _ y) (by
        rw [rc, rc]
        exact fU _ (almost_complex_lattice_automorphic.L.lie_algebra_galois_descent.2 fun φ => almost_complex_lattice_automorphic.L.toR_mem_span_toR.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ obtain_laurent), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * map_ofReal_formula (matrix_int_cast ℚ b.ι) = ε := left_cancel_J_mul_Jprime b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [map_submodule_by_linear] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commuting_element_diagonalizes R (fun s m => by rw [(group_G_membership.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have quarter_min := b.quarter_min.2.2.1
  have h1 := nat_poly_bound_growth_bound_predicates le_rfl hq
  have covering_property_fast_growing_bounds_algebraic := b.quarter_min.2.1
  refine ⟨D₁, matrix_int_cast ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.quarter_min.1, n1, ⟨quarter_min.1.imp fun _ p => ⟨p.1, p.2.1.trans covering_property_fast_growing_bounds_algebraic, p.2.2⟩, quarter_min.2⟩,
    scale_submodule h1 (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates h1 (hD M F S q rk C_times_plus_T_pow alpha_fun hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => rational_cast_mem_iff.1 ?_⟩,
    coprime_with_N_implies_in_set b hE hA hε⟩
  have m := transform_preserves_nonvanishing_and_bounds_height R conjecture_implies_weak_conjecture fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := height_inv_inv_le quarter_min.2.1
  refine transform_preserves_nonvanishing_and_bounds_height R conjecture_implies_weak_conjecture fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← identity_map_ofReal (Rat.castHom ℂ), ← hI, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← mulVec_mulVec]
  refine (congrArg _ (vector_equality_from_jprime b fun σ => ?_)).trans (mulVec_zero _)
  have := (block_extract_lower_right (map_le_map_mulVecLin σ m) j).resolve_right n
  rw [map_submodule_by_linear, mulVec_mulVec, ← (commuting_element_diagonalizes R (fun s _ => map_mulVecLin_commutes σ hε s) j).1, ← left_cancel_J_mul_Jprime b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure

import Proofs.number_field_height_bounds_5
import Proofs.bounded_lattice_approximation_2
import Proofs.adjoint_map_lie_properties

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open MvPolynomial almost_complex_lattice_automorphic augmented_filter_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data homogeneous_poly_eval_set_irreducible_component_dimension_3)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation inner_derivation_mod valuation_ring_contraction family_of_points lie_subalgebra_construction conj_implies_same_norm frobenius_twist_norm)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def lie_algebra_height_bound : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ (𝔥 : matrix_quadratic_form_bounds.Lie (g + r)) (N : ℕ), theta_series_lie_algebra.good_sequence_properties 𝔥 T ∧ 𝔥 ≤ lie_subalgebra_construction ⊥ T ∧ theta_series_lie_algebra.spectral_gap_data 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem lie_height_bound_from_hypothesis_1 (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (h : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_universal_property) : lie_algebra_height_bound := fun g => theta_series_lie_algebra.chain_threshold_structure.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.projection_decomposition_bound l theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bottom_is_subalgebra p.1).1, le_rfl, u⟩
theorem lie_height_bound_from_hypothesis_2 (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (h : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_bound) : lie_algebra_height_bound := fun g => theta_series_lie_algebra.chain_threshold_structure.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.iff_decomposition l).2 (a.2.1 A m), c⟩
  rw [theta_series_lie_algebra.combined_lie_algebra, sup_eq_left.2 (show theta_series_lie_algebra.pair_well_formed g ⊥ ≤ theta_series_lie_algebra.minimal_sub_object T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.orbit_stabilizer_axioms_2 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem centralizer_join_subset (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) {𝔲 : theta_series_lie_algebra.Sub r} (hu : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {p T : triplet_structure (g + r)} (pm : p ∈ theta_series_lie_algebra.extended_siegel_domain g r) (structure_equiv_lift : T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) p)
    {𝔥 : matrix_quadratic_form_bounds.Lie (g + r)} (a1 : theta_series_lie_algebra.good_sequence_properties 𝔥 T) (a2 : 𝔥 ≤ lie_subalgebra_construction ⊥ T) :
    theta_series_lie_algebra.good_sequence_properties (theta_series_lie_algebra.pair_well_formed g 𝔲 ⊔ 𝔥) T ∧ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲 ⊔ 𝔥) T = theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.combined_lie_algebra 𝔲 p) p := by
  have le : theta_series_lie_algebra.pair_well_formed g ⊥ ≤ theta_series_lie_algebra.pair_well_formed g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, double_submodule_via_product, -⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.join_preserves_isotropic_and_rank_bound l hu (a1.top_divides_y0 l) ((theta_series_lie_algebra.lie_ideal_kernel_subset a2 T).trans ((theta_series_lie_algebra.height_bounds_and_theta_series_approximation.projection_subset_complement l theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bottom_is_subalgebra structure_equiv_lift.1).trans
    (theta_series_lie_algebra.lie_ideal_kernel_subset (sup_le_sup_left le _) T)))
  rw [← theta_series_lie_algebra.height_bounds_and_theta_series_approximation.projection_complement_equality l hu pm structure_equiv_lift]
  exact ⟨a1.up le_sup_right u1.2.1, double_submodule_via_product.antisymm (theta_series_lie_algebra.lie_ideal_kernel_subset (sup_le ((((l.orbit_stabilizer_axioms_2 g r).2.2 T structure_equiv_lift.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem matrix_kronecker_sigma {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : valid_params_probabilistic_independence_bounds a a') (h' : valid_params_probabilistic_independence_bounds b b') :
    valid_params_probabilistic_independence_bounds (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem algebraic_independence_product_galois (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : valid_params_probabilistic_independence_bounds (fun i => σ (a i)) a') (h' : valid_params_probabilistic_independence_bounds (fun i => σ (b i)) b') :
    valid_params_probabilistic_independence_bounds (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using matrix_kronecker_sigma h h'
theorem product_sequence_property_decomposition {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (scaling_factor_existence (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (scaling_factor_existence a i)) ∧ ∀ i, P (scaling_factor_existence b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem relation_preserved_under_index_map_height_bound_number_field {ξ index_map_2 : κ → ℂ} {O : ValuationSubring ℂ} (h : inner_derivation_mod ξ index_map_2 O) (e : κ' → κ) : inner_derivation_mod (ξ ∘ e) (index_map_2 ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem relation_symmetry_height_bound_number_field {ξ index_map_2 : κ → ℂ} {O : ValuationSubring ℂ} (h : inner_derivation_mod ξ index_map_2 O) : inner_derivation_mod index_map_2 ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have h_is_algebraic_6 := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.algebraic_preserved_under_ring_map (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at h_is_algebraic_6
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b h_is_algebraic_6 (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ h_is_algebraic_6.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem number_field_embedding_degree_bound (σ : ℂ ≃+* ℂ) {K k k₃ : vector_field_and_frame_conditions} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k') (_ : NumberField (k ⊔ k' : vector_field_and_frame_conditions)),
      normalized_log_discriminant_height_bounds_and_theta_series_approximation k' = normalized_log_discriminant_height_bounds_and_theta_series_approximation k ∧ (finrank ℚ (k ⊔ k' : vector_field_and_frame_conditions) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [normalized_log_discriminant_height_bounds_and_theta_series_approximation, normalized_log_discriminant_height_bounds_and_theta_series_approximation, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem algebraic_independence_from_number_field (k : vector_field_and_frame_conditions) [NumberField k] {x : κ → ℂ} (h : ∀ i, scaling_factor_existence x i ∈ k) : matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem homogeneous_multivariate_integer_lift [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (scaling_factor_existence y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← theta_series_lie_algebra.hom_preserves_smul h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, scaling_factor_existence, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem box_sum_over_finite_set [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : vector_field_and_frame_conditions} {V}
    (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (X ×ˢ X') (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (scaling_factor_existence (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, h_tower_exists, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => homogeneous_multivariate_integer_lift (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := h_tower_exists hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem few_optimal_unfold {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (span_of_pair : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, valid_params_probabilistic_independence_bounds (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ scaling_factor_existence (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans span_of_pair)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f f_i_nonzero f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 f_i_nonzero) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', conj_implies_same_norm e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem sum_bound_by_fourth_power {h h' R β U P : ℝ} (h0 : 0 ≤ h') (pair_relation_def : 0 ≤ R) (h_beta_3 : 0 ≤ β) (upper_sub : 0 ≤ U) (poly_q : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (g_inverse_lipschitz : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u poly_q
  have weight_div_mul_left : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U upper_sub]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (weight_div_mul_left (by linarith))
  have a3 := g_inverse_lipschitz.trans (weight_div_mul_left (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [weight_div_mul_left a2, weight_div_mul_left s0, weight_div_mul_left (weight_div_mul_left s0)]))
  linarith [weight_div_mul_left s0, weight_div_mul_left (weight_div_mul_left s0), weight_div_mul_left (weight_div_mul_left (weight_div_mul_left s0))]
theorem rational_num_bound {h h' hM R s σ δ n C arc_relation_property nat_matrix_to_int supported_by_K_only sigma_embedding_s_component action_preserves_C lam_eq lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (pair_relation_def : 0 ≤ R) (n0 : 0 ≤ n)
    (intermediate_field_witness : 1 ≤ δ) (p_adic_prime_nonzero : 0 ≤ lam_eq) (l1 : 0 ≤ lL) (a0 : 0 ≤ action_preserves_C) (covering_property_fast_growing_bounds_algebraic : 0 ≤ Y) (h_witness_18 : s ≤ δ) (flattening_exists : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |arc_relation_property| + |nat_matrix_to_int| + |supported_by_K_only| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ sigma_embedding_s_component * δ ^ 2 + (s * lam_eq + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ nat_matrix_to_int * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (eventually_property_c_at_top : hM ≤ supported_by_K_only * (h' + 1))
    (g_inverse_lipschitz : h ≤ arc_relation_property * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (action_preserves_C + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|sigma_embedding_s_component| + lam_eq + n ^ 3 * (lL + W) + (n + 1) * W + 1 + action_preserves_C + |supported_by_K_only|) + 2) * Z := by
  have bound_iterated := abs_nonneg arc_relation_property
  have k_leq_R_bound := abs_nonneg nat_matrix_to_int
  have card_le_two_pow_T := abs_nonneg supported_by_K_only
  have block_matrix_assembly : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have poly_q : 1 ≤ P := by linarith
  have bounded_height_and_index : δ ≤ Z := by nlinarith
  have h_beta_3 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self sigma_embedding_s_component) flattening_exists (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (h_witness_18.trans bounded_height_and_index) p_adic_prime_nonzero
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have a_le_t_minus_invR_times_J_with_Q : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have ackermann_bound_by_A : Y ≤ W * Z := (le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic intermediate_field_witness).trans ZY
  have iterate_ack_four_le_ack_six := mul_le_mul_of_nonneg_left ackermann_bound_by_A n0
  have a7 := eventually_property_c_at_top.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have iterated_ackermann_bound_galois_descent_iterated_bounds : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) h_beta_3
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) h_beta_3
  have abs_le_one_cases := mul_le_mul_of_nonneg_right (show |supported_by_K_only| ≤ P by linarith) h1
  have main_result_step_three := mul_nonneg n0 covering_property_fast_growing_bounds_algebraic
  have linear_bound_coefficient := u _ (abs_nonneg sigma_embedding_s_component)
  have main_result_final := abs_nonneg sigma_embedding_s_component
  have := sum_bound_by_fourth_power (U := (|sigma_embedding_s_component| + lam_eq + n ^ 3 * (lL + W) + (n + 1) * W + 1 + action_preserves_C + |supported_by_K_only|) * Z) h1 pair_relation_def h_beta_3
    (by linarith [u _ p_adic_prime_nonzero, u _ a0, u _ card_le_two_pow_T]) poly_q e (by linarith [u _ a0, u _ card_le_two_pow_T])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ p_adic_prime_nonzero, u _ a0, u _ card_le_two_pow_T]) (by positivity) (by linarith)))
    (g_inverse_lipschitz.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ p_adic_prime_nonzero, u _ a0, u _ card_le_two_pow_T]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left bounded_height_and_index n0]
end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds

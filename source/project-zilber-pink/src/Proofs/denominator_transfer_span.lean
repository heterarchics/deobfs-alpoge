import Proofs.int_matrix_congruence_lift
import Proofs.descent_approximation_property
import Proofs.number_field_approximation_2
import Proofs.matrix_embedding_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data Submodule
open galois_descent_framework.adjoint_action_invariant_subspace (y0_in_X_adjoint_action_invariant_subspace)
open E.centralizer_idempotent_matrix_embedding (ad_embed_eq_mapMatrix mem_centralizer_iff_commute_eigenspace_valuation_conjugation)
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters height_growth_structure)
open NormedSpace (exp)
open scoped N.special_point_condition

variable {D' D E : data_bundle_almost_complex_lattice_automorphic} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* sq_matrix D'.n ℚ} {ρ : K →+* sq_matrix D.n ℚ}
  {ω : K →+* sq_matrix E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : sq_matrix D'.n ℚ} {g : sq_matrix E.n ℚ}
theorem scaling_preserves_theta_functoriality (b : theta_functoriality D' E ι N X) (i : D'.matroid_isomorphism D' β) (d : denominators_bounded_by N' β) : theta_functoriality D' E (ι * β) (N * N') X :=
  ⟨den_cocycle_identity b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (lift_mul_invariance.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change map_to_real_x (ι * β) *ᵥ y ∈ _
    rw [rat_det_mul, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, mul_inv_cancel_2 i, Matrix.mul_one, e]⟩)⟩
theorem main_injectivity_result (b : theta_functoriality D' E ι N X) (x : transfer_data_e7_padic_matrix_and_dense_action ι g β) (m : over_morphism_component_properties β ∈ height_growth_structure D') : over_morphism_component_properties g ∈ height_growth_structure E := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := connected_group_induction (P := fun h => ∃ k ∈ height_growth_structure E, ∀ v, k *ᵥ map_to_real_x ι *ᵥ v = map_to_real_x ι *ᵥ h *ᵥ v) ⟨1, one_mem_central_idempotent_decomposition, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, subgroup_closed_under_mul p (exp_ad_mem (map_to_real_x ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← intertwining_exp_commute_approximation_exponent_transfer (ad_equiv_real_scalar b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ height_growth_structure E) (show k = map_to_real_x g from map_int_poly_to_rat fun v => (real_span_le_iff (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (map_to_real_x g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (map_to_real_x g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) mem_real_span_top)).mp matrix_right_inverse
  change k *ᵥ int_to_rat_coe _ = map_to_real_x g *ᵥ int_to_rat_coe _
  rw [coe_matrix_vecMul_commute, x.map_submodule_by_linear c, ← coe_matrix_vecMul_commute w, ← coe_matrix_vecMul_commute w, mulVec_mulVec, ← group_element_commutes_with_projection matrix_right_inverse (root_of_unity_in_span_implies_property c), ← mulVec_mulVec, ← coe_matrix_vecMul_commute ι, matrix_left_inverse, ← coe_matrix_vecMul_commute ι, ← coe_matrix_vecMul_commute β]
  rfl
theorem subset_G (w : spectral_and_orbit_bound) (z : bounded_rational_solution_existence_bounded_complex_field_properties) (n : ℕ) : ∃ c, ∀ (D' E : data_bundle_almost_complex_lattice_automorphic) ι X W y, base_change_data n W D' → base_change_data n W E → theta_functoriality D' E ι 1 X → almost_complex_lattice_automorphic.W.multiplicative_submultiplicative D' W y →
    almost_complex_lattice_automorphic.W.multiplicative_submultiplicative E (W ^ c) (integrality_conditions_main ι y) := by
  obtain ⟨c, p⟩ := commuting_basis_from_involution w z n
  obtain ⟨d, q⟩ := commuting_subset_span_bound w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := p D' W y (map_int_to_rat 1) o' s (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans o.2.2.2))
    (by simp [integrality_conditions_main, map_int_to_rat])
  obtain ⟨A, rfl⟩ := rat_matrix_integer_lift b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((map_to_real_x (matrix_int_cast A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (map_to_real_x (matrix_int_cast A)).mulVecLin).ge (mem_map_of_mem cancellation_mod_three))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (matrix_mul_cast_commutes A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← quadratic_form_equals_bilinear] at t ⊢
    refine (le_mul_of_one_le_left (nonneg_centralizer_extension m _) (Nat.one_le_cast.2 (p_is_nonunit o'.2.1))).trans ((bilinear_form_scaling_relation o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (product_le_pow_sum o.iterate_R_ge_two (nat_le_pow_main_reduction_assembly o.1 o.iterate_R_ge_two) t (nonneg_centralizer_extension s.1.1 _)).trans (computable_pred_nat_le_computable_function_closure_5 o.iterate_R_ge_two (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (ad_equiv_real_scalar b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def alternating_form_structure : Prop := Set.range cast_vec_int_to_rat = (span ℤ {v | ∃ (b : 𝓞 K) (x : vec_2 D'.n ℤ), v = ω b *ᵥ ι *ᵥ cast_vec_int_to_rat x} : Set (vec_2 E.n ℚ))
theorem denominator_divisibility_from_span (r : Set.range ω = commutant_of_lie_element E) (l : alternating_form_structure ω ι) (x : transfer_data_e7_padic_matrix_and_dense_action ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  energy_vector (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := dvd_map d u
    rw [x.map_submodule_by_linear (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem denominator_property_transfer_via_span (r : Set.range ω = commutant_of_lie_element E) (l : alternating_form_structure ω ι) (x : transfer_data_e7_padic_matrix_and_dense_action ι g β) (d : denominators_bounded_by N β) : denominators_bounded_by N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, denominator_divisibility_from_span r l x k.2.2⟩
variable (s : irreducibility_and_nonzero D') (r' : Set.range ρ' = commutant_of_lie_element D')
include s r'
theorem fin2_to_int_embedding (r : Set.range ρ = commutant_of_lie_element D) (b : theta_functoriality D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : compatible_homomorphism_data ρ' ρ j α :=
  ⟨rank_in_subset.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := transfer_data_structure_weight_decomposition_proximity.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem ring_homomorphism_from (r : Set.range ρ = commutant_of_lie_element D) (b : theta_functoriality D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, p_is_nonunit s⟩⟩
  pair_shift (v := 1) (fun z => one_ne_zero (rank_in_subset.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := exists_omega_conjugation s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = commutant_of_lie_element E) (b : theta_functoriality D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem inv_sq (r : Set.range ρ = commutant_of_lie_element D) (a : theta_functoriality D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.matroid_isomorphism D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := fin2_to_int_embedding s r' q b h
  obtain ⟨η, e1, e2, rfl, eventually_property_c_at_top⟩ := entropy_sqrt_bound B (fin2_to_int_embedding s r' r a k)
  have c : ∀ f, ω f ∈ commutant_of_lie_element E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ commutant_of_lie_element D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ ad_linear_map_simultaneous_diagonalization_lie E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [ad_embed_eq_mapMatrix (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (c f)), mulVec_mulVec _ η, eventually_property_c_at_top, ← mulVec_mulVec, ad_embed_eq_mapMatrix (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (c' f)), ← Matrix.mul_assoc, eventually_property_c_at_top,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, eventually_property_c_at_top, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, eventually_property_c_at_top,
        Matrix.mul_assoc]
  refine ⟨η, ⟨rank_in_subset.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, eventually_property_c_at_top⟩
  obtain ⟨v, -, rfl, -⟩ := exists_g_properties (b.2.2.2.1 _ y0_in_X_adjoint_action_invariant_subspace) p
  refine (congrArg (· ∈ D.X) (intertwining_exp_commute_approximation_exponent_transfer (ad_equiv_real_scalar m v) _)).mpr (exp_ad_preserves_set _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (rat_det_mul η ι).symm))).mpr (a.2.2.2.1 _ y0_in_X_adjoint_action_invariant_subspace)
theorem complement_mul_mu (i : D'.matroid_isomorphism D' β) (d : denominators_bounded_by N' β) (c : ∀ w ∈ commutant_of_lie_element D', w * β = β * w) : ∃ g, E.matroid_isomorphism E g ∧ transfer_data_e7_padic_matrix_and_dense_action ι g β :=
  (inv_sq s r' q b h q (scaling_preserves_theta_functoriality b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem compatible_structure_canonical_family (l : alternating_form_structure ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.tag_of M, ∃ γ ∈ E.tag_of M, map_int_to_rat γ * ι = ι * map_int_to_rat γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := group_element_gives_hom m
  obtain ⟨g, g1, g2⟩ := complement_mul_mu s r' q b h i (scaled_aeval_is_integer _) (commutation_divisibility d m)
  obtain ⟨g', -, eta2_over_eta3_cubed⟩ := complement_mul_mu s r' q b h (group_element_gives_hom (inv_mem m)).1 (scaled_aeval_is_integer _) (commutation_divisibility d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := exists_group_element_from_scalar (M := M) g1.2.2 (transfer_data_e7_padic_matrix_and_dense_action.eq b (g2.mul eta2_over_eta3_cubed) .one_2 (inverse_property γ).1) (denominator_property_transfer_via_span q l eta2_over_eta3_cubed (scaled_aeval_is_integer _))
    (denominator_property_transfer_via_span q l ((g2.sub_2 .one_2).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact scaled_aeval_is_integer B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem orbit_set_def (l : alternating_form_structure ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : morphism_data_spectral_diophantine_framework D' B t' l') : ∃ l, morphism_data_spectral_diophantine_framework E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := complement_mul_mu s r' q b h i d (fixed_vectors_under_group m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel_2 g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, main_injectivity_result b g2 m, denominator_property_transfer_via_span q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← mul_inv_cancel_2 i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, mul_inv_cancel_2 i, Matrix.mul_one]
omit s r' q b h
theorem bounded_factorial_instance (w : spectral_and_orbit_bound) (z : bounded_rational_solution_existence_bounded_complex_field_properties) (downward_map : descent_property_prop_descent_approximation_framework) : matrix_determinant_diophantine_approximation.transfer_property_matrix_determinant_diophantine_approximation := fun n => by
  classical
  obtain ⟨c, sp⟩ := subset_G w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, theta_functoriality D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (p_is_nonunit s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := pair_action_identity s
  obtain ⟨K', _, _, -, ρ', r', K_difference_in_span, -⟩ := pair_action_identity s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, p_is_nonunit s'⟩⟩
  have inv_apply_2 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 using fun j : K' →+* K => E.centralizer_idempotent_matrix_embedding.subpolynomial_counting_bound s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, inv_apply_2, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, inv_apply_2 _, and_self]
  replace bounded_height_and_index_main_implication : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, inv_apply_2 _] using bounded_height_and_index_main_implication j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := fintype_ring_homs_bound K' K
  have iterate_99 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have double_submodule_via_product : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (transpose_relation D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (K_difference_in_span.trans (l'.trans l)))), Int.natAbs_pos.2 unit_shift_lemma,
    (iterate_99 b₀.2.2.2.2.1).trans ((u1 _ _).trans (double_submodule_via_product X)), Nat.div_pos l' (p_is_nonunit s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := ring_homomorphism_from s' r' r b
    obtain ⟨η, i, rfl, t⟩ := inv_sq s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, energy_vector (fun x => (nonzero_weight_existence_main_implication_chains_2 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := dvd_map d x
    obtain ⟨A, f⟩ := pair_four_eq_neg_2 _ ((transpose_relation D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_matrix_mul_vec_commute (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have one_le_y_x : ∀ B, |(transpose_relation (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((g_inverse_lipschitz j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (matrix_left_inverse.trans ((Nat.pow_le_pow_left (iterate_99 b₀.2.2.2.2.1) _).trans (up (matrix_right_inverse.trans l)))) (iterate_99 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (one_le_y_x 0).trans (Nat.cast_le.2 (double_submodule_via_product X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (downward_map _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (compatible_structure_canonical_family s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) (nonzero_weight_existence_main_implication_chains_2 j) a.pos.2.1 a.pos.2.2.1) (a.theta_specialization i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result⟩, integer_null_vector_existence_result⟩ := orbit_set_def s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) (nonzero_weight_existence_main_implication_chains_2 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, denominator_bound_monotone eta2_over_eta3_cubed (le_trans (by omega) (double_submodule_via_product _))⟩, analytic_zeta_polynomial_dependence_result⟩, ?_, approximation_level_monotone (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, one_le_y_x B, by omega⟩ (e2 j) (approximation_level_monotone p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change map_to_real_x l₁ *ᵥ map_to_real_x (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← rat_det_mul, integer_null_vector_existence_result, rat_det_mul, ← mulVec_mulVec]
  exact congrArg _ e

end almost_complex_lattice_automorphic.zmod_two

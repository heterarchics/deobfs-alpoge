import Proofs.bilinear_form_lattice_realization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : vec_2 m ℝ}
theorem existence_of_polarization_data {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) (eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r) (F : good_eta_pair L E e f) {J : vec_2 n ℝ} {μ : fixed_weight_structure → Fin r → ℤ}
    (h : ∀ σ i, B L (unit_conjugate J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ vanishing_propagation L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : root_data_structure L J E A ⊤, P.normalization_structure ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have top_level_sigma_equals_base : ∀ x, x ∈ cons_bit (⊤ : nat_le_mul_class n) := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, eval_shift_hom, fun i => ⟨t.e0 i, fun k => ⟨t.spectral_sum_mul_e i k, t.auxiliary_complex_matrix_G_result i k⟩, t.property_embedding_monotone_in_R i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.eval_shifted i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => top_level_sigma_equals_base _, fun _ _ => top_level_sigma_equals_base _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => symmetry_maps_minimal_into_sub w.1 (fun i => ⟨w.2 σ i, by
      rw [t.bounded_moment_condition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w_of_EE_identity w_of_WEx_identity σ i j => (F σ).elim
    (fun p => minimal_lie_sub_is_least w_of_EE_identity w_of_WEx_identity (minimal_lie_sub_closed_under_B (t.S_sigma_preserves_span_e_f cm p (e_i_in_minimal_lie_sub i)) (e_i_in_minimal_lie_sub j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : transcendental_witness E σ (.refl ℂ)
  · rcases transcendental_witness.iterate_R_ge_two cm p.symm with k | k
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).congr k]; exact t.h_lift_zmod i j
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).conj k, show S matrix_conjugate (S (.refl ℂ) (B L (e i) (f i))) = _ from t.coprimality_of_Z_up i, map_neg, LinearMap.neg_apply, t.h_lift_zmod, neg_zero]
  · exact t.mapped_G_satisfies_condition F p (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub j))
theorem lattice_embedding_preserving_bracket {Λ : Submodule ℤ (vec_2 m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : structure_alt_jac n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ integer_cast_bound_at_level x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ integer_cast_bound_at_level x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, integer_cast_bound_at_level, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ integer_cast_bound_at_level x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → sq_matrix n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * complex_exponential_at_rational (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have submatrix_2 : ∀ x : vec_2 n ℂ, Θ * ∑ i, x i • complex_exponential_at_rational (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : sq_matrix n ℤ, Θ * complex_exponential_at_rational M = Θ * complex_exponential_at_rational N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ integer_cast_bound_at_level (w i j) = Θ *ᵥ integer_cast_bound_at_level (-w j i) by
      rw [show integer_cast_bound_at_level (-w j i) = -integer_cast_bound_at_level (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, b_antisymmetric])) k
  · rw [show complex_exponential_at_rational (∑ k, c i k j • c k) = ∑ k, integer_cast_bound_at_level (w i j) k • complex_exponential_at_rational (c k) from Matrix.ext fun p q => by
      simp only [complex_exponential_at_rational, integer_cast_bound_at_level, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show complex_exponential_at_rational (c i * c j - c j * c i) = complex_exponential_at_rational (c i) * complex_exponential_at_rational (c j) - complex_exponential_at_rational (c j) * complex_exponential_at_rational (c i) from
      Matrix.ext fun p q => by simp [complex_exponential_at_rational, mul_apply], submatrix_2, hw, b_eq_ad_mul_vec, ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec y, mulVec_mulVec y, ← submatrix_2]; rfl
def TransferData (π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ) (θ : ℂ) (N : ℕ) : Set (vec_2 m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem integral_bracket_preserving_embedding {π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (TransferData π θ N))) :
    ∃ (L : structure_alt_jac n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : sq_matrix n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ complex_exponential_at_rational φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ complex_exponential_at_rational Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (vec_2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (vec_2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ M) → ∀ v ∈ Submodule.span ℤ (TransferData π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact fixes_standard_basis_polarization_weight_structure_2 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ Submodule.span ℤ (TransferData π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (integer_cast_bound_at_level x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, integer_cast_bound_at_level, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := TransferData π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (TransferData π θ N) = Λ at β le g
  have cl : ∀ ψ : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (integer_cast_bound_at_level x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (integer_cast_bound_at_level x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← int_ad_mul_compat_complex]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := lattice_embedding_preserving_bracket (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (fixes_standard_basis_polarization_weight_structure_2 j)⟩
  obtain ⟨φ, hφ⟩ := of_entries π fun j => (b _).1 (by simpa only [pow_zero, one_smul, fixes_standard_basis_polarization_weight_structure_2] using g 0 (Pi.single j 1))
  obtain ⟨Ω, sym_implies⟩ := of_entries (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, sym_implies, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem descent_of_polarization_via_galois (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : J ∈ special_mu_set L') (P : root_data_structure L' J E' A ⊤) (cm : matrix_entrywise_bounded_analytic E) (t : principal_element_conditions L' E A P.e P.f P.c) {π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ}
    (p1 : ∀ x, π x ∈ vanishing_propagation L' P.e P.f) (p2 : ∀ w ∈ vanishing_propagation L' P.e P.f, π w = w) (two_pow_le_ack_three : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (pow_four_le_two_pow : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (ad_H_is_diagonalizable : ∀ σ, transcendental_witness E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (h_lift_indep : θ ∈ E)
    (theta_nonvanishing_teichmuller_lift_congruence : IsIntegral ℤ θ) (lift_component : star θ = θ) (h_alg_indep_2 : ∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → transcendental_witness E σ ρ) {T : Finset fixed_weight_structure} (T1 : ∀ ρ : fixed_weight_structure, ∃ σ ∈ T, σ θ = ρ θ)
    (iterated_tower_bounds : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (TransferData π θ N))) :
    ∃ (L : structure_alt_jac n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : vec_2 m ℂ → vec_2 n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (complex_exponential_at_rational φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : fixed_weight_structure) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    embedding_data_automorphic_transfer_framework L L' φ ∧ delta_to_real_matrix φ *ᵥ J ∈ special_mu_set L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : sq_matrix n ℚ) (x : vec_2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : root_data_structure L (delta_to_real_matrix φ *ᵥ J) E A ⊤, P'.normalization_structure ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, sym_implies, ind⟩ := integral_bracket_preserving_embedding pow_four_le_two_pow theta_nonvanishing_teichmuller_lift_congruence l β
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (hensel_lemma_style a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have le_exp_sub_one := hensel_lemma_style a2 inj
  have finite_place_pos : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (matrix_image_in_submodule (ind (vanishing_propagation L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : fixed_weight_structure, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (integer_cast_bound_at_level x) by
      rw [s_smul_compat, map_pow, a, ← ad_H_is_diagonalizable σ (h_alg_indep_2 _ _ a), sigma_fixes_embedded_integer_vector]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : fixed_weight_structure, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (s_matrix_compat σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have h_is_root_2 : ∀ σ x, Θ *ᵥ S σ (complex_exponential_at_rational φ *ᵥ x) = π (S σ x) := fun σ x => by rw [integer_matrix_commutes_with_conjugation, hφ]
  have growth_factor_expr : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [s_preserves_b, hm]
  have h_vanishing_cardinality : ∀ σ x y, Θ *ᵥ S σ (B L (complex_exponential_at_rational φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [growth_factor_expr, h_is_root_2, ← finite_place_pos, two_pow_le_ack_three]
  obtain ⟨ι, division_algebra_bound, ι2⟩ : ∃ ι : vec_2 m ℂ →ₗ[ℂ] vec_2 n ℂ, (∀ x, monotone_predicate_le E x → monotone_predicate_le E (ι x)) ∧
      ∀ (σ : fixed_weight_structure) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := P_idempotent sym_implies h_lift_indep ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ h_lift_indep).1
    refine ⟨Q ∘ₗ (complex_exponential_at_rational φ).mulVecLin, fun x a => q_bracket_bound _ (a.complex_exponential_at_rational φ), fun σ x => (pm_identity σ (complex_exponential_at_rational φ *ᵥ x)).trans ?_⟩
    rw [h_is_root_2]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [growth_factor_expr, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [s_preserves_b, pow_four_le_two_pow], by simp]
  have t' : principal_element_conditions L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (e_i_in_minimal_lie_sub i))).symm), fun i => division_algebra_bound _ (t.spectral_sum_mul_e i), fun i => division_algebra_bound _ (t.auxiliary_complex_matrix_G_result i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.property_embedding_monotone_in_R, s_composition, ι2, RingEquiv.trans_apply, star_aut_is_star, lift_component],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.eval_shifted i j d, map_zero]⟩
  have F : ∀ σ, ¬ transcendental_witness E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => le_exp_sub_one _ fun ρ => by
    rw [growth_factor_expr, s_composition, ι2, ι2]
    split_ifs with a b
    exacts [(p (h_alg_indep_2 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have hypotheses_structure_linearization_hypotheses : ∀ (σ : fixed_weight_structure) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [s_matrix_compat, s_symm_inverse_left]
  refine ⟨L, φ, Θ, ι, ⟨hβ, le_exp_sub_one, growth_factor_expr, h_is_root_2, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, jordan_decomposition_complex_pullback T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans matrix_conjugate) σ ((cm.2.2 σ θ h_lift_indep).2.symm.trans (congrArg σ lift_component))) (fun σ x y => by rw [hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, growth_factor_expr, s_preserves_b])
    (fun σ y => by rw [hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, int_matrix_mul_real_compat_complex, h_vanishing_cardinality, s_preserves_b, s_symm_inverse_left σ (unit_conjugate J)]) (fun x a => le_exp_sub_one x fun ρ => ?_) fun x a => le_exp_sub_one x fun σ => bilinear_form_injectivity h fun y => ?_,
    ?_, existence_of_polarization_data t' cm P.eval_shift_hom (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (integer_cast_bound_at_level x) = 0 := by
      rw [← hφ, ← int_matrix_mul_compat_complex, z, show integer_cast_bound_at_level 0 = (0 : vec_2 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := bilinear_form_injectivity h fun y => (gen P (shift_deriv (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) B_with_bot_is_bot
      (integer_cast_bound_at_level x)) (fun σ i => ⟨trivial, show B L' (integer_cast_bound_at_level x) (S σ (P.e i)) = 0 by
        rw [← sigma_fixes_embedded_integer_vector σ x, ← s_preserves_b, ← p2 _ (e_i_in_minimal_lie_sub i), ← two_pow_le_ack_three, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (lie_algebra_galois_descent.2 fun _ => trivial : y ∈ cons_bit ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, int_ad_mul_compat_complex, int_matrix_mul_compat_complex φ, hm, hφ, pow_four_le_two_pow]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), hypotheses_structure_linearization_hypotheses] at this
    exact by_contra fun d => s_nonzero_preservation d this
  · rw [b_antisymmetric, ← s_symm_inverse_left σ y, ← h_vanishing_cardinality, b_antisymmetric, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => map_q_matrix_injective (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, mul_integral_extension_automorphism_4, integer_matrix_commutes_with_conjugation, sym_implies, growth_factor_expr, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, one_le_y_x, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ le_pow_base_bound y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : sq_matrix n ℚ) (x : vec_2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, cast_vec_int_to_rat x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ le_pow_base_bound _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, mul_integral_extension_automorphism_4, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, mul_integral_extension_automorphism_4, sym_implies, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← map_q_matrix_injective (ex _ _ fun σ => by rw [conjugate_rational_is_id, conjugate_rational_is_id, one_integral_extension_automorphism]; exact y2 : le_pow_base_bound y = le_pow_base_bound (Pi.single j 1))]
  · rw [int_matrix_mul_real_compat_complex, h_vanishing_cardinality, s_smul_compat, mulVec_smul, s_composition, Function.comp, ι2]
    split_ifs
    exacts [by rw [← two_pow_le_ack_three, ← pow_four_le_two_pow, ← s_composition, ← s_preserves_b, eigenvalue_equation_for_P_e, s_smul_compat, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (minimal_lie_sub_is_least (comap_lie_sub_of_bilinear_map ιB mem_pow_of_subset) (fun i => ⟨e_i_in_minimal_lie_sub i, f_i_in_minimal_lie_sub i⟩) (Set.mem_of_eq_of_mem (finite_place_pos _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [s_composition, ι2, if_neg fun e => w (iterated_tower_bounds τ u σ b (ρ.injective (e.trans d.symm)))], s_composition, ι2, if_pos d, fx' _ d, finite_place_pos, ← s_composition, s_symm_inverse_left]
theorem projection_existence (h : J ∈ special_mu_set L') {e f : Fin r → vec_2 m ℂ} {π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ} (p1 : ∀ x, π x ∈ vanishing_propagation L' e f) (p2 : ∀ w ∈ vanishing_propagation L' e f, π w = w)
    (two_pow_le_ack_three : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← two_pow_le_ack_three, b_antisymmetric, two_pow_le_ack_three, ← b_antisymmetric]
  refine ⟨a, fun y => ⟨fun k => bilinear_form_injectivity h fun z => (a y z).symm.trans (minimal_lie_sub_is_least (shift_deriv (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) B_with_bot_is_bot y) (fun i =>
    ⟨⟨trivial, (b_antisymmetric _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (b_antisymmetric _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [e_i_in_minimal_lie_sub _, f_i_in_minimal_lie_sub _]), ← a, k, map_zero]
end almost_complex_lattice_automorphic.LT.A

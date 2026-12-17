import Proofs.complex_embedding_compat
import Proofs.lifting_automorphism_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : vec_2 m ℝ}

theorem bilinear_form_injectivity (h : J ∈ special_mu_set L') {x : vec_2 m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  ad_trivial_kernel h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem existence_of_commuting_projection (h : J ∈ special_mu_set L') (P : root_data_structure L' J E' A ⊤) (t : principal_element_conditions L' E A P.e P.f P.c) (cm : matrix_entrywise_bounded_analytic E) : ∃ π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ,
    (∀ x, π x ∈ vanishing_propagation L' P.e P.f) ∧ (∀ w ∈ vanishing_propagation L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, transcendental_witness E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ vanishing_propagation L' P.e P.f, B L' x w ∈ vanishing_propagation L' P.e P.f := fun x w => witt_ideal P (lie_algebra_galois_descent.2 fun _ => trivial)
  choose u u1 double_submodule_via_product using fun j => c_vertex_element h (fun _ => t.S_preserves_span_e_f) (i _) mem_pow_of_subset (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ, (∀ x, π x ∈ vanishing_propagation L' P.e P.f) ∧ ∀ x, ∀ w ∈ vanishing_propagation L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := double_submodule_via_product j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ vanishing_propagation L' P.e P.f, (∀ w ∈ vanishing_propagation L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (bilinear_form_injectivity h fun y => by
      rw [b_antisymmetric, ← p2 y _ (sub_mem (p1 x) a), b_antisymmetric, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.S_sigma_preserves_span_e_f cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (b_jacobi_identity x y w).symm, eq_sub_of_add_eq (b_jacobi_identity (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← s_symm_inverse_left σ w, ← s_preserves_b, ← s_preserves_b, p2 _ _ (t.S_sigma_preserves_span_e_f cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem P_idempotent {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : sq_matrix n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ complex_exponential_at_rational Ω *ᵥ x = θ • Θ *ᵥ x) (h_lift_indep : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ, (∀ v, monotone_predicate_le E v → monotone_predicate_le E (Q v)) ∧
      ∀ (σ : fixed_weight_structure) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((complex_exponential_at_rational Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((q_bracket_bound v c).complex_exponential_at_rational Ω).add ((q_bracket_bound v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem h_lift_indep b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (complex_exponential_at_rational Ω *ᵥ Q v + -z • Q v)) = _
    rw [s_smul_compat, map_add, s_smul_compat, integer_matrix_commutes_with_conjugation, mulVec_smul, mulVec_add, mulVec_smul, h, pm_identity, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem finitely_generated_submodule_criterion (π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (vec_2 m ℂ)}
    (le : ∀ N : AddSubgroup (vec_2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, solve_linear_system, zmod_two⟩ : ∃ F : Fin m → Submodule ℤ (vec_2 m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F solve_linear_system)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (integer_cast_bound_at_level x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (zmod_two j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem tower_one_lower_bound {π : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : structure_alt_jac n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : sq_matrix n ℤ),
      (Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ complex_exponential_at_rational φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ complex_exponential_at_rational Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (vec_2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (vec_2 m ℂ), (∀ N : AddSubgroup (vec_2 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (integer_cast_bound_at_level x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × vec_2 m ℤ => θ ^ q.1 • π (integer_cast_bound_at_level q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (integer_cast_bound_at_level x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := finitely_generated_submodule_criterion π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (integer_cast_bound_at_level x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← int_ad_mul_compat_complex]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := energy_vector (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (fixes_standard_basis_polarization_weight_structure_2 j)⟩
  obtain ⟨φ, hφ⟩ := of_entries π fun j => (b _).1 (by simpa only [pow_zero, one_smul, fixes_standard_basis_polarization_weight_structure_2] using g 0 (Pi.single j 1))
  obtain ⟨Ω, sym_implies⟩ := of_entries (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, sym_implies, fun N e j => le N e _ (d j)⟩

theorem matrix_bilinear_form_injective (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : Top.lifting_property_def_spectral_diophantine_framework := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : principal_element_conditions L' E A P.e P.f P.c := { three_way_shifted_sum P with spectral_sum_mul_e := fun i k => le ((three_way_shifted_sum P).spectral_sum_mul_e i k), auxiliary_complex_matrix_G_result := fun i k => le ((three_way_shifted_sum P).auxiliary_complex_matrix_G_result i k) }
  obtain ⟨π, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_of_commuting_projection h P t cm
  obtain ⟨θ, h_lift_indep, theta_nonvanishing_teichmuller_lift_congruence, lift_component, h_alg_indep_2, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, sym_implies, ind⟩ := tower_one_lower_bound pow_four_le_two_pow theta_nonvanishing_teichmuller_lift_congruence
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
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, jordan_decomposition_complex_pullback T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans matrix_conjugate) σ ((cm.2.2 σ θ h_lift_indep).2.symm.trans (congrArg σ lift_component))) (fun σ x y => by rw [hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, growth_factor_expr, s_preserves_b])
    (fun σ y => by rw [hypotheses_structure_linearization_hypotheses, hypotheses_structure_linearization_hypotheses, int_matrix_mul_real_compat_complex, h_vanishing_cardinality, s_preserves_b, s_symm_inverse_left σ (unit_conjugate J)]) (fun x a => le_exp_sub_one x fun ρ => ?_) fun x a => le_exp_sub_one x fun σ => bilinear_form_injectivity h fun y => ?_,
    ?_, t'.mk' cm P.eval_shift_hom (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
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

end almost_complex_lattice_automorphic.LT.A

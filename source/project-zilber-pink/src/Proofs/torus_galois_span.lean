import Proofs.padic_perturbation_convergence
import Proofs.padic_matrix_convergence_2
import Proofs.matrix_eigenvalue_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A
open Matrix Finset Filter Topology almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit almost_complex_lattice_automorphic.L Polynomial Complex
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)
open filtration_structure_module_map_teichmuller_2.H (exists_root_at_places mod_p_ring_hom)
open frobenius_lift_framework (rule_entry Eqv)

variable {n : ℕ} {U : nat_le_mul_class n}
theorem map_le_map_mulVecLin (σ : fixed_weight_structure) {v : vec_2 n ℂ} (h : v ∈ cons_bit U) : σ ∘ v ∈ cons_bit U := lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 h (φ ∘ₗ (to_rat_alg_hom σ).toLinearMap)
theorem maps_into {x : vec_2 n ℝ} : unit_conjugate x ∈ cons_bit U ↔ x ∈ real_span_lie U := ⟨fun h => toR_mem_span_toR.2 fun φ => lie_algebra_galois_descent.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem span_le_iff {W : theta_function_properties_trace_identities_and_valuation_bounds n ℂ} (h : ∀ a ∈ U, smul_linear_map ℂ a ∈ W) : cons_bit U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem theta3_eq_iff_orbit {δ : sq_matrix n ℚ} {b : ℂ} : b ∈ exists_root_at_places δ ↔ b ∈ scaling_factor_existence δ := filtration_structure_module_map_teichmuller_2.H.mem_complex_roots_iff_minpoly_root.trans (mem_rootSet_of_ne (filtration_structure_module_map_teichmuller_2.H.hom_zero_case δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : sq_matrix n ℚ} {k : Top.filtration_structure_filtration_weight_decomposition} {wt : ℂ → ℤ} {q : ℕ} {w : rule_entry q} {Q : ℚ[X]} {u : ℕ → sq_matrix n ℤ}
    (hr : ∀ b ∈ scaling_factor_existence δ, b ∈ k ∧ ‖b‖ = 1) (f : stabilizer_of_coloring k w.σ) (degree_triple : ¬ q ∣ 3) (h3 : congruent_mod_n 3 (u 3) 1)
    (h1 : ∀ b ∈ scaling_factor_existence δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (frobenius_lift_framework.map_int_to_rat (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ scaling_factor_existence δ) (m : ι → ℤ) :
    ((∀ σ : fixed_weight_structure, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : fixed_weight_structure, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : fixed_weight_structure, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, aeval_eigenvalue_map]
  have v : ∀ σ : fixed_weight_structure, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (ring_equiv_preserves_roots σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := valuation_bounds_for_polynomial_evaluation (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w degree_triple f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => proj_second_component (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (ring_equiv_preserves_roots σ (hb i))).1, -map_prod])
    fun z => valuation_finite_product_bound (units_map_uniformizer z) (z.ν.nonneg _) fun i => valuation_int_power_bound (units_map_uniformizer z) ((y 3 z fun x => degree_triple x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (units_map_uniformizer w).ne).1 ((v σ).symm.trans (root_of_unity_absval_one t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (primitive_root_relative_compactness p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (ring_equiv_preserves_roots σ (hb i))).1]

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} {δ : sq_matrix D.n ℚ}
theorem torus_extension_existence {U : nat_le_mul_class D.n} (h : x ∈ D.X) (m : x ∈ real_span_lie U) (a : U ≤ D.exists_commute U) : ∃ 𝔱, is_maximal_toroidal_subalgebra D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : nat_le_mul_class D.n | U ≤ W ∧ W ≤ D.exists_commute W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => mem_iff_ad_zero.1 (c q) a p ▸ zero_mem _, real_span_mono.2 l m⟩, fun b => ⟨fun p => mem_iff_ad_zero.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => mem_iff_ad_zero.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie b s, p s hs', p t ht',
    mem_iff_ad_zero.1 (c hs') t ht']
theorem map_compose_law (mt : is_maximal_toroidal_subalgebra D 𝔱 x) : cons_bit (D.minimal_sub_object x) = .span ℂ (Set.range fun σ : fixed_weight_structure => σ ∘ (I • unit_conjugate x)) := by
  have c : ∀ U, x ∈ real_span_lie U → Submodule.span ℂ (Set.range fun σ : fixed_weight_structure => σ ∘ (I • unit_conjugate x)) ≤ cons_bit U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => map_le_map_mulVecLin σ (Submodule.smul_mem _ _ (maps_into.2 h)))
  refine le_antisymm (span_le_iff fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ real_span_lie U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : fixed_weight_structure => σ ∘ (I • unit_conjugate x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, maps_into.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (hensel_lemma_style
      (V := .span ℂ (Set.range fun σ : fixed_weight_structure => σ ∘ (I • unit_conjugate x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (projection_satisfies_relation mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : vec_2 D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : vec_2 D.n ℂ) = unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat m)) from _root_.funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]] at h ⊢
    exact maps_into.2 (coe_mem_real_span ⟨coe_mem_real_span_iff.1 (maps_into.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : is_maximal_toroidal_subalgebra D 𝔱 x) (sp : good_element_structure_valuation_integral_closure_convergence D 𝔱 δ) : ∃ (ω : ℂ → vec_2 D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ exists_root_at_places δ, (∀ t ∈ cons_bit 𝔱, ∀ v,
    mod_p_ring_hom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : fixed_weight_structure, ω b (σ.symm ∘ (I • unit_conjugate x)) = wt (σ b) := by
  have : ∀ b ∈ exists_root_at_places δ, ∃ ω : vec_2 D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ cons_bit 𝔱, ∀ v, mod_p_ring_hom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ, fun t h v w => span_le_iff (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (filtration_structure_module_map_teichmuller_2.H.tensor_balance_indicator_extended sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show mod_p_ring_hom ℂ (ad D.L ℚ a) = ad D.L ℂ (smul_linear_map ℂ a) from
      good_filter (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (smul_linear_map ℂ a) *ᵥ v = φ (ad D.L ℂ (smul_linear_map ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • unit_conjugate x ∈ cons_bit 𝔱 := Submodule.smul_mem _ _ (maps_into.2 mt.1.2.2)
  have : ∀ b ∈ exists_root_at_places δ, ∃ w : ℤ, ω b (I • unit_conjugate x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • unit_conjugate x) ^ 3 = ad D.L ℂ (I • unit_conjugate x) by
      rw [ad_smul_linear_bilinear_symplectic_bounds, _root_.smul_pow, ad_left_cubed_is_neg_self (bounded_lattice_approximation.mem_limit_set_implies_in_domain mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector m
  have m' := theta3_eq_iff_orbit.2 (ring_equiv_preserves_roots σ (theta3_eq_iff_orbit.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (matrix_vecMul_map_commutes σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [matrix_vecMul_map_commutes, good_filter, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (map_le_map_mulVecLin σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem nth_element {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (le_add_dup : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm le_add_dup, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → vec_2 D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : is_maximal_toroidal_subalgebra D 𝔱 x) (hω : ∀ b ∈ exists_root_at_places δ, (∀ t ∈ cons_bit 𝔱, ∀ v,
  mod_p_ring_hom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : fixed_weight_structure, ω b (σ.symm ∘ (I • unit_conjugate x)) = wt (σ b))
include mt hω
theorem mem_open_map_mul {l : ℕ} [Fact l.Prime] (theta_log_map : p_adic_log_spectrum_bound) (P : transcendental_witness l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (vec_to_int : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : sq_matrix D.n ℚ_[l]) (y : vec_2 D.n ℚ_[l]) (i : ∀ s, is_toroidal_homomorphism D 𝔱 (aeval δ (Q s)))
    (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ cons_bit 𝔱 ∧
      ∀ b ∈ exists_root_at_places δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ AuxiliaryDataStructure l t (e (ω b (P.j ∘ y))) := by
  have one_le_y_x : P.j ∘ y ∈ cons_bit 𝔱 := ring_hom_maps_span_to_complex _ (span_rational_characterization.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ smul_linear_map ℚ_[l] a = smul_linear_map _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := smul_linear_map ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (smul_linear_map ℚ_[l]) ((i s).2.2 a m)).symm.trans (matrix_vecMul_map_commutes (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((ad_antisymmetric_simultaneous_diagonalization_lie (smul_linear_map ℚ_[l] a) y).trans (neg_eq_zero.2 ((digit_weighted_with_piecewise_gamma theta_log_map P h).map_complement f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (smul_linear_map ℚ_[l] a) from good_filter _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨one_le_y_x, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : sq_matrix D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (mod_p_ring_hom ℂ A *ᵥ z) := fun A => by
    rw [matrix_vecMul_map_commutes]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map vec_to_int).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [filtration_structure_module_map_teichmuller_2.H.aeval_eigenvector_rat w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, eigenvector_tendsto_scaled_minus_one (π := of fun i _ => e (z i)) ((digit_weighted_with_piecewise_gamma theta_log_map P h).map vec_to_int) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← matrix_vecMul_map_commutes, good_filter, (hω b m).1 _ one_le_y_x z w]
  exact map_mul e _ _
theorem dual_annihilator_of_submodule (sp : good_element_structure_valuation_integral_closure_convergence D 𝔱 δ) {y : vec_2 D.n ℂ} (one_le_y_x : y ∈ cons_bit 𝔱) (r : ∀ c : exists_root_at_places δ → ℤ, (∀ σ : fixed_weight_structure, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ cons_bit (D.minimal_sub_object x) := by
  classical
  have le : D.minimal_sub_object x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : vec_2 D.n ℂ →ₗ[ℂ] exists_root_at_places δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (cons_bit (D.minimal_sub_object x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (exists_root_at_places δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (hensel_lemma_style (V := ⨅ σ : fixed_weight_structure, LinearMap.ker (dotProductEquiv ℂ _ fun b : exists_root_at_places δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (map_compose_law mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := ad_L_injective_char_zero (bounded_lattice_approximation.mem_limit_set_implies_in_domain mt.1.1) (toLin'.injective (LinearMap.ext ((filtration_structure_module_map_teichmuller_2.H.complex_roots_split_minpoly sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ one_le_y_x v w).symm))))
  exact m'
theorem scale_factor (sp : good_element_structure_valuation_integral_closure_convergence D 𝔱 δ) {w : vec_2 D.n ℂ} {χ : vec_2 D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ cons_bit (D.minimal_sub_object x), Lie.commutator_x D.L ℂ z w = χ z • w) :
    ∃ b ∈ exists_root_at_places δ, ∀ z ∈ cons_bit (D.minimal_sub_object x), χ z = ω b z := by
  have le : D.minimal_sub_object x ≤ 𝔱 := sInf_le mt.1.2
  have K := filtration_structure_module_map_teichmuller_2.H.complex_roots_split_minpoly sp.2.2.1
  obtain ⟨b, graded_alg_hom_iterated, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.one_2, one_mulVec]; exact hw.1))
  refine ⟨b, graded_alg_hom_iterated, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * mod_p_ring_hom ℂ δ = mod_p_ring_hom ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.commutator_x]
  rw [mulVec_smul, ← (hω b graded_alg_hom_iterated).1 z a' _ (K.span_covers_top b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (intertwining_aeval_galois_descent_and_valuation_bounds c _).symm
end

theorem local_chart_and_good_point_imply_subgroup_intersection (theta_log_map : p_adic_log_spectrum_bound) (pl : arith_frob_at_existence) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (char_p_of : existence_of_coprime_valuation) (sep : uniqueness_via_bilinear_form) (property_N : unit_eigenvalue_condition) (fin : exists_torsion_bound) (S : zeta_measure_structure) (ord : power_series_order_bound S) : subgroup_intersection_property S :=
    fun D x k l _ P opaque_X_property_from_group_data ite_choice cm => by
  classical
  have ad_orthogonality : D.minimal_sub_object x ≤ D.exists_commute (D.minimal_sub_object x) := fun a p => mem_iff_ad_zero.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := torus_extension_existence cm.1 (projection_satisfies_relation cm.1).2.2 ad_orthogonality
  obtain ⟨k₁, _, ord⟩ := ord D ite_choice
  obtain ⟨δ, sp, to_mvpolynomial, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, triangular_action_conditions, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, orthogonal_complement_factorization, dp⟩ := deep theta_log_map P opaque_implication_3 fin opaque_X_property_from_group_data
  have := (conjugates_finite δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := scaling_factor_existence δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, p_adic_prime_nonzero, l1⟩ : ∃ E : Top.filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← independence_of_extension theta_log_map P (orthogonal_complement_factorization.trans p_adic_prime_nonzero), eigenvector_linear_independence, twist_unit, inf_eq_left.2 ad_orthogonality]
  have nm : ∀ ψ, is_toroidal_homomorphism D 𝔱 ψ → ∀ b ∈ scaling_factor_existence ψ, ‖b‖ = 1 := fun ψ h => (property_N D x mt.1.1 ψ h.1.1 h.2.1 (real_span_le_iff (W := LinearMap.eqLocus
    (map_to_real_x ψ).mulVecLin LinearMap.id).2 (fun a m => (coe_matrix_vecMul_commute ψ a).trans (congrArg int_to_rat_coe (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : rule_entry q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).is_Galois_equivariant_pair w.σ x x u → ∃ Q : ℚ[X], is_toroidal_homomorphism D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (frobenius_lift_framework.map_int_to_rat (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ scaling_factor_existence δ) → ∀ m : ι → ℤ, ((∀ σ : fixed_weight_structure, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : fixed_weight_structure, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := to_mvpolynomial ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (span_of_algebra_map_image s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.span_implies (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := filtration_structure_module_map_teichmuller_2.H.root_gives_eigenvector (theta3_eq_iff_orbit.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨filtration_structure_module_map_teichmuller_2.H.hom_zero_case _, (smul_eq_zero.1 ((filtration_structure_module_map_teichmuller_2.H.aeval_eigenvector_rat (filtration_structure_module_map_teichmuller_2.H.aeval_eigenvector_rat h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (theta3_eq_iff_orbit.2 m)).1 _ (Submodule.smul_mem _ _
        (maps_into.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (theta3_eq_iff_orbit.2 m)).2 1))) (filtration_structure_module_map_teichmuller_2.H.aeval_eigenvector_rat h Q)⟩
  obtain ⟨F, _, e, _, vec_to_int, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, boolean_component_weight⟩ := (pl l).2 P (.refl ℂ)
    have := @nth_element l _ ℂ v.ν.toNormedField P.j boolean_component_weight v.le_add_dup
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, units_map_uniformizer v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := mem_open_map_mul mt hω theta_log_map P e vec_to_int
  have h1 : h_nonzero (S.C D) E x P ≤ cons_bit (D.minimal_sub_object x) := span_le_iff_galois_condition.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], is_toroidal_homomorphism D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (frobenius_lift_framework.map_int_to_rat (u (l ^ s)))) ∧
        ∀ c : exists_root_at_places δ → ℤ, (∀ σ : fixed_weight_structure, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x opaque_X_property_from_group_data _ (span_of_algebra_map_image (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := char_p_of E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (span_of_algebra_map_image 1 |>.trans_eq (pow_one l)))
      have f' : stabilizer_of_coloring (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (opaque_implication_3 D _ k x opaque_X_property_from_group_data).2.1 _ fun b m => f' b (le_sup_left (b := E') (p_adic_prime_nonzero (orthogonal_complement_factorization m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).is_Galois_equivariant_pair · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, eqv_monotone dvd_rfl (reduction_congruence_equiv.1 (by
        rw [map_mul, reduction_congruence_equiv.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : exists_root_at_places δ => theta3_eq_iff_orbit.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨one_le_y_x, p⟩ := key Q g y i h (t.box_eqv v)
    choose τ p1 p2 using fun b : exists_root_at_places δ => p b b.2
    refine dual_annihilator_of_submodule mt hω sp one_le_y_x fun c h => e.injective ?_
    have a := prod_2 n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).one_2 n1) (by
      simp only [z, zero_pow (span_of_algebra_map_image _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a tendsto_one_zero
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b graded_alg_hom_iterated hb using fun i => scale_factor mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := char_p_of E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (span_of_algebra_map_image 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono p_adic_prime_nonzero).span_implies
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have y0_in_domain_X := span_le_iff_galois_condition.1 (le_refl (h_nonzero (S.C D) E x P)) _ g y o.span_implies ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.box_eqv ev)).2 _ (graded_alg_hom_iterated i')
  have a := prod_2 n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 y0_in_domain_X)] using congrArg e (h _ ⟨h1 y0_in_domain_X, Submodule.mem_sup_left y0_in_domain_X⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => theta3_eq_iff_orbit.1 (graded_alg_hom_iterated i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z lifting_with_ring_hom
  simp only [fun i => hb i z lifting_with_ring_hom]
  simpa using ((map_compose_law mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (graded_alg_hom_iterated i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) lifting_with_ring_hom

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A

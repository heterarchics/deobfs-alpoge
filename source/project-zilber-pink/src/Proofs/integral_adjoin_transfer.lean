import Proofs.etale_localization_transfer
import Proofs.jacobson_ring_boundedness

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation.N
open Set Function almost_complex_lattice_automorphic.evaluation_subspace.P almost_complex_lattice_automorphic.existence_large_set NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open integral_extension_automorphism (arithmetic_data_bundle_integral_extension_automorphism good_homomorphism_data weight_decomposition_data)
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem eval2_hom_injective_iff_subring {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem decomposition_of_scalar_element (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : bounded_by_iterated R (f ∘ ρ) (f a)) : bounded_by_iterated R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem element_in_set_under_condition {ρ : τ → A} {a : A} (h : bounded_by_iterated R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem tendsto_pow_zero_of_eps (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {s : matrix_degree_bounded.CoefficientData} {l : ℕ} {H : frobenius_lift_framework.graded_structure s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem element_in_adjoin_from_subring_condition {O : Subring algebraic_closure_Q_in_C} {R : ℕ} (h : ∀ z, vanishing_ideal_cone_geometry R z → z ∈ O) {f : T.R} (p : M.multiplicative_submultiplicative m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (matrix_int_cast i) _)
theorem existence_of_solution_for_nonzero_point (pt : hodge_locus_property) (a : main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, matroid_isomorphism a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.toextended_chart_data).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := solution_map_along_ring_hom p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem index_type_constructor (pt : hodge_locus_property) {C₀ C : D.galois_descent_data_approximation_admissibility} (h_is_o_one : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : valuation_lifting.linear_constraints C o m ε) {r : ℕ} (a : Fin r → main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, multiplier_structure (a i) (a j)) {K : integral_extension_automorphism.filtration_structure_filtration_weight_decomposition}
    (vanishing_set_function_family : FiniteDimensional ℚ K) (j : K →+* algebraic_closure_Q_in_C) (hj : ∀ a, (j a).1 = a) (h_size_bound_11 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → algebraic_closure_Q_in_C} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (transpose_relation s.L ℤ).det.natAbs ∣ N₀) (bound_g_by_beta_J : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : algebraic_closure_Q_in_C)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring algebraic_closure_Q_in_C} (hO : O = .closure (range ϑ))
    (combined_gauge_map : ∀ b : 𝓞 K, j b ∈ O) (block_to_move_alt : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.monomial_two_var c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (nat_abs_le_sup : T.k ≤ R₀) (char_coeff_range : TransferData R₀ ξ)
    (b_jacobi_identity : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → good_homomorphism_data (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, matroid_isomorphism (a i).P 𝒬 e g) → good_homomorphism_data (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        mod_p_lifting_condition N₀ (a i).P 𝒬 ∧ tale_local_solution_existence N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) (ψ : W.F ≃+* T.F), valid_witness_condition R₀ W ∧ integral_extension_automorphism.auxiliary_data_weight_decomposition_proximity o m ε W ψ ∧ ∀ G : W.main_axioms_valuation_subring_equivalence H N₀ → W.main_axioms_valuation_subring_equivalence H N₀, weight_decomposition_data (G · |>.fin) ∧
      weight_decomposition_data (G · |>.gen) ∧ weight_decomposition_data (G · |>.block_to_move_alt) ∧ weight_decomposition_data (G · |>.etale_and_subring) ∧ weight_decomposition_data (G · |>.main_matrix_factorization_conclusion) ∧ weight_decomposition_data (G · |>.fr) ∧ weight_decomposition_data (G · |>.perturbed_matrix) ∧ weight_decomposition_data (G · |>.hk) := by
  classical
  have va := valuation_instance_unconditional_frame_derivation_lift
  choose δ hδ using fun i => exists_valuation_ratio_hom (m.integer_matrix_one i)
  obtain ⟨c1, c2⟩ := Z_F_family O is li
  have c_in_o : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have units_map_matrix := fun j => (u_is_closed (a j).toextended_chart_data (c_in_o j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (u_is_closed (a j).toextended_chart_data (c_in_o j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, double_submodule_via_product⟩ := d1
    obtain ⟨k', u', triple_product_of_t_minus_one_is_zero, u4⟩ := p_adic_valuation_bound_spectral_decomposition_core.height_prod_le fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := divides_power_poly ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (structure_equiv_lift.mul_reverses_order (m.integer_matrix_one _)
      fun t x => by simp [fun i => homogeneous_degree_char.1 (m.integer_matrix_one i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (units_map_matrix j)
      ⟨k + k', _, mul_mem u1 triple_product_of_t_minus_one_is_zero, by rw [pow_add, double_submodule_via_product, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q box_theta_transform hQ modular_e4 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, bound_iterated, k_leq_R_bound⟩ := block_to_move_alt c p
      exact (power_expansion_in_adjoin ε units_map_matrix bound_iterated k_leq_R_bound (prod_mem fun _ _ => matrix_int_cast _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b tuple_x hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have h_divisibility_15 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have t_is_divisible_by_p := fun i N triangular_action_conditions (v : d₀ ∣ N) => ring1 (a i).toextended_chart_data (hδ _) κ hγ triangular_action_conditions (fun q p => h_divisibility_15 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (ad_characterization (a i).toextended_chart_data (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap algebraic_closure_Q_in_C T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (combined_gauge_map (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have alpha_mul_w_zero := fun i N triangular_action_conditions (v : d₀ ∣ N) => adjoin_inverse_eval triangular_action_conditions (t_is_divisible_by_p i N triangular_action_conditions v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).tolocal_chart_structure_nonvanishing_interpolation).1
  have over_preserves_membership := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((t_is_divisible_by_p i d₀ d0 dvd_rfl).2.1 ((over_preserves_membership i e).1 ▸ ((a i).P.t e).2)) ((t_is_divisible_by_p i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => etale_existence (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap algebraic_closure_Q_in_C T.F), derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap algebraic_closure_Q_in_C T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => etale_existence (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_integral_multiple_of_algebraic_element K)
    _ _ _ (hx i) (fun e c => derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3 (algebraMap algebraic_closure_Q_in_C T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have inverse_map_roundtrip : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap algebraic_closure_Q_in_C T.F).comp κ) (a i).t) := fun i =>
    have p := t_is_divisible_by_p i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (eval2_hom_injective_iff_subring (((algebraMap algebraic_closure_Q_in_C T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (over_preserves_membership i e).1).1 (etale_implies_injective_integral_adjoin_transfer (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (over_preserves_membership i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (t_is_divisible_by_p i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := alpha_mul_w_zero i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact localization_away_transfer (B := pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (over_preserves_membership i e).1)) (existence_of_solution_for_nonzero_point pt (a i) (u0 i))
  clear e1 e2
  have determinant_nat_abs : ∀ (S : Type) [CommRing S], (transpose_relation s.L S).det = ((transpose_relation s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := den_finite_set_divisibility κ (h_divisibility_15 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set algebraic_closure_Q_in_C) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (box_theta_transform i)) (iUnion_subset fun q => this _ (tuple_x q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have p_lifts_to_ring : ∀ (P : MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set algebraic_closure_Q_in_C) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : algebraic_closure_Q_in_C) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => p_lifts_to_ring (Q i) i subset_union_left
  choose b' hb' using fun q i => p_lifts_to_ring (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set algebraic_closure_Q_in_C)) q).trans subset_union_right)
  choose L ev hL inv_apply_2 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.range_characterization_of_embedding _).2 ⟨1, _, _, structure_equiv_lift.rho_invariant (g := g⁻¹) (m.integer_matrix_one (ε.symm l)), T.nu_nonzero_parabolic.2, rfl⟩
  choose c hc1 norm_inv_two_complex_le_one using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => t_is_divisible_by_p i N₀ n0 v1
  let pi_finsupp_prob_eq : T.G → T.F ≃ₐ[algebraic_closure_Q_in_C] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap algebraic_closure_Q_in_C T.F q) = _ from phi_of_base_ring_hom q, ext_iota_commutes]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, projection_is_surjective va (hπ g)⟩
  let W : arithmetic_data_bundle_integral_extension_automorphism D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => pi_finsupp_prob_eq (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap algebraic_closure_Q_in_C T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => lift_zmod_equidistribution_approximation _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have pair_relation_preserves_integrality := leftInverse_invFun o.inj.1
  have index_map_apply : ∀ x f z, W.set_indicator_representation (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1.symm
    exact (and_iff_right (proj_mem_domain o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_scalar_mul_invariant t⁻¹ h, val_scalar_mul_invariant t⟩))
  have integer_matrix_one : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, pair_relation_preserves_integrality]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [integer_matrix_one, integer_matrix_one, div_div_div_cancel_right₀ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.integer_matrix_one _), pow_one]))
  have holds_quadratic_form_packing_bounds : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have unit_of_not_dvd : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← modular_e4]; simp [W, hQ', mul_left_comm]
  have sl2f_apply_one_point : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (holds_quadratic_form_packing_bounds _ _).trans (by
    rw [unit_of_not_dvd, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => evaluation_nonzero_etale_subring_valuation _ (hδ _) (u0 i) fun f p =>
    ⟨_, (index_map_apply x f _).1 ⟨proj_mem_domain o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((index_map_apply x f _).2 (val_monotone_subgroup
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((index_map_apply x _ _).2 (val_of_algebra_map ⊥ x q)).2.1⟩
  have approx_of_leq_R : ∀ i x (e : W.S i →+* ℂ), W.triplet_structure (o.pr x) e → (a i).shift_le_x x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => valuation_value_unique_frame_derivation_lift_2 (val_monotone_subgroup (p.2 f)) ((index_map_apply x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => N_is_unit_in_subring (eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ)) n0
  have q_bracket_bound : ∀ i, (W.P i).base_change_data := fun i => lift_preserves_valid_presentation (a i).ok.1 (fun e f => Subtype.ext ((over_preserves_membership i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have pm_identity : ∀ i, submodule_extension_structure s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((determinant_nat_abs _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have ev_negation_identity : ∀ i, integral_extension_automorphism.good_homomorphism_data (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := alpha_mul_w_zero i N₀ n0 v1
    exact localization_away_transfer (B' := pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ)) N₀) bound_g_by_beta_J (st i).1
  have four_arg_typed_product : integral_extension_automorphism.auxiliary_data_weight_decomposition_proximity o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, phi_of_base_ring_hom, index_map_apply,
    fun g f => (congrArg (fun g => T.φ (π g f)) (pair_relation_preserves_integrality g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (pair_relation_preserves_integrality g)).trans (by rw [hζ, div_mul_cancel₀ _ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1)])⟩
  have field_extension_rational_function_closure : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.integer_matrix_one _)).trans (by rw [pow_one])
  have pointwise_has_witness : valid_witness_condition R₀ W := ⟨nat_abs_le_sup, ξ, char_coeff_range, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (over_preserves_membership i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (phi_of_base_ring_hom _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    property_preserved_under_composition_integral_adjoin_transfer _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := alpha_mul_w_zero i N₀ n0 v1
      have := b_jacobi_identity i
      exact jacobson_ring_boundedness.jacobson_property_holds R₀ N₀ s _ _ (pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((over_preserves_membership i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, pointwise_has_witness, four_arg_typed_product, fun _ =>
    ⟨⟨vanishing_set_function_family, h_size_bound_11, n0, fun f q e => congrArg (algebraMap algebraic_closure_Q_in_C T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, field_extension_rational_function_closure i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨ev_negation_identity i, q_bracket_bound i, pm_identity i, fun _ _ => rfl, fun κ' h => eval2_hom_etale κ' (ev_negation_identity i)
        ((eval2_hom_injective_iff_subring κ' _ h fun e => (over_preserves_membership i e).1).2 (inverse_map_roundtrip i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h alpha_mul_w_zero w_is_grade_zero => ?_, fun i i' d α h => ?_⟩⟩
  · rw [sl2f_apply_one_point, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (homogeneity_natural n0 _ _ a₀)
  · rw [sl2f_apply_one_point]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (inclusion_map_nonzero_preserved (u0 i)) (pow_ne_zero _ (inclusion_map_nonzero_preserved ((etale_subring_valuation.u_is_closed (a i).toextended_chart_data).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [holds_quadratic_form_packing_bounds, map_mul, unit_of_not_dvd, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, lift_solution_correspondence.2 (p2 ▸ solution_map_along_ring_hom h2 ψ), two_pow_le_ack_three, pow_four_le_two_pow⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, l_fixes_vector_c, -⟩ := (a i).fr x _ (approx_of_leq_R i x e h)
    refine ⟨f1.imp fun _ => lift_solution_correspondence.2, fun g q => (f2 g (lift_solution_correspondence.1 q).1).imp_right (· (lift_solution_correspondence.1 q)), fun β q => ?_⟩
    have t : ∀ (β : gl_int D.n) y, matrix_degree_bounded.transpose_2 (D := D) (D' := D) (matrix_degree_bounded.map_int_to_rat β.1) y = multiplicative_action_instance β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.tag_of 3, D.Hom D (matrix_degree_bounded.map_int_to_rat β.1) := fun β q => ⟨almost_complex_lattice_automorphic.L.ad_int_equivariance (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv β).2, (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv β).1, by simp⟩
    have := l_fixes_vector_c g ((h_is_o_one.tag_of g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).perturbed_matrix x w (approx_of_leq_R i x _ h).1 alpha_mul_w_zero w_is_grade_zero
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.triplet_structure (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨proj_mem_domain o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      valuation_value_unique_frame_derivation_lift_2 ((approx_of_leq_R i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (alpha_mul_w_zero.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (two_pow_le_ack_three u v).congr_deriv
      (congrArg (fun M : sq_matrix s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          valuation_value_unique_frame_derivation_lift_2 ((index_map_apply _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (val_of_algebra_map ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = pi_finsupp_prob_eq g from congrArg pi_finsupp_prob_eq (pair_relation_preserves_integrality g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (pair_relation_preserves_integrality g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (pi_finsupp_prob_eq g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).to_module_map, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (pi_finsupp_prob_eq g).symm ((a i).d e (pi_finsupp_prob_eq g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (pi_finsupp_prob_eq g).symm ((a i).d e (pi_finsupp_prob_eq g z))) (over_preserves_membership i' t).1) ((pi_finsupp_prob_eq g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (norm_inv_two_complex_le_one i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (index_map_apply _ _ _).2 (h.1 u v), h.2⟩

open basis_existence_decomposition (up r_le_f_r f_preserves_bound iterate_preserves_bound iterate_le_f_r algebraic_element_preserved_forward height_int_abs_bound det_algebraic_bound D_L_K_is_FF k_leq_R_bound) in
theorem sequence_property_under_conditions_integral_adjoin_transfer {F : ℕ → ℕ} (g : fast_growing_bounds_algebraic.fast_growing_structure F) (pt : hodge_locus_property) (vb : complex_minimal_model_property F) (product_sum_eval : existence_of_generator F) (unit_valuation_one_implies_isometry : localization_transfer F) (sl : finite_irreducible_components_conjecture F) : main_existence_statement_localization_algebraic_transfer (iterate_99 F) :=
    fun T D o C₀ m h_is_o_one C ε R s l H ν 𝒬 E₀ is li submatrix_2 sh alternating_form al => by
  classical
  have b : growth_param_conditions R := submatrix_2.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, combined_gauge_map, el, cl, ad_orthogonality⟩ := product_sum_eval (F R) (f_preserves_bound g b)
  have h_size_bound_11 : C.ζ 3 ∈ M.adjoin_set_from_b (F R) := IntermediateField.subset_adjoin _ _ (tower_exp_and_integral_bounds.denominator_monotone al (r_le_f_r g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, g_inverse_lipschitz⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, eventually_property_c_at_top⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, bounded_height_and_index_main_implication⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := r_le_f_r g R
  have choice_q_H_pi_bound := (r_le_f_r g _).trans_eq e2
  have m_divisible_by_three := (r_le_f_r g _).trans_eq g_inverse_lipschitz
  have choice_cp_log_q_bound := (r_le_f_r g _).trans_eq eventually_property_c_at_top
  have le_H_plus_one_times_pi := (r_le_f_r g _).trans_eq bounded_height_and_index_main_implication
  have choice_H_plus_one_le_2_b : R₅.factorial ≤ F R₅ := (tower_exp_and_integral_bounds.factorial_le_tower_exp _).trans (iterate_le_f_r g (b.trans (by omega)) (k := 1))
  have choice_b_le_T : F (F R₅) ≤ iterate_99 F R := by rw [← bounded_height_and_index_main_implication, ← eventually_property_c_at_top, ← g_inverse_lipschitz, ← e2]; exact basis_existence_decomposition.up g R 7 99
  have not_dvd_eight := r_le_f_r g R₅
  have galois_gl_finite_fiber_3 := r_le_f_r g (F R₅)
  have determinant_nat_abs : |(transpose_relation s.L ℤ).det| ≤ R₄ := by
    rw [← eventually_property_c_at_top, ← g_inverse_lipschitz, ← e2]
    exact height_int_abs_bound (det_algebraic_bound g (iterate_preserves_bound g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (basis_existence_decomposition.up g R 0 3)) (D_L_K_is_FF g ⟨b, sh.sz.1⟩))
  have kappa_injective := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (transpose_relation s.L ℤ)).trans_ne (sh.constant_direction_field.1 ▸ sh.constant_direction_field.2.1.transpose_relation)))
  have padic_valuation_prop : 2 ≤ R := k_leq_R_bound b
  rw [e2] at d1 combined_gauge_map el ad_orthogonality
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have vanishing_set_function_family : FiniteDimensional ℚ (M.adjoin_set_from_b (F R)) := (congrArg (fun E : integral_extension_automorphism.filtration_structure_filtration_weight_decomposition => FiniteDimensional ℚ E) combined_gauge_map.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.adjoin_set_from_b (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.adjoin_set_from_b (F R)) →+* algebraic_closure_Q_in_C, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.adjoin_set_from_b (F R)))).toRingHom, fun _ => rfl⟩
  have algebra_map_vec_eq : algebraMap algebraic_closure_Q_in_C ℂ ∘ ![j ξ, (d₀ : algebraic_closure_Q_in_C)⁻¹] = ![((ξ : (M.adjoin_set_from_b (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap algebraic_closure_Q_in_C ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have p_adic_hensellifting : ∀ z : algebraic_closure_Q_in_C, vanishing_ideal_cone_geometry (F R) z → bounded_by_iterated R₂ ![j ξ, (d₀ : algebraic_closure_Q_in_C)⁻¹] z := fun z h =>
    decomposition_of_scalar_element (algebraMap algebraic_closure_Q_in_C ℂ) (RingHom.injective _) (by rw [algebra_map_vec_eq]; exact el _ (algebraic_element_preserved_forward _ h))
  obtain ⟨r, a, -, hk, block_to_move_alt, pd⟩ := vb T D o C₀ m h_is_o_one R s l H ν 𝒬 E₀ R₂ _ submatrix_2 sh alternating_form choice_q_H_pi_bound (Fin.forall_fin_two.2
    ⟨algebraic_element_preserved_forward (j.comp (algebraMap (𝓞 (M.adjoin_set_from_b (F R))) (M.adjoin_set_from_b (F R)))) combined_gauge_map.1, tower_exp_and_integral_bounds.property_preserved_under_inverse (by
      simpa using tower_exp_and_integral_bounds.alpha_k_is_integer (K := algebraic_closure_Q_in_C) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) p_adic_hensellifting
  choose cs ρ pd r1 r2 using pd
  rw [g_inverse_lipschitz] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := index_type_constructor pt h_is_o_one is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) vanishing_set_function_family j hj h_size_bound_11
    (N' := R₄.factorial) (R₀ := iterate_99 F R) (ϑ := ![j ξ, (d₀ : algebraic_closure_Q_in_C)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial kappa_injective ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le determinant_nat_abs)).trans le_H_plus_one_times_pi))
    (Nat.factorial_dvd_factorial le_H_plus_one_times_pi) rfl rfl (fun i => cs _) rfl (fun c => tendsto_pow_zero_of_eps (algebraMap algebraic_closure_Q_in_C ℂ) (RingHom.injective _) (by
      rw [algebra_map_vec_eq, show algebraMap algebraic_closure_Q_in_C ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, bound_iterated, k_leq_R_bound⟩ := block_to_move_alt c p
      exact ⟨k, fun j => b (e j), fun j => element_in_adjoin_from_subring_condition (fun z h => element_in_set_under_condition (p_adic_hensellifting z h)) (bound_iterated _), k_leq_R_bound.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (submatrix_2.2.1.1.2.2.2.2.1.trans (by omega)) ⟨tower_exp_and_integral_bounds.denominator_monotone combined_gauge_map.1 (by omega), combined_gauge_map.2⟩ (fun i => jacobson_ring_boundedness.twisted_discriminant (pd _).1) fun i N triangular_action_conditions int_weight_to_lie iso => by
      have e1 := unit_valuation_one_implies_isometry R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) triangular_action_conditions int_weight_to_lie
      rw [eventually_property_c_at_top] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (fintype_property_transfer choice_cp_log_q_bound (pd _).1) s l H ν 𝒬 _ (hyperplane_property_transfer (by omega) sh) (a (e i)).ok.1
        (fintype_property_transfer_with_ideals choice_cp_log_q_bound (pd _)) iso e1 _ R₅.factorial_pos (by rw [bounded_height_and_index_main_implication])
      exact ⟨e1, this.1, property_transfer_with_denominator ((g.mono choice_H_plus_one_le_2_b).trans choice_b_le_T) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => ad_orthogonality p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation.N

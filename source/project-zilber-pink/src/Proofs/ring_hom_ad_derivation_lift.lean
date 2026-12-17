import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix MvPolynomial
open matrix_degree_bounded (CoefficientData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : CoefficientData} {n N : ℕ}

theorem ad_map_ring_hom_composition (P : subspace_data_structure A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : vec_2 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [subspace_data_structure.ad, ad_equivariance, Matrix.sum_apply, map_sum]

theorem ad_map_ring_hom_frame_derivation_lift_2 (L : structure_alt_jac N) (ψ : B →+* B') (x : vec_2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem map_ring_hom_frame_derivation_lift_2 (ψ : B →+* B') : (diag_weight_shift s B).map ψ = diag_weight_shift s B' := by
  ext i j; by_cases h : i = j <;> simp [diag_weight_shift, diagonal_apply, h]

theorem ring_hom_preserves_matrix_vector_product (g : sq_matrix N B) (x : vec_2 N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem ad_of_matrix_vector_product_expansion (L : structure_alt_jac N) (g : sq_matrix N B) (x : vec_2 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem preserved_under_ring_hom_composition_frame_derivation_lift_2 {P : subspace_data_structure A s.N n} {φ : A →+* B} {g : sq_matrix s.N B} (h : lie_subalgebra_carrier_condition P φ g) (ψ : B →+* B') :
    lie_subalgebra_carrier_condition P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, ad_map_ring_hom_frame_derivation_lift_2] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [subspace_data_structure.ad, ad_equivariance, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [subspace_data_structure.ad, ad_equivariance, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [ad_of_matrix_vector_product_expansion, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, ad_map_ring_hom_composition, map_ring_hom_frame_derivation_lift_2] at e
    simpa [Function.comp_def] using e

theorem map_ring_hom_frame_derivation_lift_3 (g : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (block_extract_lower_right (Int.castRingHom B) g Q) = block_extract_lower_right (Int.castRingHom B') (g.map ψ) Q := by
  unfold block_extract_lower_right
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem preserved_under_ring_hom_composition_frame_derivation_lift_3 {P : subspace_data_structure A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : sq_matrix s.N B}
    (h : matroid_isomorphism P 𝒬 φ g) (ψ : B →+* B') : matroid_isomorphism P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨preserved_under_ring_hom_composition_frame_derivation_lift_2 h.1 ψ, fun Q hQ => ?_⟩
  rw [← map_ring_hom_frame_derivation_lift_3, h.2 Q hQ, MvPolynomial.map_map]

theorem product_evaluation_formula_frame_derivation_lift (a b : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (block_extract_lower_right (Int.castRingHom B) a Q) := by
  unfold block_extract_lower_right
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem identity_matrix_evaluation (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom B) (1 : sq_matrix N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold block_extract_lower_right
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem general_evaluation_formula (g : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold block_extract_lower_right
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem ratio_of_solutions_properties {P : subspace_data_structure A s.N n} {φ : A →+* B} {g g' : sq_matrix s.N B} (hg : lie_subalgebra_carrier_condition P φ g) (hg' : lie_subalgebra_carrier_condition P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * diag_weight_shift s B = diag_weight_shift s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with boolean_component_weight
    have hy : y = g' *ᵥ v := by rw [boolean_component_weight, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← boolean_component_weight]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : diag_weight_shift s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * diag_weight_shift s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = diag_weight_shift s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem preserved_under_unit_multiplication {P : subspace_data_structure A s.N n} {φ : A →+* B} {g h : sq_matrix s.N B} (hg : lie_subalgebra_carrier_condition P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * diag_weight_shift s B = diag_weight_shift s B * h) :
    lie_subalgebra_carrier_condition P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem fin3_cast_inj_of_char_ne_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem commutant_diag_condition {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : sq_matrix s.N k) :
    u * diag_weight_shift s k = diag_weight_shift s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [diag_weight_shift, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact fin3_cast_inj_of_char_ne_two h2 _ _ this
  · intro hc
    ext i j
    simp only [diag_weight_shift, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem smooth_main_implication_consequence : smooth_main_implication := by
  intro h_intro_59 h_assumption_4 h_extra_13 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, P_holds_for_algebra_map, h_aeval_scaling, hk⟩ := h_assumption_4 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, h_log_height_5, hw⟩ := sh.constant_direction_field
  obtain ⟨⟨nat_seq_to_real_seq, hI⟩, -, -⟩ := sh.inv
  obtain ⟨supported_by_K_only, -, h_indicator_sum⟩ := h_intro_59 s.N l H h_log_height_5
  refine ⟨N₁ * 2 * nat_seq_to_real_seq.factorial * supported_by_K_only.factorial, by positivity, ?_⟩
  intro p e hp h_prime_contains he k _ _ _ x hx
  have kernel_nonzero : ∀ m : ℕ, m ∣ N₁ * 2 * nat_seq_to_real_seq.factorial * supported_by_K_only.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact h_prime_contains (h0.trans hm)
  have h_n_ne_zero : (N₁ : k) ≠ 0 := kernel_nonzero _ ⟨2 * nat_seq_to_real_seq.factorial * supported_by_K_only.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast kernel_nonzero 2 ⟨N₁ * nat_seq_to_real_seq.factorial * supported_by_K_only.factorial, by ring⟩
  have h_is_integral_20 : (nat_seq_to_real_seq.factorial : k) ≠ 0 := kernel_nonzero _ ⟨N₁ * 2 * supported_by_K_only.factorial, by ring⟩
  have supported_by_k_3 : (supported_by_K_only.factorial : k) ≠ 0 := kernel_nonzero _ ⟨N₁ * 2 * nat_seq_to_real_seq.factorial, by ring⟩
  have h_valid_encoding_2 : algebraic_group_decomposition.base_change_data nat_seq_to_real_seq (⊤ : Subring k) := ⟨(nat_seq_to_real_seq.factorial : k)⁻¹, trivial, inv_mul_cancel₀ h_is_integral_20⟩
  have h_valid_encoding_cond : algebraic_group_decomposition.base_change_data supported_by_K_only (⊤ : Subring k) := ⟨(supported_by_K_only.factorial : k)⁻¹, trivial, inv_mul_cancel₀ supported_by_k_3⟩
  obtain ⟨hex, huniq⟩ := hk k x h_n_ne_zero
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set period_domain_seminorm_axiom_bundle : k →+* k := iterateFrobenius k p e with h_frobenius_iter
  have h_extra_hypothesis_5 : ∀ a, period_domain_seminorm_axiom_bundle a = a ^ p ^ e := fun a => by simp [period_domain_seminorm_axiom_bundle, iterateFrobenius_def]
  have h_nonzero_9 : period_domain_seminorm_axiom_bundle.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, h_extra_hypothesis_5, hx]
  have squared_polynomial_bound : matroid_isomorphism P 𝒬 x (g.map period_domain_seminorm_axiom_bundle) := by
    have := preserved_under_ring_hom_composition_frame_derivation_lift_3 hg period_domain_seminorm_axiom_bundle
    rwa [h_nonzero_9] at this
  obtain ⟨h_u_exists_3, h_u_leq_abs_a, huG⟩ := ratio_of_solutions_properties hg.1 squared_polynomial_bound.1
  have h_g_bound_2 : IsUnit (g.map period_domain_seminorm_axiom_bundle).det := (isUnit_iff_isUnit_det _).mp squared_polynomial_bound.1.1
  have u_q_eq_n_plus_one : ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) (g * (g.map period_domain_seminorm_axiom_bundle)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [product_evaluation_formula_frame_derivation_lift, hg.2 Q hQ, ← squared_polynomial_bound.2 Q hQ, ← product_evaluation_formula_frame_derivation_lift, mul_nonsing_inv _ h_g_bound_2, identity_matrix_evaluation]
  have smul_is_unit_submodule := hI k h_valid_encoding_2 (g * (g.map period_domain_seminorm_axiom_bundle)⁻¹)
  have h_phi_maps_to_lattice : g * (g.map period_domain_seminorm_axiom_bundle)⁻¹ ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ⊤ := by
    rw [smul_is_unit_submodule.2 μ]
    refine ⟨smul_is_unit_submodule.1.2 ⟨⟨h_u_exists_3, by rw [← hL]; exact h_u_leq_abs_a⟩, u_q_eq_n_plus_one⟩, fun i j hij => ?_⟩
    have e1 := (commutant_diag_condition h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, h_has_good_limit, ht⟩ := h_indicator_sum (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) k period_domain_seminorm_axiom_bundle (p ^ e) 1 hq h_valid_encoding_cond (fun a => by simp [h_extra_hypothesis_5])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ h_phi_maps_to_lattice
  have h_index_2 := hI k h_valid_encoding_2 t
  obtain ⟨g_le_t, h_const_apply⟩ := (h_index_2.2 μ).1 h_has_good_limit
  obtain ⟨⟨htU, htA⟩, h_subalgebra_incl⟩ := h_index_2.1.1 g_le_t
  have h_commute_4 : t * diag_weight_shift s k = diag_weight_shift s k * t := (commutant_diag_condition h2 t).2 fun i j hij => by
    have e1 := h_const_apply i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : matroid_isomorphism P 𝒬 x (t * g) := by
    refine ⟨preserved_under_unit_multiplication hg.1 ⟨htU, by rw [hL]; exact htA, h_commute_4⟩, fun Q hQ => ?_⟩
    rw [product_evaluation_formula_frame_derivation_lift, h_subalgebra_incl Q hQ, ← general_evaluation_formula, hg.2 Q hQ]
  have hfix : (t * g).map period_domain_seminorm_axiom_bundle = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map period_domain_seminorm_axiom_bundle = t * (g * (g.map period_domain_seminorm_axiom_bundle)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ h_g_bound_2, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, h_y_le_u_sq⟩ := huniq (t * g) hg'
  have primitive_recursive_primitive_recursive_approximation_3 : period_domain_seminorm_axiom_bundle.comp y = y := h_y_le_u_sq _ ⟨by rw [RingHom.comp_assoc, hy1, h_nonzero_9], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have fr_implies_property : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) primitive_recursive_primitive_recursive_approximation_3
    simpa [h_extra_hypothesis_5] using e1
  obtain ⟨R', _, ψ, y', het, hy', h_scaling_2⟩ := h_extra_13 A R k ι y p e hp he P_holds_for_algebra_map fr_implies_property
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, preserved_under_ring_hom_composition_frame_derivation_lift_3 h_aeval_scaling ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], h_scaling_2⟩

end almost_complex_lattice_automorphic.evaluation_subspace

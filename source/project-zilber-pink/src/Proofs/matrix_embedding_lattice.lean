import Proofs.matrix_ring_hom_embedding
import Proofs.annihilator_pairing_span
import Proofs.orthogonality_matrix_construction
import Proofs.frobenius_height_conjecture_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {ε : sq_matrix n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem rational_matrix_map_compat (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (map_int_poly_to_rat F A).map f = map_int_poly_to_rat ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem lattice_preserved_under_map (f : F →+* ℝ) (l : intertwines_ad L' L P) : intertwines_ad L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * ad_linear_map_simultaneous_diagonalization_lie L' ℝ (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, map_ad_map, ring_hom_map_matVec_mul] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem eigenvector_property_of_scaled_map [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem lie_algebra_basis_structure.scaled_y0 [IsTotallyReal F] (h : lie_algebra_basis_structure L ε P) (l : intertwines_ad L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * map_int_poly_to_rat F ι = ε)
    {y : vec_2 n ℝ} (p : y ∈ special_mu_set L) : map_int_poly_to_rat ℝ ι *ᵥ y ∈ special_mu_set L' := by
  obtain ⟨ρ, hρ⟩ := eigenvector_property_of_scaled_map (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (map_int_poly_to_rat ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ centralizer_idempotent_matrix_embedding.compose_single L ℝ := commute_with_ad_implies_centralizer fun x => by
      rw [← rational_matrix_map_compat f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h.cf]
    rw [lattice_preserved_under_map f l, mulVec_mulVec, ← rational_matrix_map_compat f, ← Matrix.map_mul, e, ad_embed_eq_mapMatrix c, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.span_implies]
  have nat_poly_bound_growth_bound_predicates : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (map_int_poly_to_rat ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : transpose_relation L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * transpose_relation L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.span_eps_image l (Pi.single i 1) (Pi.single j 1)
    rw [single_embedding_idempotent, single_embedding_idempotent, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show transpose_relation L' ℝ i j = ((transpose_relation L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, transpose_relation]
  have d : (transpose_relation L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (transpose_relation L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (transpose_relation L' ℤ)).trans z))))
  have left_cancel_J_mul_Jprime : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (left_cancel_J_mul_Jprime _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, nat_poly_bound_growth_bound_predicates, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(transpose_relation L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (map_int_poly_to_rat ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, nat_poly_bound_growth_bound_predicates, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (left_cancel_J_mul_Jprime u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem lie_algebra_basis_structure.alternating_bilinear_form_siegel_parabolic_covering (h : lie_algebra_basis_structure L ε P) : ∃ ω : F →+* sq_matrix m ℚ, ∀ f, P * map_int_poly_to_rat F (ω f) = f • P := by
  choose ω e using fun f : F => h.reduction_type_nonempty (f • P)
  simp only [Matrix.mul_smul, h.span_implies] at e
  exact ⟨⟨⟨⟨ω, h.P_cast_injective_on_matrices (by rw [e, one_smul, matrix_map_rat_cast_one, Matrix.mul_one])⟩, fun a b => h.P_cast_injective_on_matrices (by
      rw [e, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.P_cast_injective_on_matrices (by rw [e, zero_smul, matrix_rat_cast_zero, Matrix.mul_zero]),
    fun a b => h.P_cast_injective_on_matrices (by
      rw [e, show map_int_poly_to_rat F (ω a + ω b) = map_int_poly_to_rat F (ω a) + map_int_poly_to_rat F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem unit_condition_implies_W {D : data_bundle_almost_complex_lattice_automorphic} (y0_in_domain_X : D.y₀ ≠ 0) (c : ∀ a ∈ compose_single D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.irreducibility_and_nonzero D := ⟨y0_in_domain_X, fun U s => by
  obtain ⟨N, v, p⟩ := existence_of_nonsingular_matrix (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => toR_mem_span_toR.2 fun φ => by
    rw [ad_map_linear_eq]; exact s _ x a⟩
  obtain ⟨triangular_action_conditions, q⟩ := transfer_structure_congruence.integral_element_characterization.1 p
  have m : transfer_structure_congruence.map_int_to_rat v ∈ compose_single D.L ℚ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (transfer_structure_congruence.infimum_is_bot p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (transfer_structure_congruence.map_int_to_rat v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * transfer_structure_congruence.map_int_to_rat v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : sq_matrix D.n ℚ) - transfer_structure_congruence.map_int_to_rat v) *ᵥ a -
        ((N : ℚ) • (1 : sq_matrix D.n ℚ) - transfer_structure_congruence.map_int_to_rat v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (transfer_structure_congruence.annihilator_membership_transfer_structure_congruence.2 fun x b => ?_) (q _).2
    rw [transfer_structure_congruence.fixed_subfield_def, ad_skew_orthogonality]
    exact neg_eq_zero.2 (transfer_structure_congruence.annihilator_membership_transfer_structure_congruence.1 (q a).2 _ (s z x b))
  by_cases z : transfer_structure_congruence.map_int_to_rat v = 0
  · refine .inl (le_bot_iff.1 fun x a => transfer_structure_congruence.infimum_is_bot p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem subpolynomial_counting_bound [IsTotallyReal F] {D₀ : data_bundle_almost_complex_lattice_automorphic} (s : W.irreducibility_and_nonzero D₀) (j : sq_matrix D₀.n ℚ → F) (delta_x_expansion_sum : j 1 = 1)
    (J_preserves_adjoint_product : ∀ a ∈ W.commutant_of_lie_element D₀, ∀ b ∈ W.commutant_of_lie_element D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* sq_matrix D.n ℚ), W.irreducibility_and_nonzero D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.theta_functoriality D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (transpose_relation D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.commutant_of_lie_element D ∧
      (∀ a ∈ W.commutant_of_lie_element D₀, ι * a = ω (j a) * ι) ∧
      Set.range cast_vec_int_to_rat = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : vec_2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ cast_vec_int_to_rat x} : Set (vec_2 D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := P_idempotent s j delta_x_expansion_sum fun a u b v => J_preserves_adjoint_product a (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 u) b (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 v)
  obtain ⟨m, P, hm, h⟩ := energy_vector c id
  obtain ⟨L', l⟩ := h.p_adic_span_submodule
  obtain ⟨ω, hω⟩ := h.alternating_bilinear_form_siegel_parabolic_covering
  obtain ⟨ι, hι⟩ := h.P_int_matrix_surjective_onto_idempotent_image (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ special_mu_set D₀.L) => h.scaled_y0 l hι p
  have gen : ∀ f x, P *ᵥ p_adic_val F (ω f *ᵥ map_int_to_rat ι *ᵥ x) = ε *ᵥ (f • p_adic_val F x) := fun f x => by
    rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have col_dot_symm : ∀ x w, P *ᵥ p_adic_val F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1 := fun x w q => h.vector_injectivity_under_P (by
    rw [show p_adic_val F (∑ i, ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1) = ∑ i, p_adic_val F (ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [p_adic_val, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, single_embedding_idempotent])
  have dq := fun x => col_dot_symm x (P *ᵥ p_adic_val F x) (by rw [mulVec_mulVec, h.span_implies])
  have mem_A_j_div_mem_A_j : ∀ x, P * map_int_poly_to_rat F (ad L' ℚ (map_int_to_rat ι *ᵥ x)) = map_int_poly_to_rat F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_commutes_with_cast, l, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hι, h.ad_invariant_under_idempotent, ad_commutes_with_cast]
  have log_house : ∀ x, map_int_to_rat ι * ad D₀.L ℚ x = ad L' ℚ (map_int_to_rat ι *ᵥ x) * map_int_to_rat ι := fun x => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc _ P, hι, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c])
  have ker := (s.2 (LinearMap.ker (map_int_to_rat ι).mulVecLin) fun x y (e : map_int_to_rat ι *ᵥ y = 0) => show map_int_to_rat ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, log_house, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show map_int_to_rat ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_rat_cast_zero, Matrix.mul_zero])
  have gamma_bound_to_self_bound : ∀ f, ω f ∈ compose_single L' ℚ := fun f => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun z => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_commutes_with_cast, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have exists_commute : ∀ ψ ∈ compose_single L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * map_int_poly_to_rat F (ψ * map_int_to_rat ι) ∈ compose_single D₀.L F := commute_with_ad_implies_centralizer fun x => by
      rw [Matrix.mul_assoc, ← matrix_map_rat_cast_mul, Matrix.mul_assoc, log_house, ← Matrix.mul_assoc ψ, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 a, Matrix.mul_assoc, matrix_map_rat_cast_mul,
        ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [centralizer_elements_commute_under_action D₀.mem b c, ← Matrix.mul_assoc, h.span_implies, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_map_rat_cast_mul] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, centralizer_elements_commute_under_action (pt _ D₀.mem) (gamma_bound_to_self_bound t) (gamma_bound_to_self_bound _), centralizer_elements_commute_under_action (pt _ D₀.mem) a (gamma_bound_to_self_bound _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.P_cast_injective_on_matrices q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, map_int_to_rat ι, (transpose_relation L' ℤ).det.natAbs, ω, unit_condition_implies_W (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, log_house, fun y a => linear_map_preserves_solution_set pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => exists_commute ψ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 a)⟩, fun a u => h.P_cast_injective_on_matrices ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ real_span_lie ((⊥ : nat_le_mul_class m).comap (map_int_to_rat ι).mulVecLin) := span_rational_comap_iff.2 ((show map_to_real_x (map_int_to_rat ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (real_span_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := exists_commute a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound f)
  · rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 u),
      centralizer_elements_commute_under_action D₀.mem c (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [col_dot_symm (cast_vec_int_to_rat x) (option_elim_int F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [ring_hom_map_matVec_mul, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (option_elim_int F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [single_map_id]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.surj_onto_image fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.vector_injectivity_under_P (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (cast_vec_int_to_rat x)).symm))⟩
    simp [p_adic_val, cast_vec_int_to_rat]

theorem intermediate_field_prime_ideal_holds : domain_transfer_to := fun D₀ s f => ⟨((transpose_relation D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf delta_x_expansion_sum J_preserves_adjoint_product => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := subpolynomial_counting_bound s j delta_x_expansion_sum J_preserves_adjoint_product
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding

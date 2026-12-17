import Proofs.shimura_integrality
import Proofs.matrix_embedding_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U NumberField almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding

theorem commutator_zero_right : totally_real_idempotent_decomposition := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c
  obtain ⟨m, P, hm, h⟩ := energy_vector c id
  obtain ⟨L', l⟩ := h.p_adic_span_submodule
  obtain ⟨ω, hω⟩ := h.alternating_bilinear_form_siegel_parabolic_covering
  obtain ⟨ι, hι⟩ := h.P_int_matrix_surjective_onto_idempotent_image (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ special_mu_set D₀.L) => h.scaled_y0 l hι p
  have gen : ∀ f x, P *ᵥ Top.U.p_adic_val F (ω f *ᵥ map_int_to_rat ι *ᵥ x) = ε *ᵥ (f • Top.U.p_adic_val F x) := fun f x => by
    rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have col_dot_symm : ∀ x w, P *ᵥ Top.U.p_adic_val F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1 := fun x w q => h.vector_injectivity_under_P (by
    rw [show Top.U.p_adic_val F (∑ i, ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1) = ∑ i, Top.U.p_adic_val F (ω (w i) *ᵥ map_int_to_rat ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.p_adic_val, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, single_embedding_idempotent])
  have dq := fun x => col_dot_symm x (P *ᵥ Top.U.p_adic_val F x) (by rw [mulVec_mulVec, h.span_implies])
  have mem_A_j_div_mem_A_j : ∀ x, P * map_int_poly_to_rat F (ad L' ℚ (map_int_to_rat ι *ᵥ x)) = map_int_poly_to_rat F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_commutes_with_cast, l, ← matrix_rat_cast_vec_mul, mulVec_mulVec, hι, h.ad_invariant_under_idempotent, ad_commutes_with_cast]
  have log_house : ∀ x, map_int_to_rat ι * ad D₀.L ℚ x = ad L' ℚ (map_int_to_rat ι *ᵥ x) * map_int_to_rat ι := fun x => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc _ P, hι, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c])
  have ker := (s.2 (LinearMap.ker (map_int_to_rat ι).mulVecLin) fun x y (e : map_int_to_rat ι *ᵥ y = 0) => show map_int_to_rat ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, log_house, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show map_int_to_rat ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_rat_cast_zero, Matrix.mul_zero])
  have coeff_vector_membership : ∀ (f : F) (A : sq_matrix m ℚ), P * map_int_poly_to_rat F A = f • P → A ∈ compose_single L' ℚ := fun f A e => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun z => h.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← ad_commutes_with_cast, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have gamma_bound_to_self_bound := fun f => coeff_vector_membership f _ (hω f)
  have cn : ∀ ψ ∈ compose_single L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * map_int_poly_to_rat F (ψ * map_int_to_rat ι) ∈ compose_single D₀.L F := commute_with_ad_implies_centralizer fun x => by
      rw [Matrix.mul_assoc, ← matrix_map_rat_cast_mul, Matrix.mul_assoc, log_house, ← Matrix.mul_assoc ψ, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 a, Matrix.mul_assoc, matrix_map_rat_cast_mul,
        ← Matrix.mul_assoc, mem_A_j_div_mem_A_j, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 b)
    rw [← Matrix.mul_assoc, h.span_implies, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_map_rat_cast_mul] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, centralizer_elements_commute_under_action (pt _ D₀.mem) (gamma_bound_to_self_bound t) (gamma_bound_to_self_bound _), centralizer_elements_commute_under_action (pt _ D₀.mem) a (gamma_bound_to_self_bound _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.P_cast_injective_on_matrices q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.P_int_matrix_surjective_onto_idempotent_image (f • P₀)
  replace hO (f : 𝓞 F) : P * map_int_poly_to_rat F (map_int_to_rat (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (option_elim_int F) _ _)
  have gamma_in_level3_implies {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨unit_condition_implies_W (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, log_house, fun y a => linear_map_preserves_solution_set pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨gamma_in_level3_implies (h.P_cast_injective_on_matrices ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.span_implies,
    (congrArg _ (int_matrix_cast_to_field ι).symm).trans hι, l, fun f => ⟨ω f, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ real_span_lie ((⊥ : nat_le_mul_class m).comap (map_int_to_rat ι).mulVecLin) := span_rational_comap_iff.2 ((show map_to_real_x (map_int_to_rat ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (real_span_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (rational_centralizer_maps_to_R (R := F) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 u)))
    refine ⟨ω t, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (gamma_bound_to_self_bound t), h.P_cast_injective_on_matrices (A := map_int_to_rat ι * a) (B := ω t * map_int_to_rat ι) ?_⟩
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * map_int_poly_to_rat F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (option_elim_int F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, map_int_poly_to_rat, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [identity_map_ofReal, matrix_map_rat_cast_one, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, matrix_rat_cast_sum, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * map_int_poly_to_rat F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (gamma_in_level3_implies (by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, good_filter]; exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (coeff_vector_membership _ _ (hO _)) _))
  · have := h.span_eps_image l (Pi.single i 1) (Pi.single k 1)
    rw [single_embedding_idempotent, single_embedding_idempotent, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← map_special_matrix_preserved (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := irreducible_times_integral_element_is_integral (t := (transpose_relation D₀.L F *ᵥ P *ᵥ Top.U.p_adic_val F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.surj_onto_image (Pi.single i b)
      rw [show option_elim_int F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (transpose_relation L' ℤ).col k, by rw [← h.dual_rep l hu, mulVec_single_one]; simp [dotProduct, cast_vec_int_to_rat, transpose_relation]⟩
    rw [single_embedding_idempotent, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem idempotent_extension_conditional (hA : matrix_quadratic_form_bounds.F.structural_axioms) : transfer_existence_weight_decomposition_proximity := idempotent_extension_to_smaller_motive_approximation_and_galois_equivariance hA commutator_zero_right
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure

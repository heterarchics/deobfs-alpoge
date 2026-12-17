module
public import Proofs.derivation_aeval_vanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem hensel_implicit_root {G : (witt_vector_length_two p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (restrict_witt_vector_polynomial G) = 0)
    (h1 : aevalAeval x y (derivative (restrict_witt_vector_polynomial G)) ≠ 0) :
    ∃ z : witt_vector_length_two p K, witt_coeff_zero_ring_hom z = y ∧ (map_poly_along_ring_hom (algebraMap k K) G).evalEval (trunc_mk_coeff1 x) z = 0 := by
  have hg : aevalAeval x y (derivative (restrict_witt_vector_polynomial G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨truncated_witt_vector_mk y (-aevalAeval x y (flatten_bivariate_poly G) / aevalAeval x y (derivative (restrict_witt_vector_polynomial G)) ^ p),
    ghostComponent0_of_mk _ _, trunc_inj ?_ ?_⟩
  · rw [evalAeval_commutes_with_flatten, ghostComponent0_of_trunc_mk_coeff1, ghostComponent0_of_mk, h0, map_zero]
  · rw [eval_eval_char_p_decomposition, ghostComponent0_of_mk, ghostComponent1_of_mk, ghostComponent1_zero, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem hensel_complete_discrete_valuation {G : (witt_vector_length_two p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (restrict_witt_vector_polynomial G) = 0)
    (h1 : aevalAeval x y (derivative (restrict_witt_vector_polynomial G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (witt_vector_length_two p k) A) (M : perfect_ring_data p k K A) (z : A),
      M.pair_def = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, norm_nonneg_z, hz⟩ := hensel_implicit_root h0 h1
  let I : Ideal (witt_vector_length_two p k)[X][Y] := Ideal.span {G}
  have h_g_in_i : G ∈ I := Ideal.subset_span rfl
  let theta_element : (witt_vector_length_two p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom witt_coeff_zero_ring_hom))
  have h_theta_aeval : ∀ Q, theta_element Q = aevalAeval x y (restrict_witt_vector_polynomial Q) := fun _ => rfl
  let projection_existence : (witt_vector_length_two p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I theta_element fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_theta_aeval G, h0, mul_zero]
  let J := RingHom.ker projection_existence
  have : J.IsPrime := RingHom.ker_isPrime projection_existence
  have left_kernel_of_one_minus_eps : ∀ s : J.primeCompl, projection_existence s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := projection_existence)
    fun s => isUnit_iff_ne_zero.mpr (left_kernel_of_one_minus_eps s)
  have h_main_bound_3 : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (restrict_witt_vector_polynomial Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, projection_existence, Ideal.Quotient.lift_mk, h_theta_aeval]
  let f : (witt_vector_length_two p k)[X][Y] →ₐ[witt_vector_length_two p k] A :=
    (IsScalarTower.toAlgHom (witt_vector_length_two p k) ((witt_vector_length_two p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have lin_indep : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (witt_vector_length_two p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr h_g_in_i, map_zero]
  let term_cociko : (witt_vector_length_two p k)[X][Y] →+* witt_vector_length_two p K :=
    (evalEvalRingHom (trunc_mk_coeff1 x) z).comp (mapRingHom (mapRingHom (map_data (algebraMap k K))))
  have aeval_commutes_phi : ∀ Q, term_cociko Q = (map_poly_along_ring_hom (algebraMap k K) Q).evalEval (trunc_mk_coeff1 x) z := fun _ => rfl
  let group_obj_to_over_morphism : (witt_vector_length_two p k)[X][Y] ⧸ I →+* witt_vector_length_two p K := Ideal.Quotient.lift I term_cociko fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, aeval_commutes_phi G, hz, mul_zero]
  have hc0 : ∀ a, witt_coeff_zero_ring_hom (group_obj_to_over_morphism a) = projection_existence a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [group_obj_to_over_morphism, projection_existence, Ideal.Quotient.lift_mk, aeval_commutes_phi, h_theta_aeval, evalAeval_commutes_with_flatten, ghostComponent0_of_trunc_mk_coeff1, norm_nonneg_z]
  let hom : A →+* witt_vector_length_two p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := group_obj_to_over_morphism)
    fun s => isUnit_iff_isUnit_coeff0.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (left_kernel_of_one_minus_eps s))
  have halg : ∀ l : witt_vector_length_two p k,
      algebraMap (witt_vector_length_two p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (witt_vector_length_two p k) ((witt_vector_length_two p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      residue_map_coe_eq_residue := fun l => by rw [halg, h_main_bound_3]; simp [restrict_witt_vector_polynomial]
      red_nonzero_is_unit := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (left_kernel_of_one_minus_eps s)
      deriv_vanishes := fun D hD rep_zero_witness => hD.derivation_vanishes_under_generation rep_zero_witness hG
        (by rw [hf, h_main_bound_3, map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨h_degree_bound_35, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (witt_vector_length_two p k)[X][Y] ⧸ I)
          refine ⟨h_degree_bound_35, Qs, ?_, ?_⟩
          · rw [hf, h_main_bound_3, ← h_theta_aeval]
            simpa only [← hQs, projection_existence, Ideal.Quotient.lift_mk] using left_kernel_of_one_minus_eps s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      frobenius_lift_exists := ⟨
        { hom := hom
          witt_coeff_eq_red := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := witt_coeff_zero_ring_hom.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          frobenius_lift := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, group_obj_to_over_morphism, Ideal.Quotient.lift_mk, aeval_commutes_phi]
            simp [map_poly_along_ring_hom] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [lin_indep, h_main_bound_3]
    simp [restrict_witt_vector_polynomial]
  · show red (f X) = y
    rw [lin_indep, h_main_bound_3]
    simp [restrict_witt_vector_polynomial]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

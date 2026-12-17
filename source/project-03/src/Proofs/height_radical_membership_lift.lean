module
public import Proofs.vanishing_lift_ideals
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem valuation_monotone_simultaneous_vanishing_lift {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent b p) :
    main_estimates_and_descent b' p :=
  (bounded_poly_closure_properties_holds σ σ b b' p 0).1 h hp

private theorem rename_preserves_bound_admissible_structure_main_existence {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent b p) :
    main_estimates_and_descent b (rename f p) :=
  (bounded_poly_closure_properties_holds σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem height_bound_one_minus_X_times_q {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : main_estimates_and_descent b q) :
    main_estimates_and_descent (b + 2) (1 - X i * q) := by
  have bounded_height_bound : main_estimates_and_descent (b + 1) (X i * q) := by
    have h := (bounded_poly_closure_properties_holds σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : main_estimates_and_descent (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (bounded_poly_closure_properties_holds σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : main_estimates_and_descent (b + 1) (-(X i * q)) := (bounded_poly_closure_properties_holds σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 bounded_height_bound
  have h := (bounded_poly_closure_properties_holds σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem ring_hom_eval_identity (P : structure_weighted_generators g M) :
    kernel_eval_hom (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) = P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : fraction_ring_of_integral_domain g →+* complex_extension_type g := fraction_ring_lift_to_target g
  have h : aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) F = e (aeval P.eval_map_cyclotomic_quotient_ring_construction F) :=
    (ring_hom_commutes_with_aeval_gaussian_theta_transformations e P.eval_map_cyclotomic_quotient_ring_construction F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem power_transfer_between_sets {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have existence_of_differentiable_determinant_function : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := existence_of_differentiable_determinant_function hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem iterated_factorial_radical_membership {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.witt_polynomial_data_index_type ≤ B) (f : Fin (G s) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hf : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent (G s) (f j))
    (hgen : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.witt_polynomial_data_index_type ℤ) (h_decomp_component : ∀ a, main_estimates_and_descent B (V a))
    (q : MvPolynomial P.witt_polynomial_data_index_type ℤ) (hqb : main_estimates_and_descent B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range V) with left_kernel_of_one_minus_eps
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.witt_polynomial_data_index_type ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) (hG.1 hsB) h2B
  have etale_lifting_3 : B + 2 ≤ G^[2] B := hG.iterate_G_sum_bound 2 B
  have h_q_2 : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.witt_polynomial_data_index_type ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, main_estimates_and_descent (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact rename_preserves_bound_admissible_structure_main_existence _ (valuation_monotone_simultaneous_vanishing_lift h_q_2 (hf j).2)
    · exact rename_preserves_bound_admissible_structure_main_existence _ (valuation_monotone_simultaneous_vanishing_lift (by omega) (h_decomp_component a))
    · exact valuation_monotone_simultaneous_vanishing_lift etale_lifting_3 (height_bound_one_minus_X_times_q _ (rename_preserves_bound_admissible_structure_main_existence _ hqb))
  have hz : ∀ x : P.witt_polynomial_data_index_type ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h_aeval_eq_9 : ∀ p : MvPolynomial P.witt_polynomial_data_index_type ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← h_aeval_eq_9]; exact hcon (Sum.inl (Sum.inl j))
    have h_norm_bound : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← h_aeval_eq_9]; exact hcon (Sum.inl (Sum.inr a))
    have j_squared_eq_neg_one : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (h_norm_bound a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := j_squared_eq_neg_one hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, h_aeval_eq_9, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.witt_polynomial_data_index_type ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard homogeneous_poly_eval_bound_galois_valuation_analytic_structure hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := power_transfer_between_sets J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem main_existence_factorial_radical {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B : ℕ} (hP : problem_structure P s) (hsB : s ≤ B) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (h_bound_91 : ∀ f, main_estimates_and_descent B (W f)) (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    (h_param_power_bound : ∀ E, main_estimates_and_descent B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n))
    (h_linear_le_tower : ∀ k, main_estimates_and_descent B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, uniform_int_mult⟩ := P.uniform_integer_multiplication_in_radical cone_satisfaction_2.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hP.sized
  have hc := weighted_monomial_function.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.witt_polynomial_data_index_type ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have log_height_eq_2 : Fintype.card (Fin g → derivation_rank_kernel_structure g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy) s P.witt_polynomial_data_index_type
    (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) ⟨weighted_monomial_function.1, by simp only [Fintype.card_sum]; omega,
      fun l => weighted_monomial_function.2.2 (Sum.inl l)⟩
  rw [ring_hom_eval_identity] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact iterated_factorial_radical_membership hG hT hsB hI f hf hgen hframe W h_bound_91 (ch k) (h_linear_le_tower k) hN₀ (uniform_int_mult k).1
  · exact iterated_factorial_radical_membership hG hT hsB hI f hf hgen log_height_eq_2 D h_param_power_bound (ch k) (h_linear_le_tower k) hN₀ (uniform_int_mult k).2

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.weighted_homogeneous_vanishing_2
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.gaussian_theta_transformations Fintype
open scoped Nat

variable {g : ℕ}

private theorem mv_poly_height_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem valuation_one_ge_one {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem degree_bound_monomial_product {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    bounded_height_number_field_conditions m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (bounded_poly_closure_properties_holds ι ι 1 1 0 0).2.2.1
  have := ((bounded_poly_closure_properties_holds ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem degree_bound_weighted_homogeneous_component {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : bounded_height_number_field_conditions g P)
    (d : ℕ) : bounded_height_number_field_conditions g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem approx_bound_monotone_degree {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : bounded_dependence_with_constant g y₀ z) : bounded_dependence_with_constant g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, mv_poly_height_mono h hP, hPz⟩

private theorem degree_bound_aeval_2 {G : ℕ → ℕ} (h_intro_var_72 : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, bounded_dependence_with_constant g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_dependence_with_constant (G g) E.y (aeval x P) :=
  (h_intro_var_72 E g Λ).1 x _ hx ⟨P, 1, hP, valuation_one_ge_one g, by simp, by simp⟩

private theorem aeval_in_algebraic_closure_simultaneous_vanishing_lift {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ ring_closure_with_inverse N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem unimodular_vector_power_sum {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (h_deformation : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ h_deformation n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem main_module_decomposition {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : good_basis_data G) (hA : group_hypotheses_conjunction G) {s : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : bounded_sized_family s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, bounded_height_number_field_conditions s (H i)) (h_alg_indep_apply : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (valuation_bound_submodule : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (h_sigma_prop_5 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (h_y_exists_3 : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (h_deformation : ∀ i, Ideal.span (Set.range fun a => algebraMap R (adjoin_inverse_eval K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (adjoin_inverse_eval K (D i)) (span_power (adjoin_inverse_eval K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → span_power (adjoin_inverse_eval K (D i)) y m →ₗ[adjoin_inverse_eval K (D i)] adjoin_inverse_eval K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, bounded_height_number_field_conditions (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ = algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → span_power (adjoin_inverse_eval K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, h_intro_var_72, -⟩, -⟩, -, ⟨-, -, transfer_equiv, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, h_bound_74, hcard, hsz'⟩ := log_height_upper_bound_height_bounds_and_monotonicity
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with h_x_def
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, bounded_dependence_with_constant s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have unique_derivation_implies_homogeneous_irreducibility : ∀ a, bounded_dependence_with_constant s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have h_reduce_poly_id : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have h_bound_116 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.iterate_G_ge_b n s
  have hmono : ∀ γ : Fin m → ι, bounded_dependence_with_constant (G^[22] s) y₀ (finsupp_single_sum y γ) := by
    intro γ
    rw [← it 21]
    exact (h_intro_var_72 E (G^[21] s) ι).1 y _ (fun a => approx_bound_monotone_degree (hs 21) (unique_derivation_implies_homogeneous_irreducibility a))
      ⟨∏ i, X (γ i), 1, mv_poly_height_mono hm (degree_bound_monomial_product γ), valuation_one_ge_one _, by simp,
        by simp [finsupp_single_sum, map_prod]⟩
  have h_card_bound_15 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.two_pow_q_le_C (h_bound_116.trans (hs 21)) hm
  have hfx : ∀ n, E.smooth_nonvanishing_theta_structure (G^[n] s) x := fun n =>
    ⟨h_bound_74.trans (hs n), h_reduce_poly_id.trans (hs n), fun l => approx_bound_monotone_degree (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => finsupp_single_sum y p.1
  have h_gauge_approx_3 : E.smooth_nonvanishing_theta_structure (G^[22] s) v₁ :=
    ⟨h_bound_74.trans (hs 22), by simpa [Fintype.card_prod] using h_card_bound_15, fun p => hmono p.1⟩
  obtain ⟨b₁, h_b1_2, h_bound_93, h_b_one⟩ := transfer_equiv E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) h_gauge_approx_3 h_card_bound_15
  have h_bhnf_iter23 : ∀ i j, bounded_height_number_field_conditions (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact h_b1_2 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have h_gauge_approx : E.smooth_nonvanishing_theta_structure (G^[24] s) v₂ := by
    refine ⟨h_bound_74.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.valuation_mul_mono (up h_card_bound_15 (by norm_num)) le_rfl
    · rw [← it 23]
      exact degree_bound_aeval_2 h_intro_var_72 E x (fun l => approx_bound_monotone_degree (hs 23) (hxs l)) (h_bhnf_iter23 _ _)
  obtain ⟨c, h_nonvanishing_6, h_choice_10, obtain_component_6⟩ :=
    transfer_equiv E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) h_gauge_approx (up h_card_bound_15 (by norm_num))
  have sum_height_bound : ∀ i j, bounded_height_number_field_conditions (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact h_nonvanishing_6 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ ring_closure_with_inverse N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact aeval_in_algebraic_closure_simultaneous_vanishing_lift N x P
  have kernel_vanishes : ∀ j, linear_dependence_transfer_simultaneous_vanishing_lift R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := h_b_one (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [h_choice_10 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with h_eventually_4
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let lattice_splitting_condition : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => lattice_splitting_condition (eT.symm j)
  have h_kernel_vanishing : ∀ j, linear_dependence_transfer_simultaneous_vanishing_lift R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (weighted_homogeneous_component_preserves_relation hw σ h_sigma_prop_5 h_y_exists_3 (kernel_vanishes (eT.symm j).1) (eT.symm j).2.1).fourier_series_smul
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, lattice_splitting_condition] using this
  have h_frobenius_defect_eq : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      weighted_decomposition_sum _ fun a ha => ?_]
    have := weight_bound_by_total_degree hwt ha
    have h2 := Nat.mul_le_mul_left s (sum_height_bound j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_alg_indep_apply i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast valuation_bound_submodule.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → adjoin_inverse_eval K (D i), (∀ b : (Fin m → ι) → adjoin_inverse_eval K (D i),
      ∑ γ, (b γ : K) * finsupp_single_sum y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → adjoin_inverse_eval K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have prod_ne_zero_3 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_alg_indep_apply i (hinj (by rw [h, map_zero]))
    have noetherian_factorization : (N : K) ≠ 0 := by exact_mod_cast valuation_bound_submodule.ne'
    have witt_vector_unit_2 : (algebraMap R K (D i))⁻¹ ∈ adjoin_inverse_eval K (D i) := Algebra.subset_adjoin rfl
    have h_norm_inv_eq_one : (N : K)⁻¹ ∈ adjoin_inverse_eval K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [prod_ne_zero_3]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) witt_vector_unit_2
    have inv_aeval_in_adjoin : (aeval x (H i))⁻¹ ∈ adjoin_inverse_eval K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [prod_ne_zero_3]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) witt_vector_unit_2
    have hle : ∀ z ∈ ring_closure_with_inverse N x, z ∈ adjoin_inverse_eval K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (adjoin_inverse_eval K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact h_norm_inv_eq_one
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (adjoin_inverse_eval K (D i)) r : adjoin_inverse_eval K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact h_bound_93 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := factor_through_power hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ ring_closure_with_inverse N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have complex_sign_to_zmod2 : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, prod_ne_zero_3, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ noetherian_factorization, one_pow, one_mul]
    obtain ⟨z, hz⟩ := obtain_component_6 N valuation_bound_submodule.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [complex_sign_to_zmod2]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have h_b_prime : Ideal.span (Set.range fun l : Set.range t => algebraMap R (adjoin_inverse_eval K (D i)) (w l)) = ⊤ := by
      rw [← h_deformation i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => unimodular_vector_power_sum _ h_b_prime (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let adjoin_map_3 : T → adjoin_inverse_eval K (D i) := fun q =>
      (⟨_, inv_aeval_in_adjoin⟩ : adjoin_inverse_eval K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => adjoin_map_3 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← h_frobenius_defect_eq, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [complex_sign_to_zmod2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (adjoin_map_3 q : K) * algebraMap R K (aeval w (lattice_splitting_condition q γ)) := by
        simp only [hx, lattice_splitting_condition, adjoin_map_3]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact factorization_via_linear_maps hinj (hD0 i) (fun j γ => aeval w (V j γ)) h_kernel_vanishing (hgen i)
  have h_d0_le_iterate : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.valuation_mul_mono (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.iterate_G_sum_bound 26 s; omega
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 h2
  have finrank_eq_card_4 : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h_reduce_poly_id
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.valuation_mul_mono h_d0_le_iterate (hθ.trans (hs 27))
    exact hG.valuation_mul_mono (hG.lift_iterate_monotone (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up finrank_eq_card_4 (by norm_num), up h_d0_le_iterate (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have four_k_eq := (bounded_poly_closure_properties_holds Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((bounded_poly_closure_properties_holds Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (bounded_poly_closure_properties_holds Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 four_k_eq
      (degree_bound_weighted_homogeneous_component (wt := wt) (sum_height_bound (eT.symm j).1 γ) (eT.symm j).2.1)
    refine mv_poly_height_mono ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans h_d0_le_iterate
    exact up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h4 (hG.lift_iterate_monotone (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

import Proofs.derivation_euler_identity

namespace E291425
open MvPolynomial Matrix
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {N : ℕ}

omit [CharZero k] in
theorem homogeneous_injective_system.pull_preserves_coprime (f : homogeneous_injective_system k N) {A B : hermitian_complex_structure k N} (h : IsRelPrime A B) : IsRelPrime (f.pull A) (f.pull B) :=
  relprime_preserved_under_injective_integral_map f.pull.toRingHom f.pull_map_injective f.pull_is_integral h

theorem homogeneous_injective_system.prime_square_divisibility_derivation_conductor_valuation (f : homogeneous_injective_system k N) {ρ Q : hermitian_complex_structure k N} (hρ : Squarefree ρ) (hQ : Prime Q)
    (h : Q ^ 2 ∣ f.pull ρ) : Q ∣ f.to_matrix := by
  by_contra left_kernel_of_one_minus_eps
  obtain ⟨p, hp, prime_lift_2, hQp⟩ := prime_lifts_through_ring_hom f.pull.toRingHom hQ hρ.ne_zero ((dvd_pow_self Q two_ne_zero).trans h)
  obtain ⟨c, hc⟩ := prime_not_divides_own_partial_derivative hp hρ prime_lift_2
  refine hQ.not_unit (f.pull_preserves_coprime (hp.irreducible.isRelPrime_iff_not_dvd.2 hc) hQp ?_)
  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) (hermitian_complex_structure k N) := Matrix.of fun i j => pderiv j (f.F i)
  have h1 : ∀ j, Q ∣ ((fun i => f.pull (pderiv i ρ)) ᵥ* M) j := fun j => by
    obtain ⟨t, ht⟩ := h
    have e : ((fun i => f.pull (pderiv i ρ)) ᵥ* M) j = pderiv j (f.pull ρ) := (f.pderiv_pull ρ j).symm
    rw [e, ht]
    exact ⟨Q * pderiv j t + 2 * t * pderiv j Q, by simp only [sq, Derivation.leibniz, smul_eq_mul]; ring⟩
  have h2 : Q ∣ (((fun i => f.pull (pderiv i ρ)) ᵥ* M) ᵥ* M.adjugate) c := by
    generalize (fun i => f.pull (pderiv i ρ)) ᵥ* M = w at h1
    simp only [vecMul, dotProduct]
    exact Finset.dvd_sum fun j _ => (h1 j).mul_right _
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at h2
  exact (hQ.dvd_or_dvd h2).resolve_left left_kernel_of_one_minus_eps

theorem homogeneous_injective_system.pull_of_squarefree_is_squarefree (f : homogeneous_injective_system k N) {ρ : hermitian_complex_structure k N} (hρ : Squarefree ρ) (h : IsRelPrime (f.pull ρ) f.to_matrix) :
    Squarefree (f.pull ρ) :=
  (squarefree_iff_no_irreducibles ((map_ne_zero_iff _ f.pull_map_injective).2 hρ.ne_zero)).2 fun Q hQ hd =>
    hQ.not_isUnit (h ((dvd_mul_right Q Q).trans hd) (f.prime_square_divisibility_derivation_conductor_valuation hρ hQ.prime (by rwa [sq])))

omit [IsAlgClosed k] [CharZero k] in
theorem common_zero_set_finite {A B : hermitian_complex_structure k 2} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) (h : IsRelPrime A B) (b : Fin 3) :
    {x : Fin 3 → k | x b = 1 ∧ eval x A = 0 ∧ eval x B = 0}.Finite := by
  refine Set.forall_finite_image_eval_iff.1 fun j => ?_
  by_cases hj : b = j
  · exact (Set.finite_singleton 1).subset (by rintro _ ⟨x, hx, rfl⟩; exact hj ▸ hx.1)
  obtain ⟨ρ, U, V, h0, hρ⟩ := elim hA hB h b j hj
  refine (ρ.rootSet_finite k).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Polynomial.mem_rootSet.2 ⟨h0, (hρ k x hx.1).trans ?_⟩
  rw [aeval_eq_eval, hx.2.1, hx.2.2, mul_zero, mul_zero, add_zero]

theorem Over.over_square_divisibility {f : homogeneous_injective_system k 2} {P' P : valuation_ring_structure k 2} (o : Over f P' P) (h : P'.H ∣ f.to_matrix) : P'.H ^ 2 ∣ f.pull P.H := by
  have hβ := f.pull_preserves_homogeneity P.minimal_poly_irreducible.2
  refine prime_divides_all_derivatives_implies_square_v2 P'.minimal_poly_prime o.prime_H_divides_pullback fun c => (P'.aeval_pull_iff hβ.pderiv).1 ?_
  set D := shift_deriv k P'.Φ
  set M : Matrix (Fin 3) (Fin 3) P'.Φ := Matrix.of fun i j => aeval P'.y (pderiv j (f.F i)) with hM
  have det_bound_divisibility : M.det = 0 := by
    rw [← (P'.aeval_pull_iff f.jacobian_is_homogeneous).2 h, homogeneous_injective_system.to_matrix, AlgHom.map_det]; rfl
  obtain ⟨κ, hκ, mul_vec_eq_zero⟩ := exists_mulVec_eq_zero_iff.2 det_bound_divisibility
  have h0 : aeval P'.y (f.pull P.H) = 0 := (P'.aeval_pull_iff hβ).2 o.prime_H_divides_pullback
  set w : Fin 3 → P'.Φ := fun j => aeval P'.y (pderiv j (f.pull P.H)) with hw
  have h_bound_result_4 : w = (fun i => aeval P'.y (f.pull (pderiv i P.H))) ᵥ* M := funext fun j => by
    simp only [hw, f.pderiv_pull, map_sum, map_mul]; rfl
  by_contra hc
  have hB : (Matrix.of ![P'.y, fun j => D (P'.y j), κ]) *ᵥ w = 0 := funext fun i => by
    fin_cases i
    · exact (dotProduct_comm _ _).trans ((euler_identity_homogeneous_polynomial_derivation_conductor_valuation P'.y hβ).trans (by rw [h0, mul_zero]; rfl))
    · exact (dotProduct_comm _ _).trans ((derivation_polynomial_valuation_bound D P'.y _).symm.trans (by rw [h0, map_zero]; rfl))
    · refine (dotProduct_comm _ _).trans ?_
      rw [h_bound_result_4, ← dotProduct_mulVec]
      exact (congrArg _ mul_vec_eq_zero).trans (dotProduct_zero _)
  obtain ⟨v, ratio_le_sum_cross, h_mu_prop_3⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1 ⟨w, fun e => hc (congrFun e c), hB⟩)
  have h1 : v 0 • P'.y + v 1 • (fun j => D (P'.y j)) + v 2 • κ = 0 := funext fun j => by
    simpa [vecMul, dotProduct, Fin.sum_univ_three] using congrFun h_mu_prop_3 j
  have h2 : ∀ i, v 0 * (f.d * f.primrec_fst_of_tuple P'.y i) + v 1 * D (f.primrec_fst_of_tuple P'.y i) = 0 := fun i => by
    have := congrFun (congrArg (M *ᵥ ·) h1) i
    simp only [mulVec_add, mulVec_smul, mul_vec_eq_zero, smul_zero, add_zero, mulVec_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at this
    have e1 : (M *ᵥ P'.y) i = f.d * f.primrec_fst_of_tuple P'.y i := euler_identity_homogeneous_polynomial_derivation_conductor_valuation P'.y (f.hom i)
    have e2 : (M *ᵥ fun j => D (P'.y j)) i = D (f.primrec_fst_of_tuple P'.y i) := (derivation_polynomial_valuation_bound D P'.y _).symm
    rwa [e1, e2] at this
  have hb : o.c * f.primrec_fst_of_tuple P'.y P.b = 1 := by rw [← o.eq, P.one, map_one]
  have hv1 : v 1 = 0 := by
    by_contra hv1
    obtain ⟨i, hi⟩ := P.exists_transcendental_coordinate
    have hD : ∀ j, D (o.c * f.primrec_fst_of_tuple P'.y j) = o.c * D (f.primrec_fst_of_tuple P'.y j) + f.primrec_fst_of_tuple P'.y j * D o.c := fun j => D.leibniz _ _
    have e0 := hD P.b
    rw [hb, D.map_one_eq_zero] at e0
    have : D (o.φ (P.y i)) = 0 := by
      refine mul_left_cancel₀ hv1 ?_
      rw [o.eq, hD]
      linear_combination o.c * h2 i - o.c ^ 2 * f.primrec_fst_of_tuple P'.y i * h2 P.b - v 1 * o.c * f.primrec_fst_of_tuple P'.y i * e0 +
        (o.c * v 0 * f.d * f.primrec_fst_of_tuple P'.y i - v 1 * f.primrec_fst_of_tuple P'.y i * D o.c) * hb
    obtain ⟨t, ht⟩ := (derivation_kernel_is_constants ne_zero_derivation_conductor_valuation _).1 this
    exact transcendental_iff_not_in_k.1 hi t (o.φ.injective (ht.trans (o.φ.commutes t).symm))
  have cons_le_sum_pairs : v 0 = 0 := by
    haveI : CharZero P'.Φ := charZero_of_injective_algebraMap (algebraMap k P'.Φ).injective
    have := h2 P.b
    rw [hv1, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.2 f.d_pos.ne') (right_ne_zero_of_mul_eq_one hb))
  rw [cons_le_sum_pairs, hv1, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at h1
  exact ratio_le_sum_cross (funext fun i => by fin_cases i; exacts [cons_le_sum_pairs, hv1, h1.resolve_right hκ])

theorem bounded_zero_set_existence (g₁ : homogeneous_injective_system k 2) : ∃ u : ℕ, ∀ (g₂ : homogeneous_injective_system k 2) (β : hermitian_complex_structure k 2) (n : ℕ), complex_structure_matrix β →
    g₁.d * g₂.d * g₁.to_matrix.totalDegree < (n + 1) * β.totalDegree →
    ∃ γ : hermitian_complex_structure k 2, complex_structure_matrix γ ∧ ¬ β ∣ γ ∧ ∀ p : Fin 3 → k, eval p γ ≠ 0 → ∃ Z : Finset (Fin 3 → k), Z.card ≤ n * u ∧
      ∀ x : Fin 3 → k, x ≠ 0 → eval x g₁.to_matrix = 0 → (∃ c : k, g₂.primrec_fst_of_tuple (g₁.primrec_fst_of_tuple x) = c • p) →
        ∃ z ∈ Z, ∃ c : k, g₁.primrec_fst_of_tuple x = c • z := by
  classical
  have left_kernel_of_one_minus_eps : complex_structure_matrix g₁.to_matrix := (complex_structure_matrix.is_nonzero_homogeneous_intro g₁.jacobian_is_homogeneous g₁.nonzero_charzero).1
  obtain ⟨U, hU, h_encard_le⟩ := g₁.exists_U_dividing_pull left_kernel_of_one_minus_eps
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → k, eval q (U * X 2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hU.1 (X_ne_zero 2) (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, eval_X] at hq
  have norm_inv_two_rat_le_one : q 2 ≠ 0 := right_ne_zero_of_mul hq
  choose Z morphism_evaluation_at_points hZ' using eval_linear_combination_finite_witness hU (left_ne_zero_of_mul hq)
  refine ⟨U.totalDegree + 1, fun g₂ β n hβ hn => ?_⟩
  set b := β.totalDegree
  set m := g₁.to_matrix.totalDegree * (g₁.d * n + g₁.d * g₂.d * b + 2) + 1 with hm
  obtain ⟨B, hB, hind⟩ := independent_homogeneous_system_v2 hβ m
  let ℓ : Fin 3 → hermitian_complex_structure k 2 := fun i => C (q 2) * X i - C (q i) * X 2
  have hℓ : ∀ i, (ℓ i).IsHomogeneous 1 := fun i => (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  obtain ⟨c, hc, hd⟩ := linear_dependence_homogeneous_v2 left_kernel_of_one_minus_eps (g₁.d * (g₂.d * (m + b) + n))
    (fun p : Fin (n + 1) × Fin (b * m) => g₁.pull (g₂.pull (B p.2) * (ℓ 1 ^ (p.1 : ℕ) * ℓ 0 ^ (n - p.1))))
    (fun p => g₁.pull_preserves_homogeneity ((g₂.pull_preserves_homogeneity (hB _)).mul (by
      have := ((hℓ 1).pow p.1).mul ((hℓ 0).pow (n - p.1))
      rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 p.1.2)] at this))) <| by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
      calc _ = g₁.d * g₂.d * g₁.to_matrix.totalDegree * m + g₁.to_matrix.totalDegree * (g₁.d * n + g₁.d * g₂.d * b + 2) := by ring
        _ < (g₁.d * g₂.d * g₁.to_matrix.totalDegree).succ * m := by rw [Nat.succ_mul]; omega
        _ ≤ _ := by rwa [← mul_assoc]
  set γ : Fin (n + 1) → hermitian_complex_structure k 2 := fun i => ∑ j, c (i, j) • B j with hγ
  have h_house_bound_14 : ∀ i, (γ i).IsHomogeneous (m + b) := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by rw [smul_eq_C_mul]; exact (hB j).C_mul _
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.1 hc
  have hnd : ¬ β ∣ γ i₀ := fun h => hij (congrFun (hind _ h) j₀)
  refine ⟨γ i₀, (complex_structure_matrix.is_nonzero_homogeneous_intro (h_house_bound_14 i₀) fun e => hnd (e ▸ dvd_zero β)).1, hnd, fun p hp => ?_⟩
  obtain ⟨Dir, h_witt_matrix, bounded_integral_power_and_root⟩ := finite_projective_solution_set (fun i => eval p (γ i)) fun e => hp (congrFun e i₀)
  refine ⟨Dir.biUnion fun δ => Z ![δ.1, δ.2, 0], (Finset.card_biUnion_le_card_mul _ _ _ fun δ _ => morphism_evaluation_at_points _).trans
    (Nat.mul_le_mul_right _ h_witt_matrix), fun x hx hxJ ⟨t, ht⟩ => ?_⟩
  set z := g₁.primrec_fst_of_tuple x with hz
  have norm_nonneg_z : z ≠ 0 := g₁.eval_nonzero hx
  have height_of_finite_family_nonneg : t ≠ 0 := fun e => g₂.eval_nonzero norm_nonneg_z (by rw [ht, e, zero_smul])
  have h_homogeneous_in_set : ∀ A, g₁.to_matrix ∣ A → aeval x A = 0 := by
    rintro _ ⟨A, rfl⟩
    rw [map_mul, aeval_eq_eval, hxJ, zero_mul]
  have h_mem_nhds_3 : aeval z U = 0 := (g₁.pull_aeval_commute x U).symm.trans (h_homogeneous_in_set _ h_encard_le)
  have aeval_homogeneous_scaling_independence_valuation : ∀ i, aeval z (ℓ i) = q 2 * z i - q i * z 2 := fun i => by simp [ℓ]
  have has_deriv_at_smul_single : ∀ (δ : k × k) (s : k), (aeval z (ℓ 0), aeval z (ℓ 1)) = s • δ →
      z = (z 2 / q 2) • q + (s / q 2) • ![δ.1, δ.2, 0] := fun δ s h => funext fun i => by
    have e0 : q 2 * z 0 - q 0 * z 2 = s * δ.1 := (aeval_homogeneous_scaling_independence_valuation 0).symm.trans (congrArg Prod.fst h)
    have e1 : q 2 * z 1 - q 1 * z 2 = s * δ.2 := (aeval_homogeneous_scaling_independence_valuation 1).symm.trans (congrArg Prod.snd h)
    fin_cases i <;> simp <;> field_simp
    · linear_combination e0
    · linear_combination e1
  obtain ⟨δ, hδ, s, hs⟩ := bounded_integral_power_and_root (aeval z (ℓ 0), aeval z (ℓ 1)) (fun e => by
      have h1 := has_deriv_at_smul_single 0 0 (by rw [e, zero_smul])
      rw [zero_div, zero_smul, add_zero] at h1
      have h2 : z 2 / q 2 ≠ 0 := fun e => norm_nonneg_z (by rw [h1, e, zero_smul])
      rw [h1, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hU.2] at h_mem_nhds_3
      exact mul_ne_zero (pow_ne_zero _ h2) (left_ne_zero_of_mul hq) h_mem_nhds_3) <| by
    refine mul_left_cancel₀ (pow_ne_zero (m + b) height_of_finite_family_nonneg) ?_
    rw [mul_zero, ← h_homogeneous_in_set _ hd, Finset.mul_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← aeval_eq_eval, ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 (h_house_bound_14 i), ← ht]
    simp only [hγ, map_sum, map_smul, homogeneous_injective_system.pull_aeval_commute, map_mul, map_pow, Finset.sum_mul, smul_mul_assoc, ← hz]
  have h1 := has_deriv_at_smul_single δ s hs
  obtain ⟨y, hy, c', hc'⟩ := hZ' ![δ.1, δ.2, 0] _ _ (by rw [← h1]; exact h_mem_nhds_3)
  exact ⟨y, Finset.mem_biUnion.2 ⟨δ, hδ, hy⟩, c', h1.trans hc'⟩

theorem Over.trans_degree_le_card {g : homogeneous_injective_system k N} {P' P : valuation_ring_structure k N} (o : Over g P' P) (s : surjective_valuation_structure k P.Φ)
    (Z : Finset (Fin (N + 1) → k)) (h : ∀ w, project_x o.φ w = s → ∃ z ∈ Z, w.special_inverse_set P'.y z ∧ eval z g.to_matrix ≠ 0) :
    rank_in_subset o.φ ≤ Z.card := by
  classical
  haveI := field_range_finite_dimensional_derivation_conductor_valuation o.φ
  haveI : CharZero o.φ.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  let Ω := AlgebraicClosure P'.Φ
  let ι : P.Φ →ₐ[k] Ω := (IsScalarTower.toAlgHom k P'.Φ Ω).comp o.φ
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.toRingHom.comp s.val.valuationSubring.subtype)
  have opaque_X_property_from_group_data : ∀ u, s.valuation_bound_by_exp u 0 → ι u ∈ V := fun u hu => hV ⟨u, s.zero_iff_val_le_one.1 hu⟩
  have hk : ∀ c : k, algebraMap k Ω c ∈ V := fun c => ι.commutes c ▸ opaque_X_property_from_group_data _ (s.algebraMap_val_nonneg c)
  have hout : ι s.bool_generator⁻¹ ∉ V := fun hu => by
    have h1 : s.bool_generator ∈ s.val.valuationSubring := s.zero_iff_val_le_one.1 ((s.le_valuation_iff_int s.preimage_of_exp_neg_one_ne_zero).2 (by simp))
    obtain ⟨t, ht⟩ := (hloc.map_nonunit ⟨_, h1⟩ (IsUnit.of_mul_eq_one ⟨_, hu⟩ (Subtype.ext (by
      change ι s.bool_generator * ι s.bool_generator⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ s.preimage_of_exp_neg_one_ne_zero, map_one])))).exists_right_inv
    have h2 := (s.at_valuation s.bool_generator).mul (s.zero_iff_val_le_one.2 t.2)
    rw [show s.bool_generator * t = 1 from congrArg Subtype.val ht, s.le_valuation_iff_int one_ne_zero] at h2
    simp at h2
  have hfix : ∀ (σ : P'.Φ →ₐ[o.φ.fieldRange] Ω) u, σ (o.φ u) = ι u := fun σ u => σ.commutes ⟨_, u, rfl⟩
  have h_sigma_lower_bound_2 : ∀ (σ : P'.Φ →ₐ[o.φ.fieldRange] Ω) (c : k), σ (algebraMap k _ c) = algebraMap k Ω c := fun σ c =>
    (σ.restrictScalars k).commutes c
  have key : ∀ σ : P'.Φ →ₐ[o.φ.fieldRange] Ω, ∃ z ∈ Z, z ≠ 0 ∧ eval z g.to_matrix ≠ 0 ∧ ∀ b, z b ≠ 0 → P'.y b ≠ 0 ∧
      ∀ i, σ (P'.y i / P'.y b) - algebraMap k Ω (z i / z b) ∈ V.nonunits := fun σ => by
    obtain ⟨w, hw⟩ := root_yields_valid_vector (k := k) (V.comap σ.toRingHom) (fun c => by
      change σ _ ∈ V; rw [h_sigma_lower_bound_2]; exact hk c) fun e => hout (by
        rw [← hfix σ]; change o.φ _ ∈ V.comap σ.toRingHom; rw [e]; exact ValuationSubring.mem_top _)
    have hres : s = project_x o.φ w := surjective_valuation_structure.eq_of_le_and_rev_le fun u hu => (valuation_divisibility_equiv o.φ w u 0).1 (by
      rw [mul_zero, ← hw]; change σ _ ∈ V; rw [hfix]; exact opaque_X_property_from_group_data u hu)
    obtain ⟨z, hz, ⟨norm_nonneg_z, c, hc⟩, left_kernel_of_one_minus_eps⟩ := h w hres.symm
    refine ⟨z, hz, norm_nonneg_z, left_kernel_of_one_minus_eps, fun b hb => ?_⟩
    have hnb : ¬ w.valuation_bound_by_exp (c * P'.y b) 1 := fun e => hb (w.algebraMap_val_ge_one_iff_eq_zero.1 (by simpa using e.sub_2 (hc b)))
    have hyb : P'.y b ≠ 0 := fun e => hnb (by simp [e])
    refine ⟨hyb, fun i => ?_⟩
    have hzb : algebraMap k P'.Φ (z b) ≠ 0 := by simpa using hb
    have h1 : w.valuation_bound_by_exp (P'.y i / P'.y b - algebraMap k _ (z i / z b)) 1 := by
      refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (m := 0) (u := c * P'.y b) ?_ (by simpa using hnb)
      have := (hc i).sub_2 ((hc b).smul (z i / z b))
      rw [zero_add]
      convert this using 1
      rw [Algebra.smul_def, map_div₀]
      field_simp
      ring
    rw [← h_sigma_lower_bound_2 σ, ← map_sub, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, or_iff_not_imp_left, ← map_inv₀]
    intro h0 hm
    have h2 := (hw _).1 hm
    rw [w.le_valuation_iff_int (inv_ne_zero h0), surjective_valuation_structure.valuation_inv_eq_neg] at h2
    rw [w.le_valuation_iff_int h0] at h1
    omega
  choose ζ hζ zeta_nonneg neg_vector_bound h_v_zeta_eq_one using key
  rw [rank_in_subset, ← AlgHom.card o.φ.fieldRange P'.Φ Ω, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn ζ (fun σ _ => hζ σ) fun σ _ σ' _ e => ?_
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (zeta_nonneg σ)
  obtain ⟨hyb, h1⟩ := h_v_zeta_eq_one σ b hb
  have h2 := (h_v_zeta_eq_one σ' b (e ▸ hb)).2
  rw [← e] at h2
  letI : Algebra k V := ((algebraMap k Ω).codRestrict V hk).toAlgebra
  let val : V →ₐ[k] Ω := { V.subtype with commutes' := fun _ => rfl }
  let r := Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal V)
  have lift : ∀ τ : P'.Φ →ₐ[o.φ.fieldRange] Ω,
      (∀ i, τ (P'.y i / P'.y b) - algebraMap k Ω (ζ σ i / ζ σ b) ∈ V.nonunits) → ∃ a : Fin (N + 1) → V,
        (∀ i, val (a i) = τ (P'.y i / P'.y b)) ∧ (∀ i, r (a i) = algebraMap k _ (ζ σ i / ζ σ b)) ∧ a b = 1 ∧
        ∃ t : Ω, ∀ i, ι (P.y i) = t * val (g.primrec_fst_of_tuple a i) := fun τ hτ => by
    have hm : ∀ i, τ (P'.y i / P'.y b) ∈ V := fun i => by
      simpa using V.add_mem _ _ (V.nonunits_subset (hτ i)) (hk (ζ σ i / ζ σ b))
    refine ⟨fun i => ⟨_, hm i⟩, fun _ => rfl, fun i => ?_, Subtype.ext (by simp [div_self hyb]),
      τ (o.c * P'.y b ^ g.d), fun i => ?_⟩
    · rw [← r.commutes, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (ValuationSubring.coe_mem_nonunits_iff.1 (hτ i))
    · have e1 : P'.y = P'.y b • fun i => P'.y i / P'.y b := funext fun i => by simp [mul_div_cancel₀ _ hyb]
      have e2 : g.primrec_fst_of_tuple P'.y i = P'.y b ^ g.d * g.primrec_fst_of_tuple (fun i => P'.y i / P'.y b) i := by
        conv_lhs => rw [e1, g.lin_map_smul]
        rfl
      rw [← hfix τ, o.eq, e2, ← mul_assoc, map_mul]
      congr 1
      exact (comp_aeval_apply (fun i => P'.y i / P'.y b) (τ.restrictScalars k) (g.F i)).trans
        (comp_aeval_apply (fun i => (⟨_, hm i⟩ : V)) val (g.F i)).symm
  obtain ⟨a, ha, adjoint_kernel_orthogonality, hab, t, ht⟩ := lift σ h1
  obtain ⟨a', ha', h_remainder_20, hab', t', ht'⟩ := lift σ' h2
  have one := (ht P.b).symm
  have one' := (ht' P.b).symm
  rw [P.one, map_one] at one one'
  have heq : a' = a := g.injectivity_from_proportional_coefficients r a a' (fun i => (h_remainder_20 i).trans (adjoint_kernel_orthogonality i).symm) hab hab' (p := g.primrec_fst_of_tuple a P.b)
    (q := g.primrec_fst_of_tuple a' P.b) (by
      rw [comp_aeval_apply, funext adjoint_kernel_orthogonality]
      refine (aeval_algebraMap_apply _ (fun i => ζ σ i / ζ σ b) g.to_matrix).trans_ne ((map_ne_zero _).2 ?_)
      have e1 : (fun i => ζ σ i / ζ σ b) = (ζ σ b)⁻¹ • ζ σ := funext fun i => by simp [div_eq_inv_mul]
      rw [e1, aeval_smul_homogeneous_valuation_ring_hom_properties_8 g.jacobian_is_homogeneous]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) (neg_vector_bound σ))
    (fun e0 => by rw [e0, map_zero, mul_zero] at one; exact zero_ne_one one) fun i => Subtype.ext <| by
      change val (g.primrec_fst_of_tuple a P.b * g.primrec_fst_of_tuple a' i) = val (g.primrec_fst_of_tuple a' P.b * g.primrec_fst_of_tuple a i)
      rw [map_mul, map_mul]
      have := (ht i).symm.trans (ht' i)
      linear_combination val (g.primrec_fst_of_tuple a' P.b) * val (g.primrec_fst_of_tuple a i) * one - val (g.primrec_fst_of_tuple a P.b) * val (g.primrec_fst_of_tuple a' i) * one' -
        val (g.primrec_fst_of_tuple a P.b) * val (g.primrec_fst_of_tuple a' P.b) * this
  have h3 : ∀ i, σ (P'.y i / P'.y b) = σ' (P'.y i / P'.y b) := fun i => by rw [← ha, ← ha', heq]
  have h4 : ∀ i, σ (P'.y i) = σ' (P'.y i) := fun i => by
    have e1 : P'.y i = P'.y i / P'.y b / (P'.y P'.b / P'.y b) := by rw [P'.one]; field_simp
    rw [e1, map_div₀, map_div₀ σ', h3, h3]
  ext u
  have hu : u ∈ IntermediateField.adjoin k (Set.range P'.y) := P'.gen ▸ IntermediateField.mem_top
  induction hu using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h4 i
  | algebraMap c => rw [h_sigma_lower_bound_2, h_sigma_lower_bound_2]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end E291425

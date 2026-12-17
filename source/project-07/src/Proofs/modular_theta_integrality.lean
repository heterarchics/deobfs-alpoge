module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.modular_valuation_height
public import Proofs.valuation_ramification_sum
public import Proofs.eisenstein_j_invariant_values
public import Proofs.j_invariant_sl2z

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma map_mul_inv_map_eq_one (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma theta_transform_under_sl2 (det_bound : theta_modular_covariance) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    scaled_weierstrass_triple k p a (γ • τ) = scaled_weierstrass_triple k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := det_bound k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (map_mul_inv_map_eq_one p γ).1, Matrix.one_mulVec] at h

private def invertible_matrix_perm_nonzero_vectors {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma j_invariant_involution {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := by
  rcases hc with rfl | rfl
  · have h : special_point_in_upper_half_plane 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ]
    rw [h, j_invariant_vanishes_at_rho]
    simp
  · have h : special_point_in_upper_half_plane 1728 = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane]
    rw [h, equals_1728]
    norm_num

private lemma theta_index_zero_vanishes (p : ℕ) (τ : ℍ) : weierstrass_p_at_lattice_point p 0 τ = 0 := by
  simp [weierstrass_p_at_lattice_point, lattice_point_from_zmod_pair, PeriodPair.weierstrassP_zero]

private lemma element_of_is_integral (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ cyclotomic_subring p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : cyclotomic_subring p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma root_of_monic_integral_poly_is_integral {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma is_integral_modular_transform (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (modular_j_invariant_ratio τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (scaled_weierstrass_triple k p v τ₀) := by
  by_cases boolean_component_weight : v = 0
  · subst boolean_component_weight
    have h : scaled_weierstrass_triple k p 0 τ₀ = 0 := by fin_cases k <;> simp [scaled_weierstrass_triple, theta_index_zero_vanishes]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    power_of_twelve_p k p * scaled_weierstrass_triple k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (F i) β := fun i => h_w_le_lift k p i.1 i.2
  choose β beta_le_a h_beta_prop using hβ
  have dg_deg_bot_eq : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := map_mul_inv_map_eq_one p γ
    refine ⟨invertible_matrix_perm_nonzero_vectors _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, invertible_matrix_perm_nonzero_vectors, Equiv.coe_fn_mk]
    rw [theta_transform_under_sl2 det_bound]
  have hsym := h_q_lt_two_pow (cyclotomic_subring p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, beta_le_a i n⟩) (Fact.out : p.Prime).pos dg_deg_bot_eq (fun _ _ => Submodule.mem_top)
    (fun i τ => (h_beta_prop i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (element_of_is_integral p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have bounded_integral_power_and_root : IsIntegral ℚ (F ⟨v, boolean_component_weight⟩ τ₀) := by
    refine root_of_monic_integral_poly_is_integral (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (power_of_twelve_p k p : ℂ) ≠ 0 := by
    simp [power_of_twelve_p, (Fact.out : p.Prime).ne_zero]
  have h : scaled_weierstrass_triple k p v τ₀ = ((power_of_twelve_p k p : ℚ)⁻¹ : ℚ) • F ⟨v, boolean_component_weight⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact bounded_integral_power_and_root.smul _

private lemma nth_root_preimage_finite {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma cross_difference_theta_factorization {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (left_kernel_of_one_minus_eps : j_invariant_ratio τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    eta_quotient_ratio p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = scaled_weierstrass_triple 1 p a τ ∧ y₂ ^ 2 = scaled_weierstrass_triple 1 p b τ ∧
        eta_quotient_ratio p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = scaled_weierstrass_triple 2 p a τ ∧ y₂ ^ 3 = scaled_weierstrass_triple 2 p b τ ∧
        eta_quotient_ratio p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have delta_def : discriminant_j_invariant τ = (eisenstein_g2_scaled τ ^ 3 - eisenstein_g3_scaled τ ^ 2) / 1728 := rfl
  have hR : eta_quotient_ratio p a b τ = (weierstrass_p_at_lattice_point p a τ - weierstrass_p_at_lattice_point p b τ) ^ 12 / discriminant_j_invariant τ ^ 2 := rfl
  have h1 : scaled_weierstrass_triple 1 p a τ = eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p a τ ^ 2 / discriminant_j_invariant τ := rfl
  have h_coeff_eq_5 : scaled_weierstrass_triple 1 p b τ = eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p b τ ^ 2 / discriminant_j_invariant τ := rfl
  have h2 : scaled_weierstrass_triple 2 p a τ = eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p a τ ^ 3 / discriminant_j_invariant τ := rfl
  have h2' : scaled_weierstrass_triple 2 p b τ = eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p b τ ^ 3 / discriminant_j_invariant τ := rfl
  have hJ' : eisenstein_g2_scaled τ ^ 3 / discriminant_j_invariant τ = c := left_kernel_of_one_minus_eps
  generalize discriminant_j_invariant τ = D at delta_def hR h1 h_coeff_eq_5 h2 h2' hJ'
  generalize eisenstein_g2_scaled τ = C₄ at delta_def h1 h_coeff_eq_5 hJ'
  generalize eisenstein_g3_scaled τ = C₆ at delta_def h2 h2'
  generalize weierstrass_p_at_lattice_point p a τ = xa at hR h1 h2
  generalize weierstrass_p_at_lattice_point p b τ = weighted_assignment_eval at hR h_coeff_eq_5 h2'
  rw [hR, h1, h_coeff_eq_5, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have h_transfer_bound : C₄ = 0 := by simpa [hD] using hJ'
    have h_coord_height_2 : C₆ ^ 2 = -1728 * D := by
      rw [delta_def, h_transfer_bound]
      ring
    have c6_ne_zero : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination h_coord_height_2 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD c6_ne_zero
    right; right
    refine ⟨xa / s, weighted_assignment_eval / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, h_coord_height_2]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have h_coord_height_2 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * delta_def + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have h_transfer_bound : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => h_transfer_bound (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, weighted_assignment_eval / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem finite_algebraic_set_for_special_j_values (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (h_tau : distinct_vectors_ratio_approximation)
    (h_intro_var_14 : sl2_action_polynomial_identity) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), scaled_weierstrass_triple k p a (γ • special_point_in_upper_half_plane c) ∈ S ∧
        eta_quotient_ratio p a b (γ • special_point_in_upper_half_plane c) ∈ S := by
  have hj : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := j_invariant_involution hc
  have radical_mem : IsIntegral ℚ (modular_j_invariant_ratio (special_point_in_upper_half_plane c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (scaled_weierstrass_triple k p v (special_point_in_upper_half_plane c)) :=
    is_integral_modular_transform det_bound h_w_le_lift h_q_lt_two_pow p radical_mem
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    scaled_weierstrass_triple q.1 p q.2 (special_point_in_upper_half_plane c) with hV
  have trans_basis_struct : V.Finite := Set.finite_range _
  have v_continuous_on : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have h_span_membership_2 : ∀ (γ : SL(2, ℤ)) k a, scaled_weierstrass_triple k p a (γ • special_point_in_upper_half_plane c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (theta_transform_under_sl2 det_bound k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((nth_root_preimage_finite trans_basis_struct hn).prod (nth_root_preimage_finite trans_basis_struct hn)).image _
  have d_is_integral : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((v_continuous_on _ hy₁).of_pow hn).sub ((v_continuous_on _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((trans_basis_struct.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (v_continuous_on s hs).isAlgebraic
    · exact (d_is_integral 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (d_is_integral 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (h_span_membership_2 γ k a))), ?_⟩
    have h_analytic_transcendence : j_invariant_ratio (γ • special_point_in_upper_half_plane c) = c := by rw [left_kernel_of_one_minus_eps, j_invariant_sl2z_invariance_valuation_height_bounds_5_2, hj]
    rcases cross_difference_theta_factorization hc h_analytic_transcendence p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact h_span_membership_2 γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact h_span_membership_2 γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact h_span_membership_2 γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact h_span_membership_2 γ 2 b

theorem height_one_spectrum_valuation_existence {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (h_pair : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      valuation_from_height_spectrum ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (h_pair s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have h_geodesic_bound : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E h_geodesic_bound).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, h_witness_exists, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, h_witness_exists.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have effective_transfer_hyp : lies_over_height_one W w := hQl.over.symm
  have he : 0 < ramification_index_of_height_one (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := ramification_index_of_height_one (F := L) W with e_def
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let modular_function_lifted_from_index : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, h_geodesic_bound, modular_function_lifted_from_index.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have nonvanishing_log_representation : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have add_order_eq_n : WithZero.log (W.valuation E (algebraMap L E x)) = -valuation_log_at W (algebraMap L E x) := by
    simp [valuation_log_at]
  rw [nonvanishing_log_representation, add_order_eq_n, valuation_compatibility_algebra_map effective_transfer_hyp x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end valuation_height_bounds_4

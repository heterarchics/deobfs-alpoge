module
public import Proofs.weierstrass_lattice_embedding
public import Proofs.modular_property_conjunction
public import Proofs.j_invariant_conjunction
public import Proofs.symmetric_function_factorization
public import Proofs.q_expansion_conjecture
public import Proofs.qparam_expansion_approximation_2
public import Proofs.cyclotomic_galois_embedding

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace modular_forms_core.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : dual_pair_separation} {X : int_matrix_2x2} {τ : ℍ}

theorem unit_nonzero_weierstrass_lattice_galois (P : dual_pair_separation) : P.u ≠ 0 := fun h => discriminant_nonzero_valuation_height_bounds_5_3 P.τ (by rw [← P.abbrev_polynomial_in_X, h]; simp)

theorem j_invariant_cubed_formula (P : dual_pair_separation) : modular_j_invariant_ratio P.τ = P.c₄ ^ 3 := by
  rw [← conjunction_of_six_results.2.2.2.1, j_invariant_ratio, ← P.abbrev_polynomial_in_X, dual_pair_separation.c₄, div_pow, ← pow_mul]

theorem c4_cubed_minus_c6_squared_eq_1728 (P : dual_pair_separation) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := unit_nonzero_weierstrass_lattice_galois P
  have h := P.abbrev_polynomial_in_X
  rw [discriminant_j_invariant] at h
  rw [dual_pair_separation.c₄, dual_pair_separation.c₆]
  field_simp
  linear_combination -1728 * h

theorem exists_period_pair_from_c4_c6 {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : modular_j_invariant_ratio τ = a ^ 3) :
    ∃ P : dual_pair_separation, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := discriminant_nonzero_valuation_height_bounds_5_3 τ
  rw [← conjunction_of_six_results.2.2.2.1, j_invariant_ratio, div_eq_iff D] at h
  have h' : eisenstein_g3_scaled τ ^ 2 = b ^ 2 * discriminant_j_invariant τ := by
    linear_combination h + discriminant_j_invariant τ * r + 1728 * (show discriminant_j_invariant τ = _ from rfl : discriminant_j_invariant τ =
      (eisenstein_g2_scaled τ ^ 3 - eisenstein_g3_scaled τ ^ 2) / 1728)
  suffices ∃ u, eisenstein_g2_scaled τ = a * u ^ 2 ∧ eisenstein_g3_scaled τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = discriminant_j_invariant τ := by rw [discriminant_j_invariant, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := unit_nonzero_weierstrass_lattice_galois ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have index_three : b ≠ 0 := fun index_three => by simp [a0, index_three] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (eisenstein_g3_scaled τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (eisenstein_g2_scaled τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : eisenstein_g3_scaled τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem galois_action_preserves_period_pair (h : σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio τ) : ∃ P' : dual_pair_separation, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := exists_period_pair_from_c4_c6 (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, c4_cubed_minus_c6_squared_eq_1728, map_ofNat]) (by rw [← h, j_invariant_cubed_formula, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem beta_four_six_power_integer (c : no_nontrivial_self_pairs τ) {β : ℂ} (h_beta : β ≠ 0) (h₂ : β ^ 4 * (period_pair_from_tau τ).g₂ = (period_pair_from_tau τ).g₂)
    (h₃ : β ^ 6 * (period_pair_from_tau τ).g₃ = (period_pair_from_tau τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := period_pair_scaling_existence (period_pair_from_tau τ) h_beta
  obtain ⟨X, h, e⟩ := lattice_scaling_existence_weierstrass_lattice_galois (τ := τ) h_beta fun ω k =>
    (m ω).1 (by rwa [lattice_eq_of_g2_g3 (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [scaled_y0, smul_mulVec] using e ![1, 0]⟩

theorem c4_c6_nonzero (c : no_nontrivial_self_pairs P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := unit_nonzero_weierstrass_lattice_galois P
  constructor <;> intro h
  · have g : (period_pair_from_tau P.τ).g₂ = 0 := by simpa [dual_pair_separation.c₄, eisenstein_g2_scaled, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := beta_four_six_power_integer c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (period_pair_from_tau P.τ).g₃ = 0 := by simpa [dual_pair_separation.c₆, eisenstein_g3_scaled, this] using h
    obtain ⟨k, r⟩ := beta_four_six_power_integer c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem period_pair_extensionality (n₄ : P.c₄ ≠ 0) (h_iterate_le : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := unit_nonzero_weierstrass_lattice_galois P
  have b := unit_nonzero_weierstrass_lattice_galois Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [dual_pair_separation.c₄, dual_pair_separation.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨h_iterate_le, -⟩ := h_iterate_le
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem weighted_by_measure {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem unit_det_matrix_mulvec_nonzero {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem galois_weierstrass_p_relation (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (period_pair_from_tau P'.τ).lattice) ∧ M.g₂ = σ (period_pair_from_tau P.τ).g₂ ∧
    M.g₃ = σ (period_pair_from_tau P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (period_pair_from_tau P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (unit_nonzero_weierstrass_lattice_galois P)
  have b := unit_nonzero_weierstrass_lattice_galois P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := period_pair_scaling_existence (period_pair_from_tau P'.τ) c0
  simp only [dual_pair_separation.c₄, dual_pair_separation.c₆, eisenstein_g2_scaled, eisenstein_g3_scaled, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem equivalence_instance (h : perm_preserves_agreement_sets X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (nonvanishing_coeff : σ Q.c₄ = Q'.c₄)
    (c6_preserved : σ Q.c₆ = Q'.c₆) : ∃ X', perm_preserves_agreement_sets X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → uniform_shift_bound_section_bundle_quotient σ P P' N M → uniform_shift_bound_section_bundle_quotient σ Q Q' N M' →
      subgroup_map N X' * M = M' * subgroup_map N X ∨ subgroup_map N X' * M = -(M' * subgroup_map N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := galois_weierstrass_p_relation p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := galois_weierstrass_p_relation nonvanishing_coeff c6_preserved
  obtain ⟨β, h_beta, hβ⟩ := relation_implies_lattice_scaling h
  obtain ⟨k₁, k₂⟩ := energy_vector (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ h_beta hβ.mem_2
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := lattice_scaling_existence_weierstrass_lattice_galois (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, h_beta])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' height_bound_implications r r' => weighted_by_measure fun a => ?_⟩
  have : Fact (1 < N) := ⟨height_bound_implications⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (lattice_point_from_zmod_pair N a P.τ) (lattice_iff_zero.not.2 a0) (lattice_point_from_zmod_pair N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact lattice_iff_zero.not.2 (unit_det_matrix_mulvec_nonzero r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.point_to_local_hom a).1, (hβ.point_to_local_hom a).2, (hβ'.point_to_local_hom _).1, (hβ'.point_to_local_hom _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : subgroup_map N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact iterate_bound_arithmetic.invariant_separates_vectors N _ _ (k.1.not.1 z) (unit_det_matrix_mulvec_nonzero r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (unit_nonzero_weierstrass_lattice_galois Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem reduction_mod_n_det_one (N : ℕ) (g : SL(2, ℤ)) : (subgroup_map N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem cast_zmod_mul (N : ℕ) (X Y : int_matrix_2x2) : subgroup_map N (X * Y) = subgroup_map N X * subgroup_map N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem eisenstein_series_relation_c4_c6 (P : dual_pair_separation) (N : ℕ) (a : Fin 2 → ZMod N) : scaled_weierstrass_triple 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := unit_nonzero_weierstrass_lattice_galois P
  simp only [scaled_weierstrass_triple, dual_pair_separation.c₄, dual_pair_separation.c₆, dual_pair_separation.x, ← P.abbrev_polynomial_in_X]
  field_simp

theorem w_is_primitive_root (N : ℕ) [NeZero N] : IsPrimitiveRoot (std_add_char_zmod N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [std_add_char_zmod, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (h_iterate_le : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (height_bound_implications : 1 < N) : ∃ M, uniform_shift_bound_section_bundle_quotient σ P P' N M ∧ σ (std_add_char_zmod N) = std_add_char_zmod N ^ M.det.val := by
  have : Fact (1 < N) := ⟨height_bound_implications⟩
  obtain ⟨i, iN, co, block_index_injection⟩ := ((w_is_primitive_root N).isPrimitiveRoot_iff).1 ((w_is_primitive_root N).map_of_injective σ.injective)
  obtain ⟨s, e_image_finset⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (std_add_char_zmod N) = std_add_char_zmod N ^ (s : ZMod N).val := by rw [e_image_finset, ZMod.val_cast_of_lt iN, block_index_injection]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨subgroup_map N g.1 *ᵥ a.1, unit_det_matrix_mulvec_nonzero (by simp [reduction_mod_n_det_one]) a.2⟩
      one_smul a := Subtype.ext (show subgroup_map N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show subgroup_map N (g.1 * h.1) *ᵥ a.1 = subgroup_map N g.1 *ᵥ subgroup_map N h.1 *ᵥ a.1 by
        rw [cast_zmod_mul, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, unit_det_matrix_mulvec_nonzero (by simp) a.2⟩
  have prod_linear_derivation_polynomial : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, prod_linear_derivation_polynomial s, fun a => prod_linear_derivation_polynomial s⁻¹ a⟩
  choose β m ex using fun a : ι => iterate_bound_arithmetic.main_result_74 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := iterate_bound_arithmetic.cyclotomic_embedding_extends (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := iterate_bound_arithmetic.exists_sl2z_realizing_sigma (symmetric_function_factorization_from_q_expansion single_function_q_expansion_conjecture_valuation_height_bounds_5_2)
    conjunction_of_six_results.2.2.2.2.1
    (fun (a : ι) τ => power_of_twelve_p 0 N * scaled_weierstrass_triple 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (iterate_bound_arithmetic.theta_function_sl2z_invariance 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (iterate_bound_arithmetic.secondary_result 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show modular_j_invariant_ratio P'.τ = σ (modular_j_invariant_ratio P.τ) by rw [j_invariant_cubed_formula, j_invariant_cubed_formula, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * subgroup_map N (g⁻¹).1).det = s := by rw [det_mul, reduction_mod_n_det_one]; simp
  refine ⟨!![s.1, 0; 0, 1] * subgroup_map N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * scaled_weierstrass_triple 0 N a P.τ) = _ * scaled_weierstrass_triple 0 N (_ *ᵥ subgroup_map N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [eisenstein_series_relation_c4_c6, eisenstein_series_relation_c4_c6, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [power_of_twelve_p, n₄, h_iterate_le, NeZero.ne N, map_ofNat] using k

theorem eq_of_eq_in_all_zmod {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : frobenius_data_unitary_approximation_setup := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := conjunction_of_six_results.1.1 (σ (modular_j_invariant_ratio P.τ))
  obtain ⟨P', -, k⟩ := galois_action_preserves_period_pair h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := equivalence_instance h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, subgroup_map N X = t • 1 := fun N height_bound_implications => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (c4_c6_nonzero c).1]) (by simp [← h₆, (c4_c6_nonzero c).2]) i₄ i₆ N height_bound_implications
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : subgroup_map N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M height_bound_implications r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => eq_of_eq_in_all_zmod fun N height_bound_implications => ?_⟩
  obtain ⟨t, e⟩ := s N height_bound_implications
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (c4_c6_nonzero c).1 (c4_c6_nonzero c).2 h₄ h₆⟩⟩

theorem relation_trans_composition {Y : int_matrix_2x2} {τ₁ τ₂ τ₃ : ℍ} (hX : perm_preserves_agreement_sets X τ₂ τ₃) (hY : perm_preserves_agreement_sets Y τ₁ τ₂) : perm_preserves_agreement_sets (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem relation_preserves_property_weierstrass_lattice_galois {τ' : ℍ} (c : no_nontrivial_self_pairs τ) (h : perm_preserves_agreement_sets X τ τ') : no_nontrivial_self_pairs τ' := fun Y y => by
  have a : perm_preserves_agreement_sets X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (relation_trans_composition a (relation_trans_composition y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : int_matrix_2x2) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have eval_rename_sum_inr_eq_aeval_map := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : int_matrix_2x2)) (eval_rename_sum_inr_eq_aeval_map 0 0).symm

theorem pair_compatibility_modular_property : pair_compatibility_modular_forms_core := fun σ P Q P' Q' X c h left_comp_is_lie_hom mvPolynomial_eval_ring_hom => by
  obtain ⟨P₁, eval_zero_iff, p₄, p₆⟩ := galois_action_preserves_period_pair left_comp_is_lie_hom
  obtain ⟨Q₁, scaled_x_squared, nonvanishing_coeff, c6_preserved⟩ := galois_action_preserves_period_pair mvPolynomial_eval_ring_hom
  obtain ⟨X', h', k⟩ := equivalence_instance h p₄ p₆ nonvanishing_coeff c6_preserved
  have prime_count_in_interval := c4_c6_nonzero c
  have h_size_bound_5 := c4_c6_nonzero (relation_preserves_property_weierstrass_lattice_galois c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : mat2_zmod_p N, IsUnit M'.det ∧ M.det = M'.det ∧
      (subgroup_map N X' * M = M' * subgroup_map N X ∨ subgroup_map N X' * M = -(M' * subgroup_map N X)) := fun N height_bound_implications => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel prime_count_in_interval.1 prime_count_in_interval.2 p₄ p₆ N height_bound_implications
    obtain ⟨M', r', d'⟩ := rel h_size_bound_5.1 h_size_bound_5.2 nonvanishing_coeff c6_preserved N height_bound_implications
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((w_is_primitive_root N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' height_bound_implications r r'⟩
  refine ⟨X', eval_zero_iff ▸ scaled_x_squared ▸ h', eq_of_eq_in_all_zmod fun N height_bound_implications => ?_, fun pr n Y e => ?_, fun N M M' height_bound_implications r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N height_bound_implications
    have reindex_multiset_element : ∀ Z : int_matrix_2x2, (subgroup_map N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, reindex_multiset_element, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : subgroup_map n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : subgroup_map n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z morphism_evaluation_at_points using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext morphism_evaluation_at_points))
  · obtain rfl := period_pair_extensionality (by simp [← p₄, prime_count_in_interval.1]) (by simp [← p₆, prime_count_in_interval.2]) eval_zero_iff (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := period_pair_extensionality (by simp [← nonvanishing_coeff, h_size_bound_5.1]) (by simp [← c6_preserved, h_size_bound_5.2]) scaled_x_squared (nonvanishing_coeff.symm.trans r'.1) (c6_preserved.symm.trans r'.2.1)
    exact k N M M' height_bound_implications r r'

end modular_forms_core.C

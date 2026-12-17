module
public import Proofs.matrix_almost_commutes
public import Proofs.eisenstein_series_identities
public import Proofs.sl2z_modular_transformation
public import Proofs.sl2z_stabilizer_cardinality

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace modular_forms_core.H
variable {P Q R : dual_pair_separation} {σ ρ : ℂ ≃+* ℂ} {N : ℕ} {M M' : mat2_zmod_p N} {O : ValuationSubring ℂ}

theorem unit_nonzero_weierstrass_lattice_galois (P : dual_pair_separation) : P.u ≠ 0 := fun z => discriminant_nonzero_valuation_height_bounds_5_3 P.τ (by rw [← P.abbrev_polynomial_in_X, z]; simp)
theorem j_invariant_cubed_formula (P : dual_pair_separation) : modular_j_invariant_ratio P.τ = P.c₄ ^ 3 := by
  rw [dual_pair_separation.c₄, div_pow, ← pow_mul, P.abbrev_polynomial_in_X, equals_pi4_E4, equals_pi12_discriminant, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (by simp), modular_j_invariant_ratio]
theorem j_invariant_minus_1728_formula_sl2z_counting_bounds (P : dual_pair_separation) : modular_j_invariant_ratio P.τ - 1728 = P.c₆ ^ 2 := by
  have := discriminant_nonzero_valuation_height_bounds_5_3 P.τ
  rw [j_invariant_cubed_formula, dual_pair_separation.c₄, dual_pair_separation.c₆, div_pow, div_pow, ← pow_mul, ← pow_mul, P.abbrev_polynomial_in_X, div_sub' this]
  congr 1; rw [discriminant_j_invariant]; ring
theorem exists_period_pair_from_c4_c6 (τ : ℍ) : ∃ P : dual_pair_separation, P.τ = τ :=
  (IsAlgClosed.exists_pow_nat_eq (discriminant_j_invariant τ) (n := 6) (by norm_num)).elim fun u h => ⟨⟨τ, u, h⟩, rfl⟩

theorem kernel_eq_image_pi_smul (g : SL(2, ℤ)) (P : dual_pair_separation) : ∃ Q : dual_pair_separation, Q.τ = g • P.τ ∧ ∀ N, 1 < N → uniform_shift_bound_section_bundle_quotient (.refl ℂ) P Q N (subgroup_map N g.1) := by
  have d : (g.1 1 0 : ℂ) * P.τ + g.1 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero g P.τ
  have a : eisenstein_g2_scaled (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 4 * eisenstein_g2_scaled P.τ := by
    have : ModularForm.E₄ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [equals_pi4_E4, equals_pi4_E4, this, mul_left_comm]; simp [denom, zpow_ofNat]
  have b : eisenstein_g3_scaled (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 6 * eisenstein_g3_scaled P.τ := by
    have : ModularForm.E₆ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [equals_pi6_E6, equals_pi6_E6, this, mul_left_comm]; simp [denom, zpow_ofNat]
  refine ⟨⟨g • P.τ, ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 2 * P.u, by
    rw [mul_pow, P.abbrev_polynomial_in_X, discriminant_j_invariant, discriminant_j_invariant, a, b]; ring⟩, rfl, fun N h => ⟨?_, ?_, by simp [reduction_mod_N_preserves_det], fun v _ => ?_⟩⟩
  · simp only [dual_pair_separation.c₄, a, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · simp only [dual_pair_separation.c₆, b, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · have := Fact.mk h
    simp only [dual_pair_separation.x, iterate_bound_arithmetic.weierstrass_p_weight_two_modular_transformation N g, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]

theorem c4_c6_nonzero (h : no_nontrivial_self_pairs P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have a : Nat.card {g : SL(2, ℤ) // g • P.τ = P.τ} ≤ 2 := (Set.ncard_le_ncard (s := {g | g • P.τ = P.τ})
    (t := {1, -1}) fun g k => by
      obtain ⟨n, e⟩ := h g.1 (by have := sl2z_action_maps_tau g P.τ; rwa [k] at this)
      have := g.2
      rw [e, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at this
      rcases this with rfl | rfl
      exacts [.inl (Subtype.ext (by simpa using e)), .inr (Subtype.ext (by simpa using e))]).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rw [stabilizer_cardinality_in_sl2z] at a
  exact ⟨fun z => by simp [j_invariant_cubed_formula, z] at a, fun z => by
    have := j_invariant_minus_1728_formula_sl2z_counting_bounds P
    rw [z, zero_pow two_ne_zero, sub_eq_zero] at this
    simp [this] at a⟩

theorem period_pair_extensionality (h : no_nontrivial_self_pairs P.τ) (e : Q.τ = P.τ) (a : Q.c₄ = P.c₄) (b : Q.c₆ = P.c₆) : Q = P := by
  obtain ⟨c, d⟩ := c4_c6_nonzero h
  have := unit_nonzero_weierstrass_lattice_galois P
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  simp only [dual_pair_separation.c₄, dual_pair_separation.c₆, div_eq_mul_inv] at a b c d
  rw [mul_right_inj' (left_ne_zero_of_mul c), _root_.inv_inj] at a
  rw [mul_right_inj' (left_ne_zero_of_mul d), _root_.inv_inj, pow_succ, a, pow_succ _ 2,
    mul_right_inj' (pow_ne_zero _ this)] at b
  subst b; rfl

theorem unit_det_matrix_mulvec_nonzero (h : IsUnit M.det) {a} (ha : a ≠ 0) : M *ᵥ a ≠ 0 := fun z => ha (by
  rw [← one_mulVec a, ← nonsing_inv_mul _ h, ← mulVec_mulVec, z, mulVec_zero])

theorem isomorphism_composition (h : uniform_shift_bound_section_bundle_quotient σ P Q N M) (k : uniform_shift_bound_section_bundle_quotient ρ Q R N M') : uniform_shift_bound_section_bundle_quotient (σ.trans ρ) P R N (M' * M) :=
  ⟨(congrArg ρ h.1).trans k.1, (congrArg ρ h.2.1).trans k.2.1, det_mul M' M ▸ k.2.2.1.mul h.2.2.1, fun a ha =>
    (congrArg ρ (h.2.2.2 a ha)).trans ((k.2.2.2 _ (unit_det_matrix_mulvec_nonzero h.2.2.1 ha)).trans (by rw [mulVec_mulVec]))⟩

theorem isomorphism_symm (h : uniform_shift_bound_section_bundle_quotient σ P Q N M) : uniform_shift_bound_section_bundle_quotient σ.symm Q P N M⁻¹ :=
  have u := isUnit_nonsing_inv_det _ h.2.2.1
  ⟨σ.symm_apply_eq.2 h.1.symm, σ.symm_apply_eq.2 h.2.1.symm, u, fun a ha => σ.symm_apply_eq.2 (by
    rw [h.2.2.2 _ (unit_det_matrix_mulvec_nonzero u ha), mulVec_mulVec, mul_nonsing_inv _ h.2.2.1, one_mulVec])⟩

theorem sigma_tau_consistency (h : uniform_shift_bound_section_bundle_quotient σ P Q N M) : σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio Q.τ := by rw [j_invariant_cubed_formula, j_invariant_cubed_formula, map_pow, h.1]

theorem x_neg_even (h : 1 < N) (P : dual_pair_separation) (a) : P.x N (-a) = P.x N a := by
  have := Fact.mk h
  have := iterate_bound_arithmetic.weierstrass_p_weight_two_modular_transformation N (-1) a P.τ
  rw [ModularGroup.SL_neg_smul, one_smul] at this
  simp [Matrix.map_neg, neg_mulVec] at this
  rw [dual_pair_separation.x, dual_pair_separation.x, this]

theorem pm (h : ∀ a, a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  have k : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := fun a => by
    by_cases z : a = 0
    exacts [.inl (by simp [z]), h a z]
  by_contra! n
  obtain ⟨a, ha⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.2)
  rw [neg_mulVec] at hb
  rcases k (a + b) with e | e <;> rw [mulVec_add, mulVec_add] at e
  · exact ha (by rwa [(k b).resolve_right hb, add_left_inj] at e)
  · exact hb (by rwa [(k a).resolve_left ha, neg_add, add_right_inj] at e)

theorem matrix_sign_uniqueness (S : separates_points_by_algebra_maps) (n : 1 < N) (h : uniform_shift_bound_section_bundle_quotient σ P Q N M) (k : uniform_shift_bound_section_bundle_quotient σ P Q N M') : M = M' ∨ M = -M' :=
  pm fun a ha => (S ⊤ N Q n trivial trivial _ (unit_det_matrix_mulvec_nonzero h.2.2.1 ha)).2 _ (unit_det_matrix_mulvec_nonzero k.2.2.1 ha) (by
    rw [← h.2.2.2 a ha, ← k.2.2.2 a ha, sub_self]; exact zero_mem _)

theorem prime_order_isomorphism_implies_condition {p : ℕ} [Fact p.Prime] {φ A : mat2_zmod_p p} (S : separates_points_by_algebra_maps) (cm : no_nontrivial_self_pairs P.τ) (h : is_g_invariant_measurable σ P.τ φ)
    (k : uniform_shift_bound_section_bundle_quotient σ P P p A) : almost_commutes_with_matrix φ A := by
  obtain ⟨P₁, P₂, B, c, e1, e2, r, e⟩ := h
  have := unit_nonzero_weierstrass_lattice_galois P
  have := unit_nonzero_weierstrass_lattice_galois P₁
  have : uniform_shift_bound_section_bundle_quotient σ P ⟨P₂.τ, P₂.u * σ (P.u / P₁.u), by
      rw [mul_pow, ← map_pow, div_pow, P.abbrev_polynomial_in_X, P₁.abbrev_polynomial_in_X, e1, div_self (discriminant_nonzero_valuation_height_bounds_5_3 _), map_one, mul_one,
        P₂.abbrev_polynomial_in_X]⟩ p B := by
    simp only [uniform_shift_bound_section_bundle_quotient, dual_pair_separation.c₄, dual_pair_separation.c₆, dual_pair_separation.x, mul_pow, ← div_div, e1] at r ⊢
    refine ⟨?_, ?_, r.2.2.1, fun a ha => ?_⟩
    · rw [← r.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.2.2 a ha, ← map_div₀]; congr 1; field_simp
  rw [period_pair_extensionality cm (by exact e2) (this.1.symm.trans k.1) (this.2.1.symm.trans k.2.1)] at this
  rcases matrix_sign_uniqueness S (Fact.out : p.Prime).one_lt k this with rfl | rfl
  exacts [⟨c, e⟩, ⟨c, by simp [e]⟩]

theorem isomorphism_reduce_mod_pq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {M : mat2_zmod_p (p * q)} (h : uniform_shift_bound_section_bundle_quotient σ P Q _ M) :
    uniform_shift_bound_section_bundle_quotient σ P Q p (M.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p * q) := ⟨(mul_pos hp hq).ne'⟩
  have v : ∀ z : ZMod (p * q), (z * q).val = (ZMod.castHom (dvd_mul_right p q) (ZMod p) z).val * q := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_right]
  have x : ∀ (P : dual_pair_separation) (a : Fin 2 → ZMod (p * q)),
      P.x p (ZMod.castHom (dvd_mul_right p q) (ZMod p) ∘ a) = P.x _ ((q : ZMod (p * q)) • a) := fun P a => by
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    simp only [dual_pair_separation.x, weierstrass_p_at_lattice_point, lattice_point_from_zmod_pair, Pi.smul_apply, smul_eq_mul, mul_comm (q : ZMod (p * q)), v,
      Function.comp_apply]
    congr 2; push_cast; field_simp
  refine ⟨h.1, h.2.1, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.2.2.1.map _, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := (ZMod.castHom_surjective (dvd_mul_right p q)).comp_left a
  rw [show ∀ f : ZMod (p * q) →+* ZMod p, M.map f *ᵥ (f ∘ a) = f ∘ (M *ᵥ a) from fun f =>
    funext fun i => (RingHom.map_mulVec f M a i).symm, x, x, h.2.2.2 _ fun z => ha (funext fun i => ?_), mulVec_smul]
  have := v (a i)
  rw [mul_comm (a i), show q * a i = 0 from congrFun z i] at this
  simpa [hq.ne'] using this

theorem unit_times_nonunit_is_nonunit {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem nonunit_product_factor_sl2z_counting_bounds {a b : ℂ} (h : a * b ∈ O.nonunits) : a ∈ O.nonunits ∨ b ∈ O.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff, map_mul] at h ⊢
  by_contra! n
  exact h.not_ge (one_le_mul n.1 n.2)

theorem root_of_unity_is_one_sl2z_counting_bounds {z : ℂ} {n : ℕ} (hn : (n : ℂ)⁻¹ ∈ O) (n0 : n ≠ 0) (h : z ^ n = 1) (k : z - 1 ∈ O.nonunits) : z = 1 := by
  by_contra e
  have cross_block_apply : z ∈ O := by simpa using add_mem (O.nonunits_subset k) O.one_mem
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 e)
  have := unit_times_nonunit_is_nonunit hn (sum_mem (S := O.nonunits) (t := Finset.range n) (f := fun i => z ^ i - 1) fun i _ =>
    geom_sum_mul z i ▸ unit_times_nonunit_is_nonunit (sum_mem fun _ _ => pow_mem cross_block_apply _) k)
  simp [s, n0, ValuationSubring.mem_nonunits_iff] at this

def isomorphism_nonunit_gap (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (P : dual_pair_separation) (N : ℕ) : Prop :=
  ∀ a, a ≠ 0 → σ (P.x N a) - P.x N a ∈ O.nonunits

theorem T_r_determine_point (S : separates_points_by_algebra_maps) (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) (c : P.c₄ ∈ O) (e : Q.τ = P.τ) (h : uniform_shift_bound_section_bundle_quotient σ P Q N M)
    (i : isomorphism_nonunit_gap O σ P N) : (M ^ 6 = 1 ∨ M ^ 6 = -1) ∧ (Q = P ↔ M = 1 ∨ M = -1) := by
  have := Fact.mk n
  have u := unit_nonzero_weierstrass_lattice_galois P
  have z : (Q.u / P.u) ^ 6 = 1 := by rw [div_pow, Q.abbrev_polynomial_in_X, P.abbrev_polynomial_in_X, e, div_self (discriminant_nonzero_valuation_height_bounds_5_3 _)]
  have cross_block_apply : Q.u / P.u ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le (n := 6) (by norm_num)).1
    (by rw [← map_pow, z, map_one])).le
  have k : ∀ a, a ≠ 0 → P.x N (M *ᵥ a) - Q.u / P.u * P.x N a ∈ O.nonunits := fun a ha => by
    have := unit_nonzero_weierstrass_lattice_galois Q
    convert unit_times_nonunit_is_nonunit cross_block_apply (i a ha) using 1
    rw [h.2.2.2 a ha]; simp only [dual_pair_separation.x, e]; field_simp
  have d : ∀ m, IsUnit (M ^ m).det := fun m => det_pow M m ▸ h.2.2.1.pow m
  have w : ∀ m a, a ≠ 0 → P.x N ((M ^ m) *ᵥ a) - (Q.u / P.u) ^ m * P.x N a ∈ O.nonunits := fun m a ha => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (k _ (unit_det_matrix_mulvec_nonzero (d m) ha)) (unit_times_nonunit_is_nonunit cross_block_apply ih) using 1
      rw [mulVec_mulVec, pow_succ']; ring
  have f : ∀ m, (Q.u / P.u) ^ m = 1 → M ^ m = 1 ∨ M ^ m = -1 := fun m r => pm fun a ha => by
    simpa using (S O N P n o c _ (unit_det_matrix_mulvec_nonzero (d m) ha)).2 a ha (by simpa [r] using w m a ha)
  refine ⟨f 6 z, fun r => by simpa using f 1 (by simp [r, u]), fun r => ?_⟩
  have t : ∀ a, P.x N (M *ᵥ a) = P.x N a := fun a => by rcases r with r | r <;> simp [r, neg_mulVec, x_neg_even n]
  have a0 : (![1, 0] : Fin 2 → ZMod N) ≠ 0 := by simp
  have a1 : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := by simp
  have : Q.u / P.u = 1 := root_of_unity_is_one_sl2z_counting_bounds (n := 6) (by
    convert mul_mem o (natCast_mem O N) using 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; simp) (by norm_num) z ((nonunit_product_factor_sl2z_counting_bounds (b := P.x N ![1, 0] - P.x N ![0, 1]) (by
      convert sub_mem (k _ a1) (k _ a0) using 1
      rw [t, t]; ring)).resolve_right fun m => by simpa using (S O N P n o c _ a0).2 _ a1 m)
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  obtain rfl : v = P.u := (div_eq_one_iff_eq u).1 this
  rfl

end modular_forms_core.H

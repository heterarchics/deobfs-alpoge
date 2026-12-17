import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.continuous_operator_lattice_transfer

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure shimura_data_matrix_quadratic_forms

namespace lattice_quotient_lifting

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem exp_eq_one_implies_even_rational {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem lift_quotient_endomorphism {L : AddSubgroup (pair_of_rational_vectors (Fin g))} (u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), ∀ x, N • x ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) →
      ((y x : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : pair_of_rational_vectors (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : pair_of_rational_vectors (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ L))
  let y : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := integral_lattice_valuation.membership_via_pair_embedding.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (smul_inv_smul_2 N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem lattice_scalar_multiple_in_lattice_scaled (X : shimura_data_matrix_quadratic_forms g k Γ) {x : pair_of_rational_vectors (Fin g)} (hx : integrality_condition_galois_lattice_torsion X.lattice x) : k • x ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) :=
  lattice_membership_via_pairing fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [pairing_antisymm_matrix_quadratic_forms_2, pairing_smul_left_nat, ← pairing_smul_right_nat, hz]
    push_cast
    ring⟩

theorem lattice_closed_under_action (X : shimura_data_matrix_quadratic_forms g k Γ) (σ : Γ) {x x' : pair_of_rational_vectors (Fin g)} (hx : integrality_condition_galois_lattice_torsion X.lattice x)
    (e : X.action σ (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = x') : integrality_condition_galois_lattice_torsion X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (lattice_scalar_multiple_in_lattice_scaled X hx)
  obtain ⟨b, hb, hb'⟩ := X.action_relation_lattice_preservation σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [smul_inv_smul_2 n₀]; exact hc)
  have cancel (v : pair_of_rational_vectors (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact smul_inv_smul_2 m₀ v
  have ha : row_op_closed_property (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [row_op_closed_property, cancel, cancel, e]
  have key := X.action_relation_ex_compatibility n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : cross_term_matrix ((2 * (k * k)) • x) b = 2 * z := by
    rw [pairing_smul_left_nat, ← hz, pairing_smul_right_nat]
    push_cast
    ring
  have h₃ : cross_term_matrix ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * cross_term_matrix x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [pairing_smul_left_nat, pairing_smul_right_rat]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact periodic_function_fourier.exp_int_one z, map_one] at key
  obtain ⟨z', hz'⟩ := exp_eq_one_implies_even_rational key.symm
  exact ⟨z', by linarith⟩

theorem action_preserves_lattice_coset_lattice_quotient_lifting (X : shimura_data_matrix_quadratic_forms g k Γ) {T : pair_of_rational_vectors (with_gamma_self_bound (Fin g)) ≃ₗ[ℚ] pair_of_rational_vectors (with_gamma_self_bound (Fin g))} {l : ℕ}
    (z : isometry_structure X.lattice T l) (σ : Γ) {a : pair_of_rational_vectors (with_gamma_self_bound (Fin g))} (ha : a ∈ growth_condition_transcendence_degree_bounds_6 _) : ∃ a' ∈ growth_condition_transcendence_degree_bounds_6 _, ∀ i,
      X.action σ (proj_comp_distrib i (T a) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = (proj_comp_distrib i (T a') : pair_of_rational_vectors (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := lift_quotient_endomorphism (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ growth_condition_transcendence_degree_bounds_6 _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine lattice_closed_under_action X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (lattice_scalar_multiple_in_lattice_scaled X hx) _
  · rw [T.apply_symm_apply, block_diag_inj_apply_linear_map]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end lattice_quotient_lifting

open lattice_quotient_lifting in
theorem main_result_181 : lattice_quotient_lifting := by
  intro g k Γ X
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := add_subgroup_lattice_condition X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ with_gamma_self_bound (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ : Fin 8 => X.symm_implies
  obtain ⟨W, w, lin⟩ : ∃ W, symmetric_positive_definite_imaginary W ∧ matrix_equivalence_via_linear_map W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := linear_iso_extends_to_continuous z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_map_matrix_factorization block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (replace_form a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (hermitian_structure_exists w) (hermitian_structure_exists block)
  have back : matrix_equivalence_via_linear_map _ W T.symm.toLinearMap := (s'.linear_map_preserves_reduction s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.linear_map_preserves_reduction s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (proj_comp_distrib i ∘ₗ T.toLinearMap) ∘ₗ linear_map_precompose_q q.symm
  let ψ (i : Fin 8) := linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (linear_map_precompose_q q (T.symm a)) = proj_comp_distrib i a :=
    congrArg (proj_comp_distrib i) ((congrArg T (reindex_lattice_inverse_left q.symm _)).trans (T.apply_symm_apply a))
  have build_triple (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ growth_condition_transcendence_degree_bounds_6 _ := by
    simpa only [reindex_lattice_inverse_left] using reindex_maps_lattice_into q (z.low (linear_map_precompose_q q.symm a) o)
  have isometry (a b) : ∑ i, cross_term_matrix (φ i a) (φ i b) = cross_term_matrix a b :=
    ((bilinear_form_sigma_decomp _ _).symm.trans (z.sp _ _)).trans (inner_preserved_under_reindex q.symm a b)
  have reindex : matrix_equivalence_via_linear_map (W.submatrix q q) W (linear_map_precompose_q q.symm) := by simpa using matrix_submatrix_equiv q.symm (W.submatrix q q)
  have down (i) : matrix_equivalence_via_linear_map _ _ (φ i) := composition_preserves_relation_lattice_reindexing_linear_maps reindex (composition_preserves_relation_lattice_reindexing_linear_maps lin (block_diag_inj_is_linear_map_i i))
  have up (i) : matrix_equivalence_via_linear_map _ _ (ψ i) := composition_preserves_relation_lattice_reindexing_linear_maps (composition_preserves_relation_lattice_reindexing_linear_maps (block_diag_inj_is_linear_map (W := fun _ : Fin 8 => X.Ω) i) back) (matrix_submatrix_equiv q W)
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = (φ i a' : pair_of_rational_vectors (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (lift_concat x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := lift_galois_action_to_quotient X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (growth_condition_transcendence_degree_bounds_6 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := action_preserves_lattice_coset_lattice_quotient_lifting X z σ (reindex_maps_lattice_into q.symm o)
      refine ⟨linear_map_precompose_q q a', reindex_maps_lattice_into q m, fun i => (h i).trans ?_⟩
      change _ = ((proj_comp_distrib i (T (linear_map_precompose_q q.symm (linear_map_precompose_q q a'))) : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice)
      rw [show linear_map_precompose_q q.symm (linear_map_precompose_q q a') = a' from reindex_lattice_inverse_left q.symm a']
  have h_inj_cond (σ) (a a' : pair_of_rational_vectors (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : pair_of_rational_vectors (Fin g)) = (l • φ i a' : pair_of_rational_vectors (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (reindex_maps_lattice_into q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.comap_alg_hom (property_preserved_under_submatrix q w) down isometry z.ne (fun a o i => z.up _ (reindex_maps_lattice_into q.symm o) i) σ
    (u := Φ σ) (h_inj_cond σ)
  let Y : shimura_data_matrix_quadratic_forms (8 * g) 1 Γ := ⟨W.submatrix q q, growth_condition_transcendence_degree_bounds_6 _, Φ, property_preserved_under_submatrix q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  obtain ⟨N, rank_bound_height_bound_monomial_system, hN⟩ := continuous_operator_existence X.symm_implies (property_preserved_under_submatrix q w) up (Pi.single i₀ 1)
  obtain ⟨Q, rho_Q_squared_formula, hQ⟩ := continuous_operator_existence (property_preserved_under_submatrix q w) X.symm_implies down d
  have hN' (a) : N (replace_form a) = replace_form (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (replace_form a) = replace_form ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', rank_bound_height_bound_monomial_system.1, fun a o => low _ fun i => by
    rw [build_triple]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : pair_of_rational_vectors (Fin g) ⧸ X.lattice)
      rw [build_triple, build_triple]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', rho_Q_squared_formula.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (reindex_maps_lattice_into q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (reindex_maps_lattice_into q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : pair_of_rational_vectors (Fin (8 * g))) : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : pair_of_rational_vectors (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', sym_eq_inner_product, sym_eq_inner_product, ← isometry]
    simp [build_triple, apply_ite, ite_apply, bilinear_form_agreement_sigma_decomposition_and_lattice]
  · have m := retract _ (reindex_maps_lattice_into q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [build_triple, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • proj_comp_distrib j (T (linear_map_precompose_q q.symm (ψ i₀ a))) = a from e] at m
  · refine embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, build_triple, d₁, -zsmul_eq_mul]

end matrix_quadratic_forms_2.height_approximation_main

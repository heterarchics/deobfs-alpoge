import Proofs.padic_galois_torsion
import Proofs.lattice_inner_product_invariance
import Proofs.lattice_subgroup_factorization

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem continuous_operator_existence (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) {φ : ι → pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)}
    (linear : ∀ i, matrix_equivalence_via_linear_map Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      matrix_intertwining_condition_matrix_quadratic_forms Ω W T.toLinearMap ∧ ∀ a, T (replace_form a) = replace_form (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := exists_continuous_linear_extension (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (hermitian_structure_exists sym_implies) (hermitian_structure_exists hW)
  obtain ⟨M, hM⟩ := (s.linear_map_preserves_reduction t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.linear_map_preserves_reduction t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => affine_transform W (T x) = M *ᵥ affine_transform Ω x) x
    (isClosed_eq (by unfold affine_transform cast_to_complex; fun_prop) (by unfold affine_transform cast_to_complex; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem shimura_data_matrix_quadratic_forms.lattice_transfer_action (X : shimura_data_matrix_quadratic_forms g k Γ) (hW : symmetric_positive_definite_imaginary W) {φ : ι → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
    (linear : ∀ i, matrix_equivalence_via_linear_map W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, cross_term_matrix (φ i a) (φ i b) = cross_term_matrix a b)
    (mvpoly_eq_sum_monomials_from_support : ∀ x : ι → pair_of_rational_vectors (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ growth_condition_transcendence_degree_bounds_6 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ growth_condition_transcendence_degree_bounds_6 _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : shimura_data_matrix_quadratic_forms h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (mvpoly_eq_sum_monomials_from_support x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := lift_galois_action_to_quotient X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.comap_alg_hom hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem two_le_r_implies_property (hr : 2 ≤ r) : existence_of_isogeny_data r := fun K _ e g k X p _ ι nd galois_fixed_matrix_entries cont => by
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
  obtain ⟨Y, hY, fix⟩ := X.lattice_transfer_action (property_preserved_under_submatrix q w) down isometry (fun x => ⟨_, fun i => pi i (lift_concat x)⟩) low z.ne
    fun a o i => z.up _ (reindex_maps_lattice_into q.symm o) i
  obtain ⟨κ, bal⟩ := r_at_least_two_instance hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (galois_fixed_matrix_entries σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, rank_bound_height_bound_monomial_system, hN⟩ := continuous_operator_existence X.symm_implies (property_preserved_under_submatrix q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_ext_weight, hQ'⟩ := continuous_operator_existence X.symm_implies (property_preserved_under_submatrix q w) up d
  obtain ⟨Q, rho_Q_squared_formula, hQ⟩ := continuous_operator_existence (property_preserved_under_submatrix q w) X.symm_implies down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [build_triple, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨property_preserved_under_submatrix q w, ⟨rank_bound_height_bound_monomial_system, h_ext_weight, rho_Q_squared_formula⟩,
    fun x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ integral_lattice_valuation.integral_iff_image_in_lattice.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (reindex_maps_lattice_into q.symm
      (pair_maps_into_lattice m)), eval_pair_to_element m ▸ hQ _⟩, one_ne_zero,
    embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (embedding_dense_range_sigma_decomposition_and_lattice.prodMap embedding_dense_range_sigma_decomposition_and_lattice).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, build_triple, Pi.single_apply, d₁]
  · simp only [hN, sym_eq_inner_product, ← isometry, part]
    simp [Pi.single_apply, bilinear_form_agreement_sigma_decomposition_and_lattice, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', sym_eq_inner_product, ← isometry, part]
    simp [bilinear_form_agreement_sigma_decomposition_and_lattice, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← eval_smul_nat]
    rw [← natCast_zsmul]
    simp

end matrix_quadratic_forms_2

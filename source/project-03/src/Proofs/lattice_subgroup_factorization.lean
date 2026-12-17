import Proofs.lattice_matrix_kernel

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem add_subgroup_lattice_condition {L : AddSubgroup (pair_of_rational_vectors n)} (h : L ≤ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, m • a ∈ L) : ∃ T l, isometry_structure L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, ∑ j, c j • frobenius_complement_map j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_matrix_with_norm_condition m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : pair_of_rational_vectors (with_gamma_self_bound n) →ₗ[ℚ] Fin 4 → pair_of_rational_vectors n := LinearMap.pi fun i => frobenius_complement_map (σ (.inl i))
  let q : pair_of_rational_vectors (with_gamma_self_bound n) →ₗ[ℚ] Fin 4 → pair_of_rational_vectors n := LinearMap.pi fun i => frobenius_complement_map (σ (.inr i))
  have all : ∀ {P : pair_of_rational_vectors n → Prop} {a : pair_of_rational_vectors (with_gamma_self_bound n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (frobenius_complement_map i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have value_group_s : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨piSum_of_families fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, alternating_dot_product a b = coordinate_pairing (p a) (p b) + coordinate_pairing (q a) (q b) := fun a b => by
    rw [bilinear_form_sigma_decomp, ← σ.sum_comp, Fintype.sum_sum_type, coordinate_pairing_expand, coordinate_pairing_expand]
    rfl
  let r := q - matrix_linear_map_galois_lattice_torsion A ∘ₗ p
  let L' : AddSubgroup (pair_of_rational_vectors (with_gamma_self_bound n)) :=
    { carrier := {a | (∀ i, p a i ∈ dual_subgroup L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ dual_subgroup L := fun a p b q => bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice (h p) (h q)
  have low : ∀ a, (∀ i, frobenius_complement_map i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (matrix_preserves_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • frobenius_complement_map i a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n := fun a x =>
    all (P := fun y => m • y ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) (fun i => scalar_mult_preserves_membership_galois_lattice_torsion k (x.1 i)) fun i => scalar_mult_preserves_membership_galois_lattice_torsion k (by
      have := add_mem (le (x.2 i)) (matrix_preserves_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : dual_subgroup_condition (M := ⊥) 1 m L' := ⟨m0, fun a => (matrix_pair_bilinear_form_equiv h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := value_group_s u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => membership_sigma_iff_fiberwise.2 fun i => map_nsmul (frobenius_complement_map i) m a ▸ up a x i, fun g a a' x y => by
      have := membership_sigma_iff_fiberwise.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (frobenius_complement_map i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediate_field_Q_galois_stabilizer_arithmetic) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) }
  obtain ⟨T, t₁, t₂⟩ := st.low_implies_linear_equiv
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (frobenius_complement_map i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrix_linear_map_galois_lattice_torsion A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, matrix_linear_map_apply_galois_lattice_torsion]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrix_linear_map_galois_lattice_torsion A _ i = y (_ - matrix_linear_map_galois_lattice_torsion A _ i)
  rw [map_sub, matrix_linear_map_apply_galois_lattice_torsion, matrix_linear_map_apply_galois_lattice_torsion, map_sum]
  simp only [map_zsmul]
  rfl

theorem evaluation_of_sl2_at_point (h : abelian_module_periodicity_structure A X π) (q : n ≃ with_gamma_self_bound (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → pair_of_rational_vectors n →ₗ[ℚ] _) (l : ℕ)
    (ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] pair_of_rational_vectors (Fin g)), good_data_structure_galois_lattice_torsion X π W φ l ∧ (∀ γ, is_fourier_type A ε γ → liftability_property_galois_lattice_torsion ε π φ γ) ∧ matrix_equivalence_via_linear_map X.Ω W ψ ∧
      matrix_equivalence_via_linear_map W X.Ω χ ∧ (∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := add_subgroup_lattice_condition h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, symmetric_positive_definite_imaginary W ∧ matrix_equivalence_via_linear_map W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := linear_iso_extends_to_continuous z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_map_matrix_factorization (block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ : Fin 8 => X.half_dim_intersection.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (replace_form a) :)⟩
  obtain ⟨P, J, i, s⟩ := hermitian_structure_exists w
  obtain ⟨P', J', i', s'⟩ := hermitian_structure_exists (block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ : Fin 8 => X.half_dim_intersection.sg)
  have li : matrix_equivalence_via_linear_map _ W T.symm.toLinearMap := (s'.linear_2 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.linear_2 s').1 lin z a).symm]
    simp
  have rr : ∀ a, linear_map_precompose_q q.symm (linear_map_precompose_q q a) = a := reindex_lattice_inverse_left q.symm
  let φ (i : Fin 8) := (frobenius_complement_map i ∘ₗ T.toLinearMap) ∘ₗ linear_map_precompose_q q.symm
  have pi : ∀ i a, φ i (linear_map_precompose_q q (T.symm a)) = frobenius_complement_map i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := fun a o => by
    simpa only [reindex_lattice_inverse_left] using reindex_maps_lattice_into q (z.low (linear_map_precompose_q q.symm a) o)
  have up : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (reindex_maps_lattice_into q.symm k) i
  have l1 : matrix_equivalence_via_linear_map (W.submatrix q q) W (linear_map_precompose_q q.symm) := by
    simpa using matrix_submatrix_equiv q.symm (W.submatrix q q)
  have iso : structure_sigma_decomposition_and_lattice (W.submatrix q q) X.Ω φ l := ⟨fun i => composition_preserves_relation_lattice_reindexing_linear_maps l1 (composition_preserves_relation_lattice_reindexing_linear_maps lin (block_diag_inj_is_linear_map_i i)),
    fun a b => ((bilinear_form_sigma_decomp _ _).symm.trans (z.sp _ _)).trans (inner_preserved_under_reindex q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a, (∑ j, d j • φ j) (linear_map_precompose_q q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, block_diag_inj_eq_pi_single, Pi.single_apply, d₁]
  have scaling_factor_existence : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (reindex_maps_lattice_into q.symm o)
  refine ⟨W.submatrix q q, φ, l, linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, property_preserved_under_submatrix q w, iso, fun x => ⟨_, fun i => pi i (piSum_of_families x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    composition_preserves_relation_lattice_reindexing_linear_maps (composition_preserves_relation_lattice_reindexing_linear_maps (block_diag_inj_is_linear_map (W := fun _ : Fin 8 => X.Ω) i₀) li) (matrix_submatrix_equiv q W), ?_, scaling_factor_existence, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ scaling_factor_existence _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ linear_map_precompose_q q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_diag_inj_apply_linear_map]
      rfl
    · have := reindex_maps_lattice_into q (k N U d u (linear_map_precompose_q q.symm a) (by rw [← map_nsmul]; exact reindex_maps_lattice_into q.symm o))
      rwa [map_sub, reindex_lattice_inverse_left] at this
  · obtain ⟨_, _, _, s₁⟩ := hermitian_structure_exists (property_preserved_under_submatrix q w)
    obtain ⟨_, _, _, s₂⟩ := hermitian_structure_exists X.half_dim_intersection.sg
    exact (s₁.linear_2 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.linear_2 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_diag_inj_eq_pi_single]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrix_factorization_kernel_characterization (h : abelian_module_periodicity_structure A X π) {W : Matrix n n ℂ} (w : symmetric_positive_definite_imaginary W) {ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors n}
    {χ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (l₁ : matrix_equivalence_via_linear_map X.Ω W ψ) (l₂ : matrix_equivalence_via_linear_map W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) {U} {t : Fin g → _} {u : _ →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (hu : schematization_data (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, valuation_bound_submodule, q⟩, p⟩ := h.cone_eval_polynomial_analytic
  have o : ⊤ ≤ (u 0).additive_spec_hom_left_component ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (kz_exponential_property.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (standard_etale_charts.brumer_rattaj_main_estimate x).2.2 _ u _ (standard_etale_charts.analytic_family_from_sections hu) (differentiableAt_pi.2 fun i =>
      (hu.gaussians_is_gaussian U' (t' i)).2.differentiableAt ((hu.gaussians_is_gaussian U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := w.lift_equiv_from_images
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have zmod_to_int_lift : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => embedding_dense_range_sigma_decomposition_and_lattice.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (energy_vector (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', ring_automorphism_lifting.K.affine_transform]
    congr 1
  have z0 : ∀ b, j (replace_form b) = 0 ↔ ψ b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := fun b => by
    rw [← p, map_eq_zero_iff _ (map_injective_for_fields A e rfl), k]
  have o' : ⊤ ≤ (u' 0).additive_spec_hom_left_component ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (kz_exponential_property.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (standard_etale_charts.brumer_rattaj_main_estimate hu).2.2 _ u' _ (standard_etale_charts.analytic_family_from_sections x) (differentiableAt_pi.2 fun i =>
      (x.gaussians_is_gaussian U (t i)).2.differentiableAt ((x.gaussians_is_gaussian U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, zmod_to_int_lift, ha, mulVec_mulVec, mul_nonsing_inv _ valuation_bound_submodule.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (approximation_hypotheses_valuation_definitions.is_rat_theta_exponential_symmetry_2 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ valuation_bound_submodule.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := torsion_free_lattice_embedding one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (approximation_hypotheses_valuation_definitions.is_rat_theta_exponential_symmetry_2 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = replace_form (χ b) := P.injective (by rw [hN', ← o, zmod_to_int_lift])
    rw [← hN] at o
    exact (z0 _).2 (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨_, (P'.injective o).trans r⟩)

end lattice_reindexing_linear_maps.galois_lattice_torsion

end

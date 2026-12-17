import Proofs.dual_lattice_height_bounds

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Module
noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace dual_main_existence

variable {n : Type} [Fintype n] [DecidableEq n]

theorem lattice_basis_with_matrix_condition {L : AddSubgroup (pair_of_rational_vectors n)} (h : L ≤ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, m • a ∈ L) : ∃ T l, isometry_structure L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry (with_gamma_self_bound n) ↔ ∀ i : Fin 4, integrality_condition_galois_lattice_torsion L (frobenius_complement_map (i.castAdd 4) (T a)) ∧
        frobenius_complement_map (i.natAdd 4) (T a) - ∑ j, A i j • frobenius_complement_map (j.castAdd 4) (T a) ∈ L := by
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
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrix_linear_map_galois_lattice_torsion A _ i = y (_ - matrix_linear_map_galois_lattice_torsion A _ i)
  rw [map_sub, matrix_linear_map_apply_galois_lattice_torsion, matrix_linear_map_apply_galois_lattice_torsion, map_sum]
  simp only [map_zsmul]
  rfl

end dual_main_existence

theorem dual_instance_proves_dual_main_existence : dual_main_existence := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := dual_main_existence.lattice_basis_with_matrix_condition h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ with_gamma_self_bound (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, symmetric_positive_definite_imaginary W ∧ matrix_equivalence_via_linear_map W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := linear_iso_extends_to_continuous z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_map_matrix_factorization (block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ : Fin 8 => X.half_dim_intersection.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (replace_form a) :)⟩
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
  have la : ∀ b, b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ ↔ linear_map_precompose_q q.symm b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := fun b =>
    ⟨reindex_maps_lattice_into q.symm, fun o => by simpa only [reindex_lattice_inverse_left] using reindex_maps_lattice_into q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, property_preserved_under_submatrix q w, iso, fun x => ⟨_, fun i => pi i (piSum_of_families x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨linear_map_precompose_q q ∘ₗ T.symm.toLinearMap ∘ₗ block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ linear_map_precompose_q q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_diag_inj_apply_linear_map]
    rfl
  · have := reindex_maps_lattice_into q (k N U d u (linear_map_precompose_q q.symm a) (by rw [← map_nsmul]; exact reindex_maps_lattice_into q.symm o))
    rwa [map_sub, reindex_lattice_inverse_left] at this

end bounded_height_framework.gaussian_theta_transformations.Dual

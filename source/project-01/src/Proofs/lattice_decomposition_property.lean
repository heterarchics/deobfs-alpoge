import Proofs.eight_fold_decomposition_transfer
import Proofs.lattice_quotient_lifting

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure shimura_data_matrix_quadratic_forms height_approximation_main height_approximation_main.lattice_quotient_lifting

namespace lattice_coordinate_decomposition

section
open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem lattice_decomposition_with_coordinate_witness {L : AddSubgroup (pair_of_rational_vectors n)} (h : L ≤ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n, m • a ∈ L) : ∃ T l, isometry_structure L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, ∑ j, c j • proj_comp_distrib j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : pair_of_rational_vectors n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_matrix_with_norm_condition m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : pair_of_rational_vectors (with_gamma_self_bound n) →ₗ[ℚ] Fin 4 → pair_of_rational_vectors n := LinearMap.pi fun i => proj_comp_distrib (σ (.inl i))
  let q : pair_of_rational_vectors (with_gamma_self_bound n) →ₗ[ℚ] Fin 4 → pair_of_rational_vectors n := LinearMap.pi fun i => proj_comp_distrib (σ (.inr i))
  have all : ∀ {P : pair_of_rational_vectors n → Prop} {a : pair_of_rational_vectors (with_gamma_self_bound n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (proj_comp_distrib i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have coeff_map_sum : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨lift_concat fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, cross_term_matrix a b = coordinate_pairing (p a) (p b) + coordinate_pairing (q a) (q b) := fun a b => by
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
  have low : ∀ a, (∀ i, proj_comp_distrib i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (matrix_preserves_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • proj_comp_distrib i a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n := fun a x =>
    all (P := fun y => m • y ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) (fun i => scalar_mult_preserves_membership_galois_lattice_torsion k (x.1 i)) fun i => scalar_mult_preserves_membership_galois_lattice_torsion k (by
      have := add_mem (le (x.2 i)) (matrix_preserves_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : dual_subgroup_condition (M := ⊥) 1 m L' := ⟨m0, fun a => (matrix_pair_bilinear_form_equiv h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := coeff_map_sum u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => membership_sigma_iff_fiberwise.2 fun i => map_nsmul (proj_comp_distrib i) m a ▸ up a x i, fun g a a' x y => by
      have := membership_sigma_iff_fiberwise.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (proj_comp_distrib i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : field_structure_def) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) }
  obtain ⟨T, t₁, t₂⟩ := st.integrality_gluing
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (proj_comp_distrib i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrix_linear_map_galois_lattice_torsion A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, matrix_linear_map_apply_galois_lattice_torsion]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, block_diag_inj_eq_pi_single, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, block_diag_inj_eq_pi_single]
      have hx : x ∈ dual_subgroup L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, matrix_linear_map_apply_galois_lattice_torsion] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (scalar_mult_preserves_membership_galois_lattice_torsion k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, block_diag_inj_eq_pi_single]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, block_diag_inj_eq_pi_single, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrix_linear_map_galois_lattice_torsion A _ i = y (_ - matrix_linear_map_galois_lattice_torsion A _ i)
  rw [map_sub, matrix_linear_map_apply_galois_lattice_torsion, matrix_linear_map_apply_galois_lattice_torsion, map_sum]
  simp only [map_zsmul]
  rfl

end

end lattice_coordinate_decomposition

open lattice_coordinate_decomposition in
theorem admits_eight_fold_decomposition_property : admits_eight_fold_decomposition := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := lattice_decomposition_with_coordinate_witness X.le X.ne_zero X.exponent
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
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (proj_comp_distrib i (T (linear_map_precompose_q q.symm a))) = T (linear_map_precompose_q q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, lift_concat, proj_comp_distrib, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, linear_map_precompose_q q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (proj_comp_distrib i (T (linear_map_precompose_q q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, reindex_lattice_inverse_left]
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
  choose N rank_bound_height_bound_monomial_system hN using fun i : Fin 8 => continuous_operator_existence X.symm_implies (property_preserved_under_submatrix q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => continuous_operator_existence (property_preserved_under_submatrix q w) X.symm_implies down (Pi.single i 1)
  obtain ⟨Q, rho_Q_squared_formula, hQ⟩ := continuous_operator_existence (property_preserved_under_submatrix q w) X.symm_implies down d
  have hN' (i a) : N i (replace_form a) = replace_form (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (replace_form a) = replace_form (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (replace_form a) = replace_form ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (rank_bound_height_bound_monomial_system i).1, fun a o => low _ fun j => by
    rw [build_triple]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : pair_of_rational_vectors (Fin g) ⧸ X.lattice)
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
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', sym_eq_inner_product, sym_eq_inner_product, ← isometry]
    simp [build_triple, apply_ite, ite_apply, bilinear_form_agreement_sigma_decomposition_and_lattice]
  · have m := reindex_maps_lattice_into q.symm o
    change linear_map_precompose_q q.symm (linear_map_precompose_q q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show linear_map_precompose_q q.symm (linear_map_precompose_q q _) = _ from reindex_lattice_inverse_left q.symm _] at m)
  · refine embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, build_triple, smul_ite, smul_zero]
    ext <;> simp [replace_form]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, embedding_dense_range_sigma_decomposition_and_lattice.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [replace_form, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end matrix_quadratic_forms_2.field_jacobian_criterion_main

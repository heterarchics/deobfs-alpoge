import Proofs.galois_field_discriminant
import Proofs.effective_degree_bounds
import Proofs.torsion_height_bounds

section

open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem lattice_decomposition_with_integer_combination {L : AddSubgroup (rational_pair_type n)}
    (h : L ≤ integer_lattice_subgroup n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup n, m • a ∈ L) : ∃ T l, reduction_structure_abelian_variety_period_torsor L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ integer_lattice_subgroup _, ∑ j,
        c j • sigma_component_linear_map_gaussian_sum_identities j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_matrix_with_norm_plus_one_equals_m_sq m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : rational_pair_type (eight_copies n) →ₗ[ℚ] Fin 4 → rational_pair_type n :=
    LinearMap.pi fun i => sigma_component_linear_map_gaussian_sum_identities (σ (.inl i))
  let q : rational_pair_type (eight_copies n) →ₗ[ℚ] Fin 4 → rational_pair_type n :=
    LinearMap.pi fun i => sigma_component_linear_map_gaussian_sum_identities (σ (.inr i))
  have all : ∀ {P : rational_pair_type n → Prop} {a : rational_pair_type (eight_copies n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (sigma_component_linear_map_gaussian_sum_identities i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have value_group_s : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨sigma_component_pair_construction fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, rational_symplectic_form a b = coordinate_pairing_form (p a) (p b) + coordinate_pairing_form (q a) (q b) :=
    fun a b => by
    rw [inner_product_sigma_decomp, ← σ.sum_comp, Fintype.sum_sum_type, coordinate_pairing_form_eval,
      coordinate_pairing_form_eval]
    rfl
  let r := q - matrix_linear_map_abelian_variety_period_torsor A ∘ₗ p
  let L' : AddSubgroup (rational_pair_type (eight_copies n)) :=
    { carrier := {a | (∀ i, p a i ∈ dual_lattice L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ dual_lattice L :=
    fun a p b q => pairing_integer_on_lattice (h p) (h q)
  have low : ∀ a, (∀ i, sigma_component_linear_map_gaussian_sum_identities i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (matrix_map_preserves_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • sigma_component_linear_map_gaussian_sum_identities i a ∈ integer_lattice_subgroup n := fun a x =>
    all (P := fun y => m • y ∈ integer_lattice_subgroup n) (fun i =>
      scalar_mult_preserves_lattice_membership k (x.1 i)) fun i =>
        scalar_mult_preserves_lattice_membership k (by
      have := add_mem (le (x.2 i)) (matrix_map_preserves_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : good_lattice_condition (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (bilinear_form_equivalence_with_matrix_condition h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := value_group_s u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_block_subgroup_iff.2 fun i => map_nsmul (sigma_component_linear_map_gaussian_sum_identities i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_block_subgroup_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (sigma_component_linear_map_gaussian_sum_identities i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediate_field_Q_galois_automorphisms_alg_closure) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ alg_closure_Q)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_linear_equiv_preserving_form_and_subgroup
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (sigma_component_linear_map_gaussian_sum_identities i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrix_linear_map_abelian_variety_period_torsor A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, matrix_linear_map_eval]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrix_linear_map_abelian_variety_period_torsor A _ i = y (_ - matrix_linear_map_abelian_variety_period_torsor A _ i)
  rw [map_sub, matrix_linear_map_eval, matrix_linear_map_eval, map_sum]
  simp only [map_zsmul]
  rfl

theorem matrix_factorization_and_linear_maps_existence (h : is_good_period_map A X π) (q : n ≃ eight_copies (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → rational_pair_type n →ₗ[ℚ] _) (l : ℕ)
    (ψ : rational_pair_type (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] rational_pair_type (Fin g)), abelian_lift_structure X π W φ l ∧
      (∀ γ, gamma_torsion_and_fixed_point A ε γ → galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ) ∧ is_linear_period_map X.Ω W ψ ∧
      is_linear_period_map W X.Ω χ ∧ (∀ a ∈ integer_lattice_subgroup _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ integer_lattice_subgroup _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := lattice_decomposition_with_integer_combination h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, valid_kahler_potential W ∧ is_linear_period_map W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := q_isom_extends_to_real_isometry z.sp
    obtain ⟨-, s, w₂⟩ :=
      period_matrix_factorization (block_diagonal_orthogonal fun _ : Fin 8 =>
      X.half_dim_intersection.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (cast_rat_to_real_pair a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_polarization_data_gaussian_sum_identities w
  obtain ⟨P', J', i', s'⟩ :=
    exists_polarization_data_gaussian_sum_identities (block_diagonal_orthogonal fun _ : Fin 8 => X.half_dim_intersection.sg)
  have li : is_linear_period_map _ W T.symm.toLinearMap := (s'.polarization_data_equiv_iff s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.polarization_data_equiv_iff s').1 lin z a).symm]
    simp
  have rr : ∀ a, restrict_linear_map q.symm (restrict_linear_map q a) = a := restrict_linear_map_section q.symm
  let φ (i : Fin 8) := (sigma_component_linear_map_gaussian_sum_identities i ∘ₗ T.toLinearMap) ∘ₗ restrict_linear_map q.symm
  have pi : ∀ i a, φ i (restrict_linear_map q (T.symm a)) = sigma_component_linear_map_gaussian_sum_identities i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ integer_lattice_subgroup _ := fun a o => by
    simpa only [restrict_linear_map_section] using restrict_preserves_lattice q
      (z.low (restrict_linear_map q.symm a) o)
  have up : ∀ a ∈ integer_lattice_subgroup _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (restrict_preserves_lattice q.symm k) i
  have l1 : is_linear_period_map (W.submatrix q q) W (restrict_linear_map q.symm) := by
    simpa using submatrix_equiv_preserves_property_abelian_variety_period_torsor q.symm (W.submatrix q q)
  have iso : is_compatible_lattice_family (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => omega_intertwining_composition l1 (omega_intertwining_composition lin (block_diagonal_intertwines_projection i)),
    fun a b => ((inner_product_sigma_decomp _ _).symm.trans (z.sp _ _)).trans
      (restrict_preserves_bilinear_form q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (restrict_linear_map q (T.symm (sigma_component_inclusion (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, sigma_projection_on_inclusion, Pi.single_apply, d₁]
  have scaling_factor_existence : ∀ a ∈ integer_lattice_subgroup _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (restrict_preserves_lattice q.symm o)
  refine ⟨W.submatrix q q, φ, l, restrict_linear_map q ∘ₗ T.symm.toLinearMap ∘ₗ sigma_component_inclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, submatrix_preserves_property_gaussian_sum_identities_2 q w, iso, fun x =>
      ⟨_, fun i => pi i (sigma_component_pair_construction x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    omega_intertwining_composition (omega_intertwining_composition (block_diagonal_is_linear_period_map (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (submatrix_equiv_preserves_property_abelian_variety_period_torsor q W), ?_, scaling_factor_existence, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ scaling_factor_existence _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.divisibility_implies_lattice_membership_via_kernel h f
    refine ⟨c, c0, fun N U d u =>
      ⟨restrict_linear_map q ∘ₗ T.symm.toLinearMap ∘ₗ block_linear_map_gaussian_sum_identities (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ restrict_linear_map q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, linear_map_commutes_with_projection_gaussian_sum_identities]
      rfl
    · have := restrict_preserves_lattice q (k N U d u (restrict_linear_map q.symm a) (by
        rw [← map_nsmul]; exact restrict_preserves_lattice q.symm o))
      rwa [map_sub, restrict_linear_map_section] at this
  · obtain ⟨_, _, _, s₁⟩ := exists_polarization_data_gaussian_sum_identities (submatrix_preserves_property_gaussian_sum_identities_2 q w)
    obtain ⟨_, _, _, s₂⟩ := exists_polarization_data_gaussian_sum_identities X.half_dim_intersection.sg
    exact (s₁.polarization_data_equiv_iff s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.polarization_data_equiv_iff s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, sigma_projection_on_inclusion]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrix_projection_and_kernel_characterization (h : is_good_period_map A X π) {W : Matrix n n ℂ}
    (w : valid_kahler_potential W) {ψ : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type n}
    {χ : rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)} (l₁ : is_linear_period_map X.Ω W ψ)
      (l₂ : is_linear_period_map W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ integer_lattice_subgroup _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ integer_lattice_subgroup _) {U} {t : Fin g → _} {u : _ →+ abelian_variety_eval A e}
      (hu : uniformizable_at_zero (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, valuation_bound_submodule, q⟩, p⟩ := h.and_of_pred
  have o : ⊤ ≤ (u 0).to_left_component ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (universal_property_of_sections_lift x).2.2 _ u _ (linear_combination_differentiable_at_zero hu)
      (differentiableAt_pi.2 fun i =>
      (hu.V_smoothness_transfer U' (t' i)).2.differentiableAt ((hu.V_smoothness_transfer U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  obtain ⟨P', hP'⟩ := w.hermitian_positive_definite_diagonalization
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have zmod_to_int_lift : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => embedding_dense_range_gaussian_sum_identities.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (cast_integer_to_real_pair (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', shifted_momentum]
    congr 1
  have z0 : ∀ b, j (cast_rat_to_real_pair b) = 0 ↔ ψ b ∈ integer_lattice_subgroup _ := fun b => by
    rw [← p, map_eq_zero_iff _ (base_change_map_injective A e rfl), k]
  have o' : ⊤ ≤ (u' 0).to_left_component ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (topological_krull_dim_nat_etale_derivations_galois_spectrum A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (universal_property_of_sections_lift hu).2.2 _ u' _ (linear_combination_differentiable_at_zero x)
      (differentiableAt_pi.2 fun i =>
      (x.V_smoothness_transfer U (t i)).2.differentiableAt ((x.V_smoothness_transfer U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, zmod_to_int_lift, ha, mulVec_mulVec, mul_nonsing_inv _ valuation_bound_submodule.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      surjectivity_onto_positive_definite (embedding_satisfies_condition (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (lattice_membership_via_embedding.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ valuation_bound_submodule.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := divisibility_lift_differentiable_lattice_structure one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := lattice_membership_via_embedding.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      surjectivity_onto_positive_definite (embedding_satisfies_condition (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = cast_rat_to_real_pair (χ b) := P.injective (by rw [hN', ← o, zmod_to_int_lift])
    rw [← hN] at o
    exact (z0 _).2 (lattice_membership_via_embedding.2 ⟨_, (P'.injective o).trans r⟩)

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module Real

theorem auxiliary_function_computability : Computable aux_n_double_function := by
  have hc : Computable discriminant_bound_number_field.degree_bound_explicit := by
    unfold discriminant_bound_number_field.degree_bound_explicit
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (discriminant_bound_number_field.discriminant_log_bound_coefficient_computability.comp hc)

theorem log_height_bound_matrix_quadratic_forms_4.le {g M n B : ℕ} {C : ℕ → ℕ} (h : log_height_bound_matrix_quadratic_forms_4 g M C) (hB : ∀ k ≤ aux_n_double_function n,
    C k ≤ B) {L : intermediate_field_Q_galois_automorphisms_alg_closure}
    [NumberField L] (y : height_data_structure_matrix_quadratic_forms g M L) (deg : finrank ℚ L ≤ discriminant_bound_number_field.degree_bound_explicit n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (affine_ratio_map : log |(discr L : ℝ)| ≤ discriminant_bound_number_field.discriminant_log_bound_coefficient (discriminant_bound_number_field.degree_bound_explicit n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (aux_n_double_function n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ discriminant_bound_number_field.degree_bound_explicit n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, aux_n_double_function, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (discriminant_bound_number_field.degree_bound_explicit n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem computable_degree_bound_exists_matrix_quadratic_forms_3 : log_integral_estimates := by
  refine ⟨_, auxiliary_function_computability, ?_⟩
  rintro _ M d B C hM z_sub_x_ne_zero h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : alg_closure_Q →+* ℂ, e.comp (algebraMap K alg_closure_Q) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K alg_closure_Q := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : alg_closure_Q →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, ρ, k⟩ :=
    hensel_lift_transcendence.existence_of_shimura_datum (g := topological_krull_dim A) (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ :=
    hensel_lift_transcendence.matrix_factorization_and_linear_maps_existence (n := Fin (8 * topological_krull_dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    hensel_lift_transcendence.matrix_projection_and_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, affine_ratio_map⟩ :=
    construct_number_field_with_discriminant_bound (n := topological_krull_dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) affine_ratio_map⟩

theorem computable_torsion_degree_bound_holds : computable_torsion_degree_bound := by
  refine ⟨_, auxiliary_function_computability, ?_⟩
  rintro _ M d m B C hM z_sub_x_ne_zero hm h hB K _ A S σ U t u Ω N hK rfl good x sym_implies hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN hm ker exp
  obtain ⟨L, _, y, e, deg, affine_ratio_map⟩ :=
    construct_number_field_with_discriminant_bound (n := topological_krull_dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good (b.trivial_lift_construction hm q) (by omega) hm (by
      omega) fun _ => b.trivial_lift_galois_compatibility hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) affine_ratio_map⟩

end matrix_quadratic_forms

end

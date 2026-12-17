module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.derivation_algebra_intermediate_field

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection MvPolynomial

private theorem sum_derivation_apply {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem derivation_vanishing_on_generators_is_zero_nullstellensatz_lift_framework (exp_nilpotent_intertiner : derivation_span_by_transcendence_basis) (Y : filtration_data_structure_submodule_filtration_floor_decomposition) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [exp_nilpotent_intertiner Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem iterate_G_succ_from_G_G_iterate {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant (g + 1) y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    bounded_dependence_with_constant (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    bounded_dependence_with_constant (g + 1) y (1 : K) := by
  have kernel_nonzero : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
  have hsupp : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆
      ({Finsupp.single none 1, 0} : Finset (Option τ →₀ ℕ)) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm
    rw [coeff_sub, coeff_X, coeff_one, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
  refine ⟨X none - 1, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at h0
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · refine (Finset.sum_le_sum_of_subset hsupp).trans ?_
    have h2 : 1 + 1 ≤ 2 ^ (g + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (g + 1))
    rw [Finset.sum_pair kernel_nonzero]
    simpa [coeff_sub, coeff_X, coeff_one, kernel_nonzero, kernel_nonzero.symm] using h2

private theorem unit_existence_for_shifted_argument {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
    (hM : LinearIndependent K M) : ∃ N : Matrix (Fin s) (Fin r) K, M * N = 1 := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hx : ∀ a : Fin r, ∃ x : Fin s → K, Matrix.mulVec M x = Pi.single a 1 := by
    intro a
    obtain ⟨x, hx⟩ : Pi.single a 1 ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact ⟨x, by simpa using hx⟩
  choose x hx using hx
  refine ⟨Matrix.of fun i a => x a i, ?_⟩
  ext b a
  have hb := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem null_vector_from_independent_matrix_is_zero {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := unit_existence_for_shifted_argument M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem dual_derivations_linearly_independent_derivation_valuation_restriction_tools_dup (exp_nilpotent_intertiner : derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (boolean_component_weight : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro β hβ
  apply boolean_component_weight β
  apply derivation_vanishing_on_generators_is_zero_nullstellensatz_lift_framework exp_nilpotent_intertiner X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem derivation_extension_formula_nullstellensatz_lift_framework {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X') {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hT : ∀ i, u (ε.j (X.T i)) = ∑ a, c a * ε.j (v a (X.T i))) (x : X.K) :
    u (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (ε.j x) - ∑ a, c a * ε.j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * ∑ a, c a * ε.j (v a y) + ε.j y * ∑ a, c a * ε.j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = ε.j x * d y + ε.j y * d x := by
    intro x y
    show u (ε.j (x * y)) - ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * (u (ε.j y) - ∑ a, c a * ε.j (v a y)) + ε.j y * (u (ε.j x) - ∑ a, c a * ε.j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have moller_char_formula : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have h_moller : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.derivation_algebra.derivation_zero_on_transcendence_basis ε.j X.κ X.T X.basis hd moller_char_formula h_moller x)

private abbrev complement_index_type_nullstellensatz_lift_framework_3 {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 (b : Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [sum_derivation_apply]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem lift_inl_embedded_T (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [sum_derivation_apply]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem lift_inr_T_vanishes (a : Fin r) (k : complement_index_type_nullstellensatz_lift_framework_3 ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [sum_derivation_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem lift_inr_T_orthogonality (k : complement_index_type_nullstellensatz_lift_framework_3 ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem lift_inr_embedded_T_vanishes (k : complement_index_type_nullstellensatz_lift_framework_3 ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [lift_inr_T_orthogonality, ite_eq_right (Ne.symm (k.2 i))]

private theorem lift_inl_j_vanishing_on_kappa (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := derivation_extension_formula_nullstellensatz_lift_framework ε v hκ (lift ε v (.inl a)) (lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, lift_inl_embedded_T]
      simp) x
  simpa using h

private theorem lift_inr_j_vanishes (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : complement_index_type_nullstellensatz_lift_framework_3 ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := derivation_extension_formula_nullstellensatz_lift_framework ε v hκ (lift ε v (.inr k)) (lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _) 0
    (fun i => by
      rw [← ε.coord, lift_inr_embedded_T_vanishes]
      simp) x
  simpa using h

private theorem lift_preserves_linear_independence_nullstellensatz_lift_framework (exp_nilpotent_intertiner : derivation_span_by_transcendence_basis) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (boolean_component_weight : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have complex_sign_to_zmod2 : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : complement_index_type_nullstellensatz_lift_framework_3 ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : complement_index_type_nullstellensatz_lift_framework_3 ε, β (.inr k) = 0 := by
    intro k
    have h := complex_sign_to_zmod2 k.1
    simp only [lift_inr_T_vanishes, mul_zero, Finset.sum_const_zero, zero_add, lift_inr_T_orthogonality] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have germ_weighted_count : (fun a => β (.inl a)) = 0 := by
    refine null_vector_from_independent_matrix_is_zero ε.j _ (dual_derivations_linearly_independent_derivation_valuation_restriction_tools_dup exp_nilpotent_intertiner X v hκ boolean_component_weight) _ fun i => ?_
    have h := complex_sign_to_zmod2 (ε.e i)
    simpa only [lift_inl_embedded_T, lift_inr_embedded_T_vanishes, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun germ_weighted_count a
  · exact hnew k

private theorem lift_expansion_of_derivation (exp_nilpotent_intertiner : derivation_span_by_transcendence_basis) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε, Sum.elim c (fun k : complement_index_type_nullstellensatz_lift_framework_3 ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply derivation_vanishing_on_generators_is_zero_nullstellensatz_lift_framework exp_nilpotent_intertiner X'
  · intro y hy
    rw [Derivation.sub_apply, sum_derivation_apply]
    simp [lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, sum_derivation_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [lift_inl_embedded_T, lift_inr_embedded_T_vanishes, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : complement_index_type_nullstellensatz_lift_framework_3 ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => lift_inr_T_vanishes ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, lift_inr_T_orthogonality]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem lift_composed_with_equiv_is_good (exp_nilpotent_intertiner : derivation_span_by_transcendence_basis) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε) : derivation_submodule_compatibility ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [sum_derivation_apply]
      simp [lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _ y hy]
    · rw [sum_derivation_apply, Fintype.sum_sum_type]
      simp [lift_inl_j_vanishing_on_kappa ε v hκ, lift_inr_j_vanishes ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, lift_expansion_of_derivation ε v exp_nilpotent_intertiner u hu c hc⟩

private theorem lie_bracket_lift_preserves_form (boolean_component_weight : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, curry_pair, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (boolean_component_weight a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (curry_pair e) + ∑ a, ∑ b, ch a * curry_pair b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, curry_pair b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, curry_pair a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (curry_pair a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have first_map_eq : ∑ e, (u (ch e) - h (curry_pair e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (curry_pair a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_second_in_k0 : ∑ e, (∑ a, ∑ b, ch a * curry_pair b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * curry_pair b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * curry_pair b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, curry_pair b * ε.j (v b (v a x)) - ∑ a, curry_pair a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [first_map_eq, h_second_in_k0, hsplit]
  ring

end Lift

theorem derivation_span_preservation_implication : derivation_lie_algebra := by
  intro exp_nilpotent_intertiner _ X X' ε r g v boolean_component_weight
  let σ := (Fintype.equivFin (Fin r ⊕ complement_index_type_nullstellensatz_lift_framework_3 ε)).symm
  have hP := lift_composed_with_equiv_is_good ε v exp_nilpotent_intertiner boolean_component_weight.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _ y hy,
    (lift_preserves_linear_independence_nullstellensatz_lift_framework ε v exp_nilpotent_intertiner boolean_component_weight.1 boolean_component_weight.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change bounded_dependence_with_constant (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [lift_inl_embedded_T]
        exact iterate_G_succ_from_G_G_iterate (ε.size g _ (boolean_component_weight.2.2 a i))
      · simp only [not_exists] at hl
        rw [lift_inr_T_vanishes ε v a ⟨l, hl⟩]
        exact divisibility_at_zero_divisibility_degree_wronskian_bound _ g
    · rw [lift_inr_T_orthogonality]
      split_ifs
      · exact base_case_schanuel_main_existence _ g
      · exact divisibility_at_zero_divisibility_degree_wronskian_bound _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [sum_derivation_apply]
    · simp [lift_vanishes_on_kappa_nullstellensatz_lift_framework_3 ε v _ y hy]
    · simp [lift_inl_j_vanishing_on_kappa ε v boolean_component_weight.1]
    · simp [lift_inl_j_vanishing_on_kappa ε v boolean_component_weight.1]
  · exact (hP _).mpr (lie_bracket_lift_preserves_form ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois

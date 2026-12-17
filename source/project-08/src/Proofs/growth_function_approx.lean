module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_over_ideal

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b := by
  have := grow_fun_quadratic_lower_bound hG b; nlinarith

private theorem iterate_monotonicity_of_growth_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (growth_function_lower_bound_b hG _))

private theorem approximation_monotone_in_degree_approximation_ring_operations {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem succ_at_one {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem sat_mono_in_g {g g' : ℕ} (hg : g ≤ g') {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : basis_structure g X y c w) : basis_structure g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations hg (hS.size.1 j),
    fun l => approximation_monotone_in_degree_approximation_ring_operations hg (hS.size.2.1 l), fun i => approximation_monotone_in_degree_approximation_ring_operations hg (hS.size.2.2 i)⟩

private theorem val_agrees_with_phi_valuation_filtration_derivatives {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [valuation_data_diophantine_approximation_framework_2.val, hx]

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hx', val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]; exact map_one z.φ

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]; exact map_zero z.φ

private theorem val_ne_zero_2 {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at this
  exact one_ne_zero this

private theorem derivation_exponential_equality {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : wronskian_determinant_diophantine_approximation_framework_2_2 d u = derivation_logarithmic_matrix.determinant_ratio d u := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2 derivation_logarithmic_matrix.determinant_ratio
  rw [← Matrix.det_transpose]; rfl


private theorem transcendence_basis_split {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem intermediate_field_fg_field_extension_transfer {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (boolean_component_weight : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := boolean_component_weight ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem vanishing_derivation_in_span (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (X : transcendence_data_diophantine_approximation_framework_2) (E : Derivation ℚ X.K X.K)
    (hE : derivation_logarithmic_matrix.derivation_annihilated_by_dual X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem derivation_height_bound_field_extension_transfer {G : ℕ → ℕ} (hD : field_derivation_closure G) {g h : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : basis_structure g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, bounded_dependence_with_constant h y (d (c (j b)))) (h_moller_2 : ∀ i, bounded_dependence_with_constant h y (d (X.T i))) (x : X.K)
    (hx : bounded_dependence_with_constant h y x) : bounded_dependence_with_constant (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : transcendence_data_diophantine_approximation_framework_2 :=
    { K := X.K, κ := gen (c ∘ j),
      fg_condition := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := intermediate_field_fg_field_extension_transfer _ _ hS.top, s := X.s, T := X.T, basis := transcendence_basis_split _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : basis_structure h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => approximation_monotone_in_degree_approximation_ring_operations (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [approximation_monotone_in_degree_approximation_ring_operations (by omega) (hS.size.1 l), approximation_monotone_in_degree_approximation_ring_operations (by omega) (hS.size.2.1 l)],
        fun i => approximation_monotone_in_degree_approximation_ring_operations (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc h_moller_2 x hx

set_option maxHeartbeats 1000000 in
theorem main_result_field_extension_transfer : field_prop_combined_lift_preservation_2 := by
  intro choice h_ext_2 minor ext G G' hL f_is_additive hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n shift_deriv T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have h_dim_bound_4 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (growth_function_lower_bound_b hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (growth_function_lower_bound_b hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (iterate_monotonicity_of_growth_function hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact approximation_monotone_in_degree_approximation_ring_operations h1 (succ_at_one y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n shift_deriv T₀ hT
  obtain ⟨h_extra_21, h_intro_var_42, -⟩ := f_is_additive
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, bounded_dependence_with_constant h y a → bounded_dependence_with_constant h y b → bounded_dependence_with_constant (G h) y (a * b) :=
    fun ha hb => (h_extra_21 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, bounded_dependence_with_constant h y a → bounded_dependence_with_constant (G h) y a⁻¹ :=
    fun ha => (h_extra_21 E _ _ _ ha ha).2.2.2.1
  have det_bound_divisibility : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, bounded_dependence_with_constant h y (M a b)) → bounded_dependence_with_constant (G h) y M.det :=
    fun M hc hM => (h_intro_var_42 E _ _).2 M hc hM
  have bound_monotone_exponent : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → bounded_dependence_with_constant h y a → bounded_dependence_with_constant h' y a :=
    fun hh ha => approximation_monotone_in_degree_approximation_ring_operations hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → bounded_dependence_with_constant h y (0 : X.K) := fun hh => approximation_monotone_in_degree_approximation_ring_operations hh (succ_at_zero y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → bounded_dependence_with_constant h y (1 : X.K) := fun hh => approximation_monotone_in_degree_approximation_ring_operations hh (succ_at_one y)
  have c1 := h_dim_bound_4 (g + 2)
  have c2 := h_dim_bound_4 (G (g + 2))
  have matrix_divisibility_implies_subspace_preservation := h_dim_bound_4 (G (G (g + 2)))
  have four_element_fin_vector := h_dim_bound_4 (G (G (G (g + 2))))
  have shifted_cl_index := h_dim_bound_4 (G (G (G (G (g + 2)))))
  have main_result_65 := h_dim_bound_4 (G (G (G (G (G (g + 2))))))
  have main_classification_result := h_dim_bound_4 (G (G (G (G (G (G (g + 2)))))))
  have secondary_classification_result := h_dim_bound_4 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : basis_structure (g + 2) X y c w := sat_mono_in_g (by omega) hS
  have rep_zero_witness : ∀ i x, bounded_dependence_with_constant (g + 2) y x → bounded_dependence_with_constant (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := grow_fun_quadratic_lower_bound hG (g + 2); nlinarith
  have h_delta_orthogonality : ∀ a x, bounded_dependence_with_constant (G (g + 2)) y x → bounded_dependence_with_constant (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine derivation_height_bound_field_extension_transfer hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have homogeneous_poly_deriv_at_zero : ∀ (q : Fin k ⊕ Fin X.s) x, bounded_dependence_with_constant (g + 2) y x →
      bounded_dependence_with_constant (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact h_delta_orthogonality q x (bound_monotone_exponent (by omega) hx)
    · exact bound_monotone_exponent (by omega) (rep_zero_witness q x hx)
  have boolean_component_weight : ∀ a i, bounded_dependence_with_constant (g + 2) y (ι (u a i)) := fun a i => bound_monotone_exponent (by omega) (hu a i)
  have h_p_divides : ∀ q a i, bounded_dependence_with_constant (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (bound_monotone_exponent (by omega) (homogeneous_poly_deriv_at_zero q _ (boolean_component_weight a i))) (hinv (bound_monotone_exponent (by omega) (boolean_component_weight a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have h_det_formula : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      bounded_dependence_with_constant (G (G (G (G (G (g + 2)))))) y (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => det_bound_divisibility _ (by simp; omega) fun i i' => h_p_divides (.inr i') a (e (B' i))
  have term_ulrmkg : ∀ a, bounded_dependence_with_constant (G (G (G (G (G (g + 2)))))) y (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => det_bound_divisibility _ (by simp; omega) fun i i' => h_p_divides i' a (e i)
  have phi_vanishes_on_const : ∀ a, derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) :=
    fun a => by rw [derivation_exponential_equality]; exact hcon (u a)
  have h_ratio_in_oval : ∀ a B' B₀, bounded_dependence_with_constant (G (G (G (G (G (G (G (g + 2)))))))) y
      (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (bound_monotone_exponent (by omega) (h_det_formula a B')) (hinv (h_det_formula a B₀))
  have hρ : ∀ a B₀, bounded_dependence_with_constant (G (G (G (G (G (G (G (g + 2)))))))) y
      (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (bound_monotone_exponent (by omega) (term_ulrmkg a)) (hinv (h_det_formula a B₀))
  have hψs : bounded_dependence_with_constant (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have h_psi_det_ratio : ψ = derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a₀)))⁻¹ := by
      rw [phi_vanishes_on_const, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [h_psi_det_ratio]; exact hmul (bound_monotone_exponent (by omega) (term_ulrmkg a₀)) (hinv (bound_monotone_exponent (by omega) (hlj a₀).2))
  have house_pow_le_pow_house : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have h_subalgebra_le : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, bounded_family_operations (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ B') / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ B') /
          derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := h_ext_2 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' h_k_exists_2 => vanishing_derivation_in_span ext X E' h_k_exists_2)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, h_finite, h_subset, h_exists_bound⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀))
      (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => bound_monotone_exponent (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => h_ratio_in_oval a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, h_finite, fun x hx => hS.base ▸ h_subset x hx, ?_⟩
    intro _ F _ z hSA hyA h_rho_eval_nonzero v r hr h_span_eq_germ_submodule hyv
    exact h_exists_bound F z hSA hyA h_rho_eval_nonzero v r hr h_span_eq_germ_submodule hyv
  choose Sf h_finite h_subset h_exists_bound using h_subalgebra_le
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := grow_fun_quadratic_lower_bound hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) house_pow_le_pow_house
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have h_encard_le_card : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_finite p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have eval_rename_sum_inr_eq_aeval_map := Finset.card_union_le S I₀
    have hsq := grow_fun_quadratic_lower_bound hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have eq_inv_right : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have b_mul_m_eq_one : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) eq_inv_right
    nlinarith
  have combined_symplectic_specialization_result := h_dim_bound_4 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, bounded_dependence_with_constant (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact bound_monotone_exponent (by omega) ((h_finite p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact bound_monotone_exponent (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact bound_monotone_exponent (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact bound_monotone_exponent (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact bound_monotone_exponent (by omega) (h_det_formula p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact bound_monotone_exponent (by omega) (hinv (h_det_formula p.1 p.2))
  have g_le_n : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans g_le_n, fun x hx => bound_monotone_exponent g_le_n (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact h_subset p x hp
  have h_psi_eq_phi : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have psi_inverse_in_z : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have h_det_valuation_in_set : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have monomial_in_a : ∀ a B', derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have h_det_ratio_in_z : ∀ a B', (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨val_ne_zero_2 z h_psi_eq_phi psi_inverse_in_z hψ, fun v r hr h_span_eq_germ_submodule a => ?_⟩
  have hfne : derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [phi_vanishes_on_const]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have norm_nonneg_z : z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := val_ne_zero_2 z (monomial_in_a a B₀) (h_det_ratio_in_z a B₀) hB₀
  have hpos : 0 < v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos norm_nonneg_z
  have r_le_a_prime : ∀ B', derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (monomial_in_a a B') (h_det_ratio_in_z a B₀)
  have hfA : derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [phi_vanishes_on_const]; exact z.A.mul_mem h_psi_eq_phi (h_det_valuation_in_set a)
  have h_rho_eval_nonzero : derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_det_ratio_in_z a B₀)
  have hrv : ∀ B', v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') /
      derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, map_zero]; exact zero_le_one
    · have hmul' : derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀) *
          derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀) = derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (r_le_a_prime B') (monomial_in_a a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := h_exists_bound (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) r_le_a_prime h_rho_eval_nonzero v r hr
    (fun x hx => h_span_eq_germ_submodule x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have v_le_bound_expr : z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))) =
      z.val (derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u a ∘ e) / derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (derivation_logarithmic_matrix.determinant_ratio X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h_psi_eq_phi (h_det_valuation_in_set a), ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h_rho_eval_nonzero (monomial_in_a a B₀), div_mul_cancel₀ _ hB₀, phi_vanishes_on_const]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [derivation_exponential_equality]; exact norm_nonneg_z
  · rw [v_le_bound_expr, map_mul, derivation_exponential_equality]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [v_le_bound_expr, map_mul, derivation_exponential_equality]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end bounded_height_framework.V.algebraic_independence_bounding.Field

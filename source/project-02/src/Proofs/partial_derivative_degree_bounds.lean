import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.height_bound_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure
open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure

namespace opaque_prop_chain_3_instance
open MvPolynomial

section
variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem cone_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (i : σ) :
    bounded_height_number_field_structure (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_injective_number_field_approximation_and_witt_vectors {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (f : σ → τ) :
    bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem pderiv_total_degree_le_sub_one (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem nonzero_partial_derivative {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem constant_poly_aeval_nonzero {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem iterated_partial_deriv_nonvanishing {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → bounded_height_number_field_structure c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, bounded_height_number_field_structure (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP total_coeff_degree _ hz
    exact absurd hz (constant_poly_aeval_nonzero z hP (Nat.le_zero.mp total_coeff_degree))
  | succ k ih =>
    intro c P hP total_coeff_degree hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, poly_degree_monotone_algebraic_independence_bounding (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (constant_poly_aeval_nonzero z hP h0)
      · have k_nonneg := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at k_nonneg
        obtain ⟨m, hm, i, hmi⟩ := k_nonneg
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, h_good_pair⟩ := ih (2 * c) (pderiv i P) (nonzero_partial_derivative hi)
          (pderiv_total_degree_le_sub_one i P k total_coeff_degree) (cone_pderiv hb i) (h i)
        refine ⟨Q, ?_, hQz, h_good_pair⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem algebraic_independence_aeval_injective {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem invariant_under_equiv_aeval_homogeneous_invariance {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    height_rename_injective_number_field_approximation_and_witt_vectors hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem existence_of_good_embedding (lift : existence_field_extension_field_extension_transfer) (jac_det_nonvanishing : transfer_property_field_extension_transfer) (dual : derivation_logarithmic_matrix.existence_dual_derivations)
    (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : has_nat_size.entropy_admissibility G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_delta_bound_3 : ρ 0 = X 0) (rho_cont_diff : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, bounded_height_number_field_structure b (ρ i)) (het : jacobian_nondegeneracy_algebraic_independence_bounding T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : transcendence_basis_structure d, X.good_tuple_structure_truncated_gauge_approximation (G b) X.y ∧ zero_preserving_map X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, house_zero_eq_zero_house_function_and_theta_polynomials, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have h_main_result := jac_det_nonvanishing (Fin (d + 2)) K F T ρ w y hspec house_zero_eq_zero_house_function_and_theta_polynomials het
  have log_height_upper_bound_height_bounds_and_monotonicity := f_is_additive.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb h_main_result
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let power_series_divisibility_instances : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have h_support_finite_7 : Function.Injective power_series_divisibility_instances := fun a b h => e.injective (Subtype.ext h)
  have h_indep_gen : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have aeval_injective : AlgebraicIndependent ℚ (w ∘ power_series_divisibility_instances) := h_indep_gen
  have h_bounded_dependence_27 : ∀ l, bounded_dependence_with_constant (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => invariant_under_equiv_aeval_homogeneous_invariance (y := fun t : T => w t) e (log_height_upper_bound_height_bounds_and_monotonicity l)
  have hsz' : ∀ l, bounded_dependence_with_constant (G b) (w ∘ power_series_divisibility_instances) (w l) := h_bounded_dependence_27
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [h_delta_bound_3] using house_zero_eq_zero_house_function_and_theta_polynomials 0 h0
  have hw1 : w 1 = 1 := by
    have := house_zero_eq_zero_house_function_and_theta_polynomials 1 h1
    rw [rho_cont_diff] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ power_series_divisibility_instances))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ power_series_divisibility_instances)) :=
      AlgebraicIndependent.option_iff.mpr ⟨aeval_injective, hna⟩
    exact hH (algebraic_independence_aeval_injective hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ power_series_divisibility_instances) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨aeval_injective, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ power_series_divisibility_instances))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ power_series_divisibility_instances) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, dual_orthogonal_witness⟩ := dual K ⊥ (Fin T.card) (w ∘ power_series_divisibility_instances) hbot
  have h_diagonal_property : ∀ i j, D i (w (power_series_divisibility_instances j)) = if i = j then 1 else 0 := dual_orthogonal_witness
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ power_series_divisibility_instances) j)) hc
    simpa [h_diagonal_property] using this
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ power_series_divisibility_instances) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ power_series_divisibility_instances) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [h_diagonal_property]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_dual_deriv : dual_derivations_lift_preservation_main_theorems (Module.Basis.mk hli homogeneous_submodule_as_span) (w ∘ power_series_divisibility_instances) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact dual_orthogonal_witness i j
  let X : transcendence_basis_structure d := transcendence_basis_structure.mk K T.card w power_series_divisibility_instances (Module.Basis.mk hli homogeneous_submodule_as_span) hinj hw0 hw1 htop hbasis h_dual_deriv
  refine ⟨X, ?_, hspec, fun j => (e j).2, h_support_finite_7⟩
  show d + 2 ≤ G b ∧ ∀ i, bounded_dependence_with_constant (G b) (w ∘ power_series_divisibility_instances) (w i)
  exact ⟨hdb.trans (hG.lower_tail_sup b).le, hsz'⟩


theorem dichotomy_embedding_or_polynomial_modification (lift : existence_field_extension_field_extension_transfer) (jac_det_nonvanishing : transfer_property_field_extension_transfer) (dual : derivation_logarithmic_matrix.existence_dual_derivations)
    (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : has_nat_size.entropy_admissibility G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (main_theorem_assembly_3 : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_delta_bound_3 : ρ 0 = X 0) (rho_cont_diff : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, bounded_height_number_field_structure b (ρ i)) (het : jacobian_nondegeneracy_algebraic_independence_bounding T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : transcendence_basis_structure d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.good_tuple_structure_truncated_gauge_approximation s X.y ∧ zero_preserving_map X.y y ∧
      ¬ bounded_algebraic_dependence (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, bounded_height_number_field_structure (G^[12] b) (ρ' i)) ∧
        jacobian_nondegeneracy_algebraic_independence_bounding (T.erase t) ρ' y := by
  obtain ⟨X, weighted_monomial_function, hspec, hT, hTi⟩ :=
    existence_of_good_embedding lift jac_det_nonvanishing dual ext hG f_is_additive hy h_delta_bound_3 rho_cont_diff h0 h1 hb het (main_theorem_assembly_3.trans hgb)
  have h_sub_ne_zero : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : bounded_algebraic_dependence (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, h_second_component_24, h_coeff_degree_3⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      iterated_partial_deriv_nonvanishing (y ∘ X.T) (G^[10] b) (G^[10] b) H hH h_second_component_24.1 h_second_component_24 h_coeff_degree_3
    have h_det_norm_lower_bound : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.entropy_subadditive (hG.two_pow_leq_growth le_rfl) (hG.up le_rfl (by norm_num))
    have h_measure_bound : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h_measure_bound, h_delta_bound_3]
    · rw [Function.update_of_ne hne1, rho_cont_diff]
    · intro i hi
      by_cases is_match_at : i = X.T j
      · subst is_match_at
        rw [Function.update_self]
        exact poly_degree_monotone_algebraic_independence_bounding h_det_norm_lower_bound (height_rename_injective_number_field_approximation_and_witt_vectors hQb _)
      · rw [Function.update_of_ne is_match_at]
        exact poly_degree_monotone_algebraic_independence_bounding (hG.le_iterate_self 12 b)
          (hb i fun h_mem_subring => hi (Finset.mem_erase.mpr ⟨is_match_at, h_mem_subring⟩))
    · constructor
      · intro i hi
        by_cases is_match_at : i = X.T j
        · subst is_match_at
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne is_match_at]
          exact het.1 i fun h_mem_subring => hi (Finset.mem_erase.mpr ⟨is_match_at, h_mem_subring⟩)
      · intro v frame_derivative_formula hsum
        have h_sum_eq_zero_3 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at h_sum_eq_zero_3
        have log_height_bound : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases h_u_exists : l ∈ T
          · rw [frame_derivative_formula l (Finset.mem_erase.mpr ⟨hl, h_u_exists⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact h_u_exists (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => log_height_bound l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at h_sum_eq_zero_3
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp h_sum_eq_zero_3 with h | h
          · exact h
          · exact absurd h hj
        have h_intro_100 : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact frame_derivative_formula l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v h_intro_100 fun i hi => ?_
        have is_match_at : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne is_match_at] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.lower_tail_sup b).le, h_sub_ne_zero.le, weighted_monomial_function, hspec, ?_⟩
    rwa [h_sub_ne_zero]

theorem derivation_coefficient_uniqueness (lift : existence_field_extension_field_extension_transfer) (jac_det_nonvanishing : transfer_property_field_extension_transfer) (dual : derivation_logarithmic_matrix.existence_dual_derivations)
    (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : has_nat_size.entropy_admissibility G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (main_theorem_assembly_3 : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, bounded_height_number_field_structure b (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : transcendence_basis_structure d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.good_tuple_structure_truncated_gauge_approximation s X.y ∧
        zero_preserving_map X.y y ∧ ¬ bounded_algebraic_dependence (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm h_delta_bound_3 rho_cont_diff h0 h1 hb het hgb
    rcases dichotomy_embedding_or_polynomial_modification lift jac_det_nonvanishing dual ext hG f_is_additive hy main_theorem_assembly_3 h_delta_bound_3 rho_cont_diff h0 h1 hb het hgb with
      ⟨s, X, h_coeff_eq_15, h2', h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, h_coeff_eq_15, h2', h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm h_delta_bound_3 rho_cont_diff h0 h1 hb het hgb
    rcases dichotomy_embedding_or_polynomial_modification lift jac_det_nonvanishing dual ext hG f_is_additive hy main_theorem_assembly_3 h_delta_bound_3 rho_cont_diff h0 h1 hb het hgb with
      ⟨s, X, h_coeff_eq_15, h2', h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩ | ⟨t, ρ', ht, h_rho_pos_2, h_scaled_var_ge_one, hb', h_lifted_bound⟩
    · exact ⟨s, X, h_coeff_eq_15, h2'.trans (hG.lift_iterate_monotone (by omega) le_rfl), h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, h_coeff_eq_15, h2', h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩ := ih (G^[12] b) (T.erase t) ρ' hcard h_rho_pos_2 h_scaled_var_ge_one
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        h_lifted_bound (hgb.trans (hG.le_iterate_self 12 b))
      refine ⟨s, X, h_coeff_eq_15, h2'.trans ?_, h_g3_fixed, h_a4_ne_zero, h_rank_bound⟩
      rw [← Function.iterate_add_apply]
      exact hG.lift_iterate_monotone (by omega) le_rfl

end opaque_prop_chain_3_instance

theorem opaque_prop_chain_3_instance : linear_independence_from_norm_bound_implies_main_conjecture := by
  intro lift jac_det_nonvanishing dual ext G hG f_is_additive g d F _ _ y main_theorem_assembly_3 hy hy0 hy1
  have height_zero_one_bound : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let valuation_subring_integral : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let product_triple_homomorphism : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have valuation_subring_integral_2 : ∀ i, i ∉ valuation_subring_integral ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [valuation_subring_integral, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_product_ne_zero_2 : product_triple_homomorphism 0 = MvPolynomial.X 0 := by simp [product_triple_homomorphism]
  have h_product_le_one : product_triple_homomorphism 1 = MvPolynomial.X 1 - 1 := by simp [product_triple_homomorphism, height_zero_one_bound.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have corollary_Q : ∀ i ∉ valuation_subring_integral, bounded_height_number_field_structure g (product_triple_homomorphism i) := by
    intro i hi
    have L := bounded_poly_closure_properties_holds (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (valuation_subring_integral_2 i).mp hi with rfl | rfl
    · rw [h_product_ne_zero_2]
      exact opaque_prop_chain_3_instance.poly_degree_monotone_algebraic_independence_bounding (by omega) (L.2.2.1 0)
    · rw [h_product_le_one, hX1]
      have L2 := bounded_poly_closure_properties_holds (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact opaque_prop_chain_3_instance.poly_degree_monotone_algebraic_independence_bounding (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have h_jacobian_bound_4 : jacobian_nondegeneracy_algebraic_independence_bounding valuation_subring_integral product_triple_homomorphism y := by
    constructor
    · intro i hi
      rcases (valuation_subring_integral_2 i).mp hi with rfl | rfl
      · rw [h_product_ne_zero_2, MvPolynomial.aeval_X]
        exact hy0
      · rw [h_product_le_one]
        simp [hy1]
    · intro v frame_derivative_formula hsum
      have e0 := hsum 0 ((valuation_subring_integral_2 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((valuation_subring_integral_2 1).mpr (Or.inr rfl))
      rw [h_product_ne_zero_2] at e0
      rw [h_product_le_one] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases h_last_bound : l = 0
      · rw [h_last_bound]
        exact e0
      · by_cases l_ne_one : l = 1
        · rw [l_ne_one]
          exact e1
        · exact frame_derivative_formula l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_last_bound, l_ne_one⟩))
  have hcard : valuation_subring_integral.card ≤ d + 2 := by
    simpa using Finset.card_le_univ valuation_subring_integral
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := opaque_prop_chain_3_instance.derivation_coefficient_uniqueness lift jac_det_nonvanishing dual ext hG f_is_additive hy main_theorem_assembly_3
    (d + 2) g valuation_subring_integral product_triple_homomorphism hcard h_product_ne_zero_2 h_product_le_one (fun h => ((valuation_subring_integral_2 0).mpr (Or.inl rfl)) h)
    (fun h => ((valuation_subring_integral_2 1).mpr (Or.inr rfl)) h) corollary_Q h_jacobian_bound_4 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.iterate_le_bounded_iterate ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := main_theorem_assembly_3.trans (hG.le_iterate_self 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.billion_le_triple_iterate g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.entropy_subadditive c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.c_plus_8_le_C p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms

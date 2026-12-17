module
public import Proofs.minpoly_height_transfer
public import Proofs.derivation_log_rules
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.height_bound_framework_2.weighted_family.padic_matrix_existence
open diophantine_approximation_height_bounds MvPolynomial Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.adelic_transcendence_setup.weighted_family.derivation_log_rules_and_padic_tools
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ)

theorem val_agrees_with_phi_valuation_filtration_derivatives {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (add_mem hx hy), ← map_add]
  rfl

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem hx hy), ← map_mul]
  rfl

theorem val_subtraction {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, val_agrees_with_phi_valuation_filtration_derivatives z (sub_mem hx hy), ← map_sub]
  rfl

theorem valuation_sends_integers_to_integers (k : ℤ) : z.val (k : K) = k := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val (0 : K) = 0 := by simpa using valuation_sends_integers_to_integers z 0

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val (1 : K) = 1 := by simpa using valuation_sends_integers_to_integers z 1

theorem rel_inv_eq_inv_val (hl : is_closed_under_inverse z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hi, mul_inv_cancel₀ hx0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]

theorem valuation_map_div (hl : is_closed_under_inverse z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, boolean_component_weight⟩ := rel_inv_eq_inv_val z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← boolean_component_weight]
  exact ⟨mul_mem hx hi, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hi⟩

theorem valuation_zpow_x (hl : is_closed_under_inverse z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have house_pow_le_pow_house : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using valuation_maps_one_to_one_valuation_ring_hom_and_derivations z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using house_pow_le_pow_house n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(house_pow_le_pow_house n).2]; exact pow_ne_zero n h
    obtain ⟨hi, boolean_component_weight⟩ := rel_inv_eq_inv_val z hl (house_pow_le_pow_house n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (house_pow_le_pow_house n).2]
    exact ⟨hi, boolean_component_weight⟩

end Values

section approximation_condition_weighted_triple_approximation
variable {G : ℕ → ℕ}

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : X.size_bound_class g) (hg : g ≤ g') : X.size_bound_class g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hg,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hg, fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hg⟩

def mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) (h : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem approx_int_coe (sz : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) {x : X.K} (hx : bounded_dependence_with_constant g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_dependence_with_constant (G g) X.y (m : X.K) :=
  (sz.1 (mk_indep_data X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem height_bound_division (sz : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) {a b : X.K}
    (ha : bounded_dependence_with_constant g X.y a) (hb : bounded_dependence_with_constant g X.y b) : bounded_dependence_with_constant (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (mk_indep_data X hX.indep) g b b hb hb).2.2.2.1
  have ha' := approximation_monotone_in_degree_approximation_ring_operations ha (hG.lower_tail_sup g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (mk_indep_data X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem approx_one_add (sz : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) {a : X.K}
    (ha : bounded_dependence_with_constant g X.y a) : bounded_dependence_with_constant (G (G g)) X.y (1 + a) := by
  have h1 := approx_int_coe sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := approximation_monotone_in_degree_approximation_ring_operations ha (hG.lower_tail_sup g).le
  have h := (sz.1 (mk_indep_data X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem approx_D (sz : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) (a : Fin X.s) {x : X.K}
    (hx : bounded_dependence_with_constant g X.y x) : bounded_dependence_with_constant (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have h_g_dominates := (hG.lower_tail_sup g).le
  refine (sz.2.2.2.2.2.2.2.1 (mk_indep_data X hX.indep) (G g) (X.D a) x ⟨hcard.trans h_g_dominates, hcard.trans h_g_dominates, fun i => ?_⟩
    (approximation_monotone_in_degree_approximation_ring_operations hx h_g_dominates))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [filtration_data_structure_submodule_filtration_floor_decomposition.y] using X.vertical a _ hc
    show bounded_dependence_with_constant (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact approx_int_coe sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [filtration_data_structure_submodule_filtration_floor_decomposition.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show bounded_dependence_with_constant (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact approx_int_coe sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem approx_D_div (sz : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) (a : Fin X.s) {x : X.K}
    (hx : bounded_dependence_with_constant g X.y x) : bounded_dependence_with_constant (G^[4] g) X.y (X.D a x / x) :=
  height_bound_division sz hG (structure_degree_bound_monotone hX ((hG.lower_tail_sup g).le.trans (hG.lower_tail_sup (G g)).le)) (approx_D sz hG hX a hx)
    (approximation_monotone_in_degree_approximation_ring_operations hx ((hG.lower_tail_sup g).le.trans (hG.lower_tail_sup (G g)).le))

theorem monomial_approximable {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    main_estimates_and_descent g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem approx_div_pow (sz : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} (hX : X.size_bound_class g) {f y : X.K} (hf : bounded_dependence_with_constant g X.y f)
    (hy : bounded_dependence_with_constant g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : bounded_dependence_with_constant (G g) X.y (f / y ^ k) := by
  have hq : bounded_rational_expression g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine monomial_approximable _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine monomial_approximable _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (mk_indep_data X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end approximation_condition_weighted_triple_approximation

section sigma_type_of_fin_pairs

def choose_witness {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem embedding_indicator_matrix_transpose_mul_self {s s' : ℕ} (e : Fin s ↪ Fin s') : (choose_witness e)ᵀ * choose_witness e = 1 := by
  ext a c
  simp [choose_witness, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem row_compatibility_under_extension (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : X.ramification_data_heights_valuations_kahler X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = choose_witness ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := derivation_chain_rule_trans_basis ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [filtration_data_structure_submodule_filtration_floor_decomposition.row, mulVec, dotProduct, choose_witness, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

theorem lift_ring_hom_to_subring {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (coroot_commutes_with_other_e : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (choose_witness ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := exists_nonsingular_eval_matrix (e' * choose_witness ι) ((choose_witness ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 coroot_commutes_with_other_e), embedding_indicator_matrix_transpose_mul_self])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end sigma_type_of_fin_pairs

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem iterate_bound_by_upper (hA : lift_chain G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem polynomial_bound_by_iterate_H (hA : lift_chain G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.thousand_le_double_iterate g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.lower_tail_sup g).trans_le (hH.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.sum_le_iterate_bound i g)
  have a1 := hH.entropy_subadditive h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.entropy_subadditive a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.entropy_subadditive a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.c_plus_8_le_C (hH.c_plus_8_le_C a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem count_scaled (hG : good_function_structure_probabilistic_independence_bounds G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.sum_le_iterate_bound i b)
  have a1 := hG.c_plus_8_le_C (i := 0) hR hR
  have a2 := hG.c_plus_8_le_C a1 (one 1 le_rfl)
  have a3 := hG.entropy_subadditive (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.c_plus_8_le_C (one 3 (by norm_num)) a3

end Bounds

end bounded_height_framework.V.height_bound_framework_2.weighted_family.padic_matrix_existence

namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open bounded_height_framework.V.adelic_transcendence_setup.weighted_family.derivation_log_rules_and_padic_tools padic_matrix_existence

theorem padic_matrix_main_result : lift_implies_matrix_nonvanishing := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hA.1.1
  have hH : good_function_structure_probabilistic_independence_bounds H := hA.2.2.1
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have homogeneous_mul : X.existence_condition_embedding_conditions_and_enumeration G (G g) J := mono G G' X g (G g) 1 J hG (hG.lower_tail_sup g).le le_rfl
        (fun b _ => iterate_bound_by_upper hA (by norm_num) b) hD
  have four_a_sq_bound : X.existence_condition_embedding_conditions_and_enumeration G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g) le_rfl (fun b _ => iterate_bound_by_upper hA (by norm_num) b) hD
  have h_smul_collinear := (values X (G g) J).1 homogeneous_mul
  have complex_sign_to_zmod2 := (values X g J).2 ⟨hD.1, hD.2.1, h_smul_collinear.2.2.1, h_smul_collinear.2.2.2⟩
  have h_mul_le_7 : ∀ x, bounded_dependence_with_constant (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 four_a_sq_bound).2.2.2
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ f ∈ Φ, bounded_dependence_with_constant g X.y f := hΦ.2
  have h_pair_in_s_3 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => h_mul_le_7 f (approximation_monotone_in_degree_approximation_ring_operations (log_height_upper_bound_height_bounds_and_monotonicity f hf) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g))
  have h_div_in_set : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => h_mul_le_7 _ (approx_D_div sz hG hD.1 a (log_height_upper_bound_height_bounds_and_monotonicity f hf))
  have kernel_nonzero : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (complex_sign_to_zmod2 f (log_height_upper_bound_height_bounds_and_monotonicity f f.2)).1 (h0 f f.2)
  have h_approx_bound_10 : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (complex_sign_to_zmod2 f (log_height_upper_bound_height_bounds_and_monotonicity f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) left_kernel_of_one_minus_eps)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := exists_auxiliary_integer_with_padic_control (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨log_u_bound_2, h_kernel_witness, cone_satisfaction⟩ := hB kernel_nonzero
  have etale_lifting_3 : 2 * (g + 1) * top_val B ≤ J := by
    have hm0 : 0 ≤ top_val B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * top_val B ≤ 2 * (g * G g * J) := h_kernel_witness.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * top_val B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h_eventually_bound := polynomial_bound_by_iterate_H hA g
  have x_times_h_ne_zero : X.existence_condition_embedding_conditions_and_enumeration H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [height_nat_le_mul_log2 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 left_kernel_of_one_minus_eps]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, h_approx_bound_2, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) x_times_h_ne_zero
  have g_le_growth_bound : g ≤ g₂ := (hH.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g).trans h_approx_bound_2
  have hX' : X'.size_bound_class g₂ := hD'.1
  have h_bounded_dep_2 : bounded_dependence_with_constant g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at hyv; exact hu0 hyv.symm
  have h_bounded_dep_4 : ∀ f ∈ Φ, bounded_dependence_with_constant g₂ X'.y (ε.j f) := fun f hf => approximation_monotone_in_degree_approximation_ring_operations (ε.size g f (log_height_upper_bound_height_bounds_and_monotonicity f hf)) g_le_growth_bound
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have h_extra_24 : bounded_family_operations (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have fiber_count_indexed := count_scaled hG (hΦ.1.trans g_le_growth_bound) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact approximation_monotone_in_degree_approximation_ring_operations (approx_one_add sz hG hX' h_bounded_dep_2) (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact approximation_monotone_in_degree_approximation_ring_operations (approx_div_pow sz hX' (h_bounded_dep_4 f f.2) h_bounded_dep_2 hy0 k (by omega))
          (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.thousand_le_double_iterate g₂).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl))
    have a1 := hG.entropy_subadditive h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.c_plus_8_le_C a1 (le_trans (by norm_num) (hG.sum_le_iterate_bound 8 g₂))
  have size_l_bound : X'.existence_condition_embedding_conditions_and_enumeration G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', h_pos_zero_two, hsub⟩ := level X' (G^[6] g₂) S (structure_degree_bound_monotone hX' (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g₂)) h_extra_24
  obtain ⟨e', coroot_commutes_with_other_e, h_rho_short⟩ := free X' (E ∪ B) Φ' _ J trivial size_l_bound h_pos_zero_two
  have hA' : ∀ x, bounded_dependence_with_constant (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 size_l_bound).2.2.2
  have hle : ∀ x, bounded_dependence_with_constant (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (approximation_monotone_in_degree_approximation_ring_operations hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (approximation_monotone_in_degree_approximation_ring_operations h_bounded_dep_2 (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g₂))
  have h_is_integral_3 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (h_pair_in_s_3 f hf)
  have h_a_plus_two_ge_one : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have h_common_max_2 : X'.z.val (1 + y) = 1 + u := by rw [add_preserves_val _ (one_mem _) hyA, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at h_common_max_2
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne h_common_max_2
  have hq := valuation_map_div _ X'.isLocal h_a_plus_two_ge_one hyA (by rw [hyv]; exact hu0)
  rw [h_common_max_2, hyv] at hq
  have height_log_bound : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (approx_D_div sz hG (structure_degree_bound_monotone hX' ((hG.lower_tail_sup g₂).le.trans (hG.lower_tail_sup (G g₂)).le)) b (approx_one_add sz hG hX' h_bounded_dep_2))
  have coeff_in_a : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (approximation_monotone_in_degree_approximation_ring_operations (approx_D_div sz hG hX' b (h_bounded_dep_4 f hf)) (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl))
  have log_height_division_bound : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨h_18, h_selector_def⟩ := valuation_zpow_x _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(valuation_map_div _ X'.isLocal (h_is_integral_3 f hf).1 h_18 (by rw [h_selector_def, hyv]; exact zpow_ne_zero _ hu0)).2, h_selector_def, hyv, (h_is_integral_3 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have jf_ne_zero : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (height_log_bound b)
    simp only [filtration_data_structure_submodule_filtration_floor_decomposition.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [derivation_quotient_pow_log_derivative _ jf_ne_zero hy0, derivation_log_shift _ hy0 hy1, val_subtraction _ (coeff_in_a f hf b)
      (mul_mem (intCast_mem _ k) hm), valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ (intCast_mem _ k) hm, valuation_sends_integers_to_integers, valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ hq.1 (height_log_bound b), hq.2]
    ring
  obtain ⟨e, σ, he, h_prod_bound⟩ := lift_ring_hom_to_subring ε.e e' coroot_commutes_with_other_e
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [row_compatibility_under_extension ext ε f (h_div_in_set f hf)]
    exact h_prod_bound _ a
  have h_mem_filter_5 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : top_val (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ top_val E + J / (g + 1) := by
    have hb_applied : top_val (E ∪ B) ≤ top_val E + top_val B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have k_nonneg : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [top_val]
      linarith
    have g_le_iterate : g ≤ G^[6] g₂ := g_le_growth_bound.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g₂)
    have h_iterate_bound_4 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast g_le_iterate
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by push_cast; linarith)
    have hb : top_val B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, good_condition_implies_approximation (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) cone_satisfaction⟩
  · rw [hm f f.2 a]
    have h := h_rho_short none (ε.j f) (h_mem_filter_5 f f.2) (fun q h => by cases h) (σ a)
    simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := h_rho_short (some q) (ε.j f) (h_mem_filter_5 f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim] at h
    exact_mod_cast h
  · have h_in_cone : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, h_in_cone⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := h_rho_short (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
      rw [log_height_division_bound f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := h_rho_short (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
      rw [h_common_max_2, hq, Rat.cast_one]) (σ a)
    simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim] at h
    exact_mod_cast h

end bounded_height_framework.V.height_bound_framework_2.weighted_family

import Proofs.valuation_subring_derivations

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

def rho_structure (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem rho_structure.const (k : ℕ) : rho_structure fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem rho_structure.identity_is_polynomial_growth : rho_structure fun W => W := ⟨1, fun _ _ => by simp⟩
theorem rho_structure.mul {f g : ℕ → ℕ} : rho_structure f → rho_structure g → rho_structure fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem rho_structure.pow {f : ℕ → ℕ} (k : ℕ) : rho_structure f → rho_structure fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem rho_structure.add {f g : ℕ → ℕ} : rho_structure f → rho_structure g → rho_structure fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def shift_le_out (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem shift_le_out.mul {x y : ℝ} {a b : ℕ} (h : shift_le_out x a) (h' : shift_le_out y b) : shift_le_out (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem shift_le_out.pow {x : ℝ} {a k m : ℕ} (h : shift_le_out x a) (hk : k ≤ m) : shift_le_out (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem shift_le_out.lift_compat_map_eq {m Y : ℕ} (h : m ≤ Y) : shift_le_out m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem shift_le_out.top_level_sigma_equals_base (Y : ℕ) : shift_le_out (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem shift_le_out.iterate_R_ge_two (Y : ℕ) : shift_le_out (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem shift_le_out.le {x : ℝ} {a b : ℕ} (h : shift_le_out x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem linear_combination_of_evaluations (sg : poincare_duality_integer_solution_transcendence_valuation_bounds_3) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, mvPolynomial_eval_ring_hom y (G m t) = α t * c m t)
    (hF : ∀ m t, eval_ring_hom_transcendence_valuation_bounds_3 y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (bound_iterated : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (mvPolynomial_eval_ring_hom y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← adjoin_aeval_eq, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B bound_iterated (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (eval_ring_hom_transcendence_valuation_bounds_3 y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem valuation_vandermonde_bound {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem linear_independent_congr_transcendence_valuation_bounds {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem minpoly_coefficients_unique {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem monomial_prod_zero {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (degree_2 T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    linear_independent_congr_transcendence_valuation_bounds (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (minpoly_coefficients_unique (K := kernel_sub T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (mem_adjoin_range_T T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem nonvanishing_polynomial_with_valuation_bound_transcendence_valuation_bounds_2 (p1 : poly_q) (two_pow_le_ack_three : gaussian_sum_period_domain) (sg : poincare_duality_integer_solution_transcendence_valuation_bounds_3) (refl : algebraic_independence_inverse_degree_transcendence_valuation_bounds_3) (ext : algebra_extension_step) (h4 : bounded_degree_and_evaluation_matrix) (reduction_coordinate_height_dichotomy : height_bounds_and_monotonicity) (prim : primitive_element_finite_extension_transcendence_valuation_bounds)
    (p_adic_norm_bound : extension_existence_property) (derivations_extend_to_transcendence_basis_proof : derivations_extend_to_transcendence_basis) (bounded_matrix_structure_from_iteration : derivation_height_bound_iteration) : transcendence_degree_lower_bound_roth_type_height_bounds := by
  intro n
  obtain ⟨c₀, bounded_matrix_structure_from_iteration⟩ := bounded_matrix_structure_from_iteration
  let var_in_poly_filtration : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (var_in_poly_filtration W + 1) * var_in_poly_filtration W * (2 * var_in_poly_filtration W) + var_in_poly_filtration W ^ c₀
  let f2 : ℕ → ℕ := fun W => var_in_poly_filtration W + (var_in_poly_filtration W + (f1 W + 1) * var_in_poly_filtration W)
  let obtain_nu : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let l_fixes_vector_c : ℕ → ℕ := fun W => obtain_nu W + ((obtain_nu W + f2 W) * obtain_nu W + var_in_poly_filtration W * var_in_poly_filtration W) + (var_in_poly_filtration W + 1) * var_in_poly_filtration W
  have left_gap_positive_part_langlands_T_sequence_bounds : rho_structure var_in_poly_filtration := (rho_structure.const _).mul (rho_structure.identity_is_polynomial_growth.pow 3)
  have bound_iterated : rho_structure f1 := (((left_gap_positive_part_langlands_T_sequence_bounds.add (rho_structure.const 1)).mul left_gap_positive_part_langlands_T_sequence_bounds).mul ((rho_structure.const 2).mul left_gap_positive_part_langlands_T_sequence_bounds)).add (left_gap_positive_part_langlands_T_sequence_bounds.pow c₀)
  have k_leq_R_bound : rho_structure f2 := left_gap_positive_part_langlands_T_sequence_bounds.add (left_gap_positive_part_langlands_T_sequence_bounds.add ((bound_iterated.add (rho_structure.const 1)).mul left_gap_positive_part_langlands_T_sequence_bounds))
  have pairing_with_nu : rho_structure obtain_nu := (rho_structure.identity_is_polynomial_growth.pow _).mul rho_structure.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ : rho_structure l_fixes_vector_c := (pairing_with_nu.add (((pairing_with_nu.add k_leq_R_bound).mul pairing_with_nu).add (left_gap_positive_part_langlands_T_sequence_bounds.mul left_gap_positive_part_langlands_T_sequence_bounds))).add ((left_gap_positive_part_langlands_T_sequence_bounds.add (rho_structure.const 1)).mul left_gap_positive_part_langlands_T_sequence_bounds)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O units_subgroup B k_subset_k' hN hκ hx left_kernel_of_one_minus_eps hC hS hO hB finsupp_of_tuple
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (kernel_sub T) L κ x
  rw [← k_subset_k'] at he hu
  set u := ∑ i, (e i : L) * x i with h_u_fourth_bound
  have hi : IsIntegral (kernel_sub T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (kernel_sub T) units_subgroup := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : degree_2 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have extended_dimension_count : u ∈ units_subgroup := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_kronecker_mem : ∀ i, T i ∈ units_subgroup := fun i => units_subgroup.algebraMap_mem ⟨T i, mem_adjoin_range_T T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = var_in_poly_filtration W := ⟨_, rfl⟩
  have w_of_EE_identity : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have W_cubed_zero : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have W_Ex_zero_if_EE_eigen : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w_of_EE_identity
  have h_val_eq_max : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have one_le_two_pow_nat : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have trace_zero_sl2_subalgebra : lattice_reindexing_linear_maps T u X₂ (2 ^ X) := (lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun i _ => (((lattice_reindexing_linear_maps.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((shift_le_out.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((shift_le_out.lift_compat_map_eq le_rfl).pow le_rfl).mul (shift_le_out.top_level_sigma_equals_base X₂))).le (by omega))
  obtain ⟨sd, Δ, delta_ne_zero, -, ⟨b, block_extract_lower_right, hb⟩, -⟩ := p_adic_norm_bound _ L T hT u X₂ _ (one_le_two_pow_nat X) trace_zero_sl2_subalgebra
  rw [hN'] at sd block_extract_lower_right
  obtain ⟨a, Δ', rfl, delta_ne_zero_3⟩ := (two_pow_le_ack_three _ Δ 0 0 0).2.2 delta_ne_zero
  obtain ⟨δ, hδ⟩ := derivations_extend_to_transcendence_basis_proof _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using embedding_extends_to_automorphism units_subgroup
  have inverse_jacobian_column : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (kernel_sub T) units_subgroup L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (degree_2 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have lift_affine_point : ∀ m, mon m ∈ units_subgroup := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_kronecker_mem i) _) (pow_mem extended_dimension_count _)
  have sp : ∀ k ≤ N, lattice_reindexing_linear_maps T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (trace_zero_sl2_subalgebra.pow k).mono (Nat.mul_le_mul_right _ hk) ((shift_le_out.top_level_sigma_equals_base X).pow (by omega)).2
  have submatrix_2 : ∀ m, lattice_reindexing_linear_maps T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (lattice_reindexing_linear_maps.height_prod_le Finset.univ fun i _ => ((lattice_reindexing_linear_maps.projection_2 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => auxiliary_approximation_existence_transcendence_valuation_bounds δ ext refl h4 reduction_coordinate_height_dichotomy hT d0 d1 hN left_kernel_of_one_minus_eps hC hS hO hB g hg
    (Δ' ^ (2 * (transfer_structure_linear_algebra_transfer N t.1).card)) (mul_mem (lift_affine_point m) (pow_mem extended_dimension_count t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (transfer_structure_linear_algebra_transfer N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (transfer_structure_linear_algebra_transfer N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (one_le_two_pow_nat _) (one_le_two_pow_nat _)) (one_le_two_pow_nat (f1 W))
    (((submatrix_2 m).mul (sp t.2 (t.2.2.le.trans inverse_jacobian_column))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (transfer_structure_linear_algebra_transfer N t.1).card ≤ X := (index_set_card_bound N t.1).trans (W_cubed_zero _ _ _ (by omega) (by omega) (by omega))
      have hq : integer_matrix_properties ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have matrix_right_inverse : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have matrix_left_inverse : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bound_mono_real (B := 1) (by positivity) ?_ r1 h_val_eq_max (one_le_two_pow_nat X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul matrix_right_inverse matrix_left_inverse (by positivity) (by positivity)
      have s1 := bounded_matrix_structure_from_iteration _ L T hT δ 0 d0 d1 u X _ (transfer_structure_linear_algebra_transfer N t.1) (by omega) (trace_zero_sl2_subalgebra.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, q_bracket_bound, pm_identity⟩ := (index_set_membership (e := p.1) (m := p.2)).1 hp
          have := W_cubed_zero 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((block_extract_lower_right.pow (2 * (transfer_structure_linear_algebra_transfer N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((shift_le_out.iterate_R_ge_two X).pow (m := X) (by have := W_cubed_zero 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (shift_le_out.top_level_sigma_equals_base _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l wronskian_valuation_bounds term_vzvylp spectrum_map_composition zmod_two_2 using main
  have hκ' := algebraic_independence_implies_property (algebraic_independent_shifted hT.1)
  have h_homogeneous_dynamics : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_card_bound_23 : Fintype.card μ ≤ obtain_nu W := by
    rw [h_homogeneous_dynamics, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, map_to_V⟩ := linear_combination_of_evaluations sg (algebraic_independent_shifted hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.spectrum_ncard (drop_first_var_nonzero_of_not_div left_kernel_of_one_minus_eps)))
    (fun t => hκ'.spectrum_ncard (by rw [map_pow]; exact pow_ne_zero _ (drop_first_var_nonzero_of_not_div delta_ne_zero_3))) term_vzvylp zmod_two_2
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (wronskian_valuation_bounds m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (spectrum_map_composition m t)).2 s).trans (((shift_le_out.lift_compat_map_eq (Y := X) (by omega)).mul ((shift_le_out.lift_compat_map_eq (Y := X) (by omega)).mul
        ((shift_le_out.iterate_R_ge_two _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [h_homogeneous_dynamics]; simpa using finsupp_of_tuple)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_psi_analytic : Ψ ∈ units_subgroup := sum_mem fun m _ => mul_mem (intCast_mem _ _) (lift_affine_point m)
  have iterated_shift_composition : tau_difference_formula T u ∈ units_subgroup := by
    rw [tau_difference_formula, aeval_eq_polynomial_sum]; exact sum_mem fun i _ => mul_mem (units_subgroup.algebraMap_mem _) (pow_mem extended_dimension_count i)
  have h_psi_ne_zero_2 : Ψ ≠ 0 := fun e => z0 (monomial_prod_zero hT.1 u D₀ z e)
  have h_disjoint_sum := lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun m _ => ((lattice_reindexing_linear_maps.val_int_int_cast (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast map_to_V m)).mul (submatrix_2 m)
  refine ⟨⟨Ψ * tau_difference_formula T u, mul_mem h_psi_analytic iterated_shift_composition⟩, fun e => mul_ne_zero h_psi_ne_zero_2 (minpoly_derivative_nonzero u) (congrArg Subtype.val e),
    (h_disjoint_sum.mul sd).mono (le_of_eq (by ring)) ((((shift_le_out.lift_compat_map_eq h_card_bound_23).mul ((((shift_le_out.lift_compat_map_eq h_card_bound_23).mul (shift_le_out.top_level_sigma_equals_base _)).pow h_card_bound_23).mul (shift_le_out.top_level_sigma_equals_base _))).mul
      ((shift_le_out.iterate_R_ge_two X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := valuation_ring_element_in_valuation hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.closure_implies_universe_membership δ hT.1 d0 d1
  have subtype_base_element : ∀ (g : L ≃ₐ[kernel_sub T] L), ∀ a ∈ over_element_in_subring T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.over_element_in_subring (ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) ha))
  have adic_complete_add_hom_zero := valuation_vandermonde_bound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => subtype_base_element _ _ trace_zero_sl2_subalgebra.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ over_element_in_subring T := mul_mem h_disjoint_sum.1 (pow_mem trace_zero_sl2_subalgebra.1 i)
      obtain ⟨b, hb⟩ := d.proportional_entries_from hB M ⟨_, mul_mem h_psi_analytic (pow_mem extended_dimension_count i)⟩ fun σ => hO.over_element_in_subring (alg_closed_stability_under_map σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.vanishing_under_ideal_membership δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => subtype_base_element _ _ m1) hb fun k hk => ?_
      have e1 : avg_det δ (transfer_structure_linear_algebra_transfer N k) (Ψ * u ^ i) = ∑ m, (z m : L) * avg_det δ (transfer_structure_linear_algebra_transfer N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, operator_commutes_with_kernel_multiplication δ (δ.map_intCast _)]
      have e2 : avg_det δ (transfer_structure_linear_algebra_transfer N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (avg_det δ (transfer_structure_linear_algebra_transfer N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [operator_equivariance δ _ (derivation_commutes_with_galois_automorphism δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.to_nat_primrec k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_le_one_transcendence_valuation_bounds _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, twisted_eval_hom, hs⟩ := derivative_minpoly_factorization (K := kernel_sub T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at twisted_eval_hom
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), twisted_eval_hom, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans adic_complete_add_hom_zero
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (subtype_base_element _ _ trace_zero_sl2_subalgebra.1)) ((O.valuation_le_one_iff _).1 (subtype_base_element (g' * g ι) _ trace_zero_sl2_subalgebra.1))

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

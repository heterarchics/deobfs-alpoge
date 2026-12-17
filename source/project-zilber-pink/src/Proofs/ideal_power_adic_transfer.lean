import Proofs.etale_unramified_props
import Proofs.adic_derivations_lift
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
open Matrix MvPowerSeries filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
open W.matrix_determinant_and_nullspace (mono null_space_span_bound_bounded_integral_element one_point_case_split_teichmuller_lift_aggregation integrable_zero_2)

theorem is_lift_unique (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, bounded_rational_scaling B (M i j)) → (∀ i j, bounded_rational_scaling B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, bounded_rational_scaling (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x germ_valuation_axioms a b c i => ?_⟩
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := h B M M' germ_valuation_axioms a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := one_point_case_split_teichmuller_lift_aggregation (j := none) (null_space_span_bound_bounded_integral_element _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((choice_q_H_pi_bound _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine integral_monotone_bound ⟨_, v0, v2 none, (c v).1 ((choice_q_H_pi_bound v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have height_zero_real : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left germ_valuation_axioms (mul_nonneg height_zero_real height_zero_real)]

section
variable {A : Type} [CommRing A]
theorem derivation_ideal_power_drop (D : jacobian_criterion_structure A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [derivation_levi_rule]
    exact add_mem (ideal_mul_power_increments ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem exists_finsupp_linear_combination {κ : Type} [Fintype κ] (c : κ → A) (d : κ → jacobian_criterion_structure A) : ∃ D : jacobian_criterion_structure A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem mem_power_series_ideal_iff_coeff {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ irrelevant_ideal σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := mem_sub_pow (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : approx_condition_A) {d : ℕ}
def structure_main_conditions (W : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)) (a : vec_2 s.s.N ℂ) (c : Fin d → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * prime_span_is_prime j (W i) ∈ irrelevant_ideal (Fin d) ℂ ^ 3
theorem holds_bounded_approximation_and_integrality : hypothesis_structure_nonzero_weights s.H s.μ ℂ := (satisfies_rationality_condition s).map (algebraMap ℚ ℂ)
variable {s} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l} {q : sq_matrix s.s.N ℂ} {W Z : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)} {a b : vec_2 s.s.N ℂ} {c : Fin d → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ}
theorem transfer_across_rings {A B : Type} [CommRing A] [CommRing B] {u : vec_2 s.s.N A} {v : vec_2 s.s.N B} (h : main_arithmetic_geometry_results s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : main_arithmetic_geometry_results s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem weaken_filter {A : Type} [CommRing A] {u : vec_2 s.s.N A} (h : main_arithmetic_geometry_results s.H s.μ Λ u) : main_arithmetic_geometry_results s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem congruence_equiv_under_gauge_transform (hq : Lie.is_good_transform s.H.L q) (hW : main_arithmetic_geometry_results s.H s.μ ⊤ W) (one_point_weighted_sum_probabilistic_independence_bounds : main_arithmetic_geometry_results s.H s.μ ⊤ Z)
    (f : strict_weight_vanishing s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : structure_main_conditions s W a c ↔ structure_main_conditions s Z (q *ᵥ a) c := by
  have G : hypothesis_structure_nonzero_weights s.H s.μ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ) := (holds_bounded_approximation_and_integrality s).map C
  have h_norm_eq_3 : main_arithmetic_geometry_results s.H s.μ ⊤ (-Z) := transfer_across_rings one_point_weighted_sum_probabilistic_independence_bounds fun i => neg_eq_zero.2
  have h_w_le_n : main_arithmetic_geometry_results s.H s.μ ⊤ (-W) := transfer_across_rings hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have ack_monotone_add : weight_condition_and_lattice_diff s.H ⊤ k := hk ▸ bounded_mul_F (bounded_mul_F (G.ex_mul_vec_eq_id h_norm_eq_3) (map_weight_support_and_adic_conditions_3 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.ex_mul_vec_eq_id hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (prime_span_is_prime j ∘ W)) i = prime_span_is_prime j (Z i) := fun j i w => by
    have l1 : main_arithmetic_geometry_results s.H s.μ ⊤ (prime_span_is_prime j ∘ (-Z)) := transfer_across_rings h_norm_eq_3 fun i e => (congrArg (prime_span_is_prime j) e).trans (map_zero _)
    have e : k.map (prime_span_is_prime j) = ad s.H.L _ (k *ᵥ (prime_span_is_prime j ∘ W) + prime_span_is_prime j ∘ (-Z)) * k := by
      rw [L.ad_additive_adjoint_structure_constants, add_mul, ← ack_monotone_add.1.2, hk, derivation_matrix_product_levi, derivation_matrix_product_levi, exponential_map_derivation G _ h_norm_eq_3 l1, exponential_map_derivation G _ hW (transfer_across_rings hW fun i e =>
        (congrArg (prime_span_is_prime j) e).trans (map_zero _)), show (q.map C).map (prime_span_is_prime j) = 0 from Matrix.ext fun _ _ => partial_derivative_vanishes_on_constants j _,
        (G.ex_mul_vec_eq_id h_norm_eq_3).1.2, G.ex_properties h_norm_eq_3 l1]
      noncomm_ring
    have := G.e2_matrix_product (iff_nonneg.1 (cancel_2 f (bounded_det_F ack_monotone_add).isRegular (e ▸ show strict_weight_vanishing s.H s.μ (k.map (prime_span_is_prime j)) from fun a b h => (congrArg (prime_span_is_prime j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (prime_span_is_prime j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : sq_matrix _ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)} {v}, strict_weight_vanishing s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ irrelevant_ideal (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ irrelevant_ideal (Fin d) ℂ ^ 3 := fun f h i w => matvec_mem_S _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (prime_span_is_prime j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * prime_span_is_prime j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * prime_span_is_prime j (Z i) := fun i w => by
    have := G.ex_negation_inverse h_w_le_n
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, phi_mul_vec_compat]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (product_inverse_in_S f (bounded_det_F ack_monotone_add)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (bounded_det_F ack_monotone_add), one_mulVec, h3] at this

section
variable (hd : evaluate_group_homomorphism_at_point s Λ = d) (one_point_weighted_sum_probabilistic_independence_bounds : main_arithmetic_geometry_results s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd one_point_weighted_sum_probabilistic_independence_bounds inj

theorem scaled_sum_in_span {v : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)} (h : main_arithmetic_geometry_results s.H s.μ Λ v) : ∃ c : Fin d → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ, ∀ i, v i = ∑ j, c j * prime_span_is_prime j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (one_point_weighted_sum_probabilistic_independence_bounds i y)
  have u : IsUnit (of fun a j => prime_span_is_prime j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => prime_span_is_prime j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => prime_span_is_prime j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => prime_span_is_prime j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem vanishing_under_ideal_membership (edge_valuation_dichotomy : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ irrelevant_ideal (Fin d) ℂ ^ 3) {Y : vec_2 s.s.N ℂ}
    (hY : main_arithmetic_geometry_results s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : hypothesis_structure_nonzero_weights s.H s.μ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ) := (holds_bounded_approximation_and_integrality s).map C
  have box_nat : main_arithmetic_geometry_results s.H s.μ Λ (C ∘ Y : vec_2 _ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)) := transfer_across_rings hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := scaled_sum_in_span hd one_point_weighted_sum_probabilistic_independence_bounds inj (v := -(C ∘ Y)) (transfer_across_rings box_nat fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := exists_finsupp_linear_combination c prime_span_is_prime
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : vec_2 _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (has_deriv_at_smul_mul D (ex s.H (-Z)) (C ∘ b)) i
    rwa [exponential_map_derivation G D (Z := -Z) (transfer_across_rings one_point_weighted_sum_probabilistic_independence_bounds fun i => neg_eq_zero.2) (e ▸ box_nat), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, partial_derivative_vanishes_on_constants],
      mulVec_zero, add_zero, ← mulVec_mulVec, map_ad_map, phi_mul_vec_compat] at this
  have c0 : ∀ (b : vec_2 _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ irrelevant_ideal (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (phi_mul_vec_compat constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.ex_base_change, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [edge_valuation_dichotomy],
      show ex s.H (0 : vec_2 _ ℂ) = 1 by simp [ex, L.ad_zero_simultaneous_diagonalization_lie], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (mem_power_series_ideal_iff_coeff.1 h 0 (by simp)))
  have h1 := derivation_ideal_power_drop D _ h
  rw [st] at h1
  have h2 := derivation_ideal_power_drop D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem iff_exists_congruence (edge_valuation_dichotomy : ∀ i, constantCoeff (Z i) = 0) : topologically_nilpotent_approx s Λ b ↔ ∃ c, structure_main_conditions s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => vanishing_under_ideal_membership hd one_point_weighted_sum_probabilistic_independence_bounds inj edge_valuation_dichotomy ?_ (transfer_across_rings hY fun i => neg_eq_zero.2)⟩
  · refine (scaled_sum_in_span hd one_point_weighted_sum_probabilistic_independence_bounds inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : vec_2 s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (phi_mul_vec_compat τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((holds_bounded_approximation_and_integrality s).map MvPolynomial.C).ex_base_change, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (one_point_weighted_sum_probabilistic_independence_bounds a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (one_point_weighted_sum_probabilistic_independence_bounds i y).2] using h i w
end

variable (d) in
abbrev cyclic_vector_property_cartan_subalgebra_spectral := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (cyclic_vector_property_cartan_subalgebra_spectral d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev is_morphism_data := {i // s.H.wt i ⬝ᵥ s.μ = -1} × cyclic_vector_property_cartan_subalgebra_spectral d
variable (W) in
def M₁ : Matrix (is_morphism_data s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (is_morphism_data s d) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * prime_span_is_prime y.1 (W z.1.1))
def approx_const (c : Fin d × cyclic_vector_property_cartan_subalgebra_spectral d → ℂ) (j : Fin d) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ := ∑ ν : cyclic_vector_property_cartan_subalgebra_spectral d, C (c (j, ν)) * monomial ν.1 1
theorem cond_equiv_matrix_vec_eq {c} : structure_main_conditions s W a (approx_const c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [structure_main_conditions, mem_power_series_ideal_iff_coeff, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, approx_const, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem exists_preimage_equiv (c : Fin d → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ) : ∃ c', ∀ (W : vec_2 s.s.N _) a, structure_main_conditions s W a c → structure_main_conditions s W a (approx_const c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (prime_span_is_prime j (W i)) _
    (show c j - approx_const (fun y => coeff y.2.1 (c y.1)) j ∈ _ from mem_power_series_ideal_iff_coeff.2 fun ν e => by
      rw [map_sub, approx_const, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling X ((W i).coeff ν)) →
    (∀ i j, bounded_rational_scaling (X ^ c) (M₁ W i j)) ∧ ∀ i j, bounded_rational_scaling (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × vec_2 s.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : special_element_data (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := special_element_data.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (bounded_subring_monotone (Nat.le_succ 3) (a x))
  have e : matrix_entries_in_subalgebra_galois_analytic_approximation (intertwining_matrix_structure_galois_transfer_and_transition_matrices (Fin d) (symplectic_change_of_basis hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (one_matrix_family_in_set x y) (b x y)) (mul_mem (unit_inverse_in_unit_ball hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((holds_bounded_approximation_and_integrality s).map C).iterate_R_ge_two)) (b.mul b x y))
  obtain ⟨c, hc⟩ := equiv_extension_preserves_injectivity hX (fun (z : is_morphism_data s d × (Fin s.s.N ⊕ Fin d × cyclic_vector_property_cartan_subalgebra_spectral d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (monomial_in_bounded_subring y.2.1 (one_mem _)) (pderiv_preserves_bounded_subring y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem integrality_bound_from_object : linear_relation_integrality_bound := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d)
  choose K' hK' using fun d => is_lift_unique (is_morphism_data s d ⊕ is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z span_of_pair hq hW one_point_weighted_sum_probabilistic_independence_bounds h0 inj f hW' => ?_⟩
  have n1 : c (evaluate_group_homomorphism_at_point s Λ) + K (evaluate_group_homomorphism_at_point s Λ) + K' (evaluate_group_homomorphism_at_point s Λ) ≤ n :=
    hn ⟨evaluate_group_homomorphism_at_point s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have span_of_bilinear_pair : 1 ≤ X := by linarith
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ k : ℕ, c (evaluate_group_homomorphism_at_point s Λ) + k ≤ n → k * X ^ c (evaluate_group_homomorphism_at_point s Λ) ≤ X ^ n := fun k h => by
    linarith [nat_poly_bound_growth_bound_predicates span_of_pair k (c (evaluate_group_homomorphism_at_point s Λ)), pow_le_pow_right₀ span_of_bilinear_pair h]
  have t1 := fun a c => congruence_equiv_under_gauge_transform (a := a) (c := c) hq hW (weaken_filter one_point_weighted_sum_probabilistic_independence_bounds) f
  have t2 := fun b => iff_exists_congruence (b := b) rfl one_point_weighted_sum_probabilistic_independence_bounds inj fun i => (h0 i).2
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hc _ X W span_of_pair hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, choice_q_H_pi_bound⟩ := hK _ _ _ _ (one_le_pow₀ span_of_bilinear_pair) w_of_EE_identity w_of_WEx_identity
    refine ⟨L, fun i j => integral_of_nonneg_bound (mono (l1 i j) (extract_witness_from_existential_bounded_field_degree_framework _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← choice_q_H_pi_bound, ← cond_equiv_matrix_vec_eq, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_preimage_equiv c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := hc _ X Z span_of_pair hZ'
  have q0 : bounded_rational_scaling (X ^ c (evaluate_group_homomorphism_at_point s Λ)) 0 := integral_of_nonneg_bound integrable_zero_2 (by positivity)
  refine integral_monotone_bound (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ span_of_bilinear_pair) ?_ ?_ (fun u => ?_) i) (extract_witness_from_existential_bounded_field_degree_framework _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w_of_EE_identity _ _, q0, q0, integer_matrix_one _ _]
  · rintro (r | r) a
    exacts [w_of_WEx_identity _ _, total_scale _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← cond_equiv_matrix_vec_eq]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => vanishing_under_ideal_membership rfl one_point_weighted_sum_probabilistic_independence_bounds inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_preimage_equiv c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion

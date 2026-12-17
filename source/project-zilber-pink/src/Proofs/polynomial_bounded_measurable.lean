import Proofs.rational_matrix_clearable
import Proofs.valuation_height_bounds_4
import Proofs.automorphism_specialization
import Proofs.automorphism_extension
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def e7_structure (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace e7_structure
variable {f f' : ℝ → ℝ}
theorem const (a : ℕ) : e7_structure fun _ => a := ⟨a, fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩⟩
theorem one_2 : e7_structure fun _ => 1 := by simpa using const 1
theorem iterate_R_ge_two : e7_structure fun _ => 2 := by simpa using const 2
theorem identity_is_polynomial_growth : e7_structure fun A => A := ⟨1, fun A h => ⟨by linarith, by simp⟩⟩
theorem mul (h : e7_structure f) (h' : e7_structure f') : e7_structure fun A => f A * f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun A hA => ⟨mul_nonneg (h A hA).1 (h' A hA).1, by
    rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩⟩
theorem add (h : e7_structure f) (h' : e7_structure f') : e7_structure fun A => f A + f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun A hA => ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : e7_structure f) (n : ℕ) : e7_structure fun A => f A ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun A hA => ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩⟩
end e7_structure

theorem and_of_null_sets {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem subset_of_null_is_null {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : ∀ M, 0 < M → P M → Q M) : chain_threshold_structure Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem infinitely_many_finite_pi (P : ℕ → ℕ → Prop) (n : ℕ) (h : ∀ a < n, chain_threshold_structure (P a)) : chain_threshold_structure fun M => ∀ a < n, P a M := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    exact subset_of_null_is_null (and_of_null_sets (ih fun a ha => h a (Nat.lt_succ_of_lt ha)) (h n n.lt_succ_self)) fun M _ x a ha =>
      (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (x.1 a) fun e => e ▸ x.2
theorem ex_norm_bounded (f : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ a ≤ n, f a ≤ c := ⟨∑ a ∈ Finset.range (n + 1), f a, fun _ ha =>
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))⟩

theorem factorial_le_f : bilinear_form_shift_operator.solve_linear_system := bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque
theorem product_sum_eval (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] : NumberField k := NumberField.of_module_finite ℚ k
theorem nat_find_le_bound {k k' : vector_field_and_frame_conditions} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
theorem integrality_transfer_through_injective_map (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {x : ℂ} (h : x ∈ k) : IsAlgebraic ℚ x :=
  IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨x, h⟩ : k))
theorem adjoin_map_mem_subalgebra (σ : ℂ ≃+* ℂ) {s : Set ℂ} {k : vector_field_and_frame_conditions} (h : ∀ a ∈ s, σ a ∈ k) :
    ∀ a ∈ IntermediateField.adjoin ℚ s, σ a ∈ k := fun _ ha =>
  IntermediateField.adjoin_le_iff (T := k.comap (σ : ℂ →+* ℂ).toRatAlgHom).2 h ha
theorem ring_equiv_agree_on_adjoin (σ σ' : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ a ∈ s, σ a = σ' a) : ∀ a ∈ IntermediateField.adjoin ℚ s, σ a = σ' a :=
  fun _ ha => IntermediateField.adjoin_le_iff (T := ((σ : ℂ →+* ℂ).eqLocusField (σ' : ℂ →+* ℂ)).toIntermediateField
    fun q => by simp [RingHom.mem_eqLocusField]).2 h ha

theorem finsupp_of_tuple {k k' : vector_field_and_frame_conditions} (h : k ≤ k') [FiniteDimensional ℚ k'] {κ : Type} (x : κ → k') {E : ℝ}
    (hE : (Module.finrank ℚ k' : ℝ) ≤ E * Module.finrank ℚ k) : ∃ S : Finset (κ → ℂ), (S.card : ℝ) ≤ E ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S := by
  classical
  have := nat_find_le_bound h
  have a : FiniteDimensional ℚ (IntermediateField.extendScalars h) := ‹FiniteDimensional ℚ k'›
  have b : FiniteDimensional k (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have c : Module.finrank ℚ k * Module.finrank k (IntermediateField.extendScalars h) = Module.finrank ℚ k' :=
    Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  refine ⟨Finset.univ.image fun (φ : IntermediateField.extendScalars h →ₐ[k] ℂ) i => φ ⟨x i, (x i).2⟩, ?_,
    fun σ hσ => Finset.mem_image.2 ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap _ ℂ), fun a => hσ a a.2⟩, Finset.mem_univ _, rfl⟩⟩
  refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (AlgHom.card k _ ℂ).le)) ?_
  rw [← c, Nat.cast_mul, mul_comm] at hE
  exact le_of_mul_le_mul_right hE (Nat.cast_pos.2 Module.finrank_pos)

theorem continuous_equiv_symm_preserves {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) : valuation_ring_contraction O σ.symm := by
  intro a ha hO
  obtain ⟨b, rfl⟩ := σ.surjective a
  have hb : IsAlgebraic ℚ b := by simpa using ha.algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine h b hb (by_contra fun n => ?_)
  have index_three : b ≠ 0 := by rintro rfl; exact n (zero_mem O)
  have l : O.valuation b⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr n
  have := O.valuation.map_add_lt (h _ hb.inv ((O.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_inv₀, inv_inv] at this
  exact this.elim (inv_ne_zero ((map_ne_zero σ).2 index_three)) fun x => x hO

theorem sigma_fixes_root_of_unity {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {M : ℕ} (M0 : 0 < M) (z_sub_x_ne_zero : 8 ∣ M)
    (v : O.valuation (M : ℂ) = 1) : σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M := by
  obtain ⟨a, ha⟩ := z_sub_x_ne_zero
  refine number_theoretic_transfer.height_bound_thue_siegel.automorphism_fixes_root_of_unity_height_bound_thue_siegel (n := M ^ 3) h (by rw [Nat.cast_pow, map_pow, v, one_pow]) ?_
  rw [show M ^ 3 = 8 * M ^ 2 * a by rw [pow_succ]; nth_rewrite 2 [ha]; ring, pow_mul]
  exact (congrArg (· ^ a) (number_theoretic_transfer.height_bound_thue_siegel.exp_one_over_8M2_pow_identity M0).1).trans (one_pow a)
theorem sigma_fixes_gauss_sum {σ : ℂ ≃+* ℂ} {M : ℕ} (M0 : 0 < M) (h : σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M) : σ (matrix_quadratic_form_bounds.epsilon_M M) = matrix_quadratic_form_bounds.epsilon_M M := by
  rw [← (number_theoretic_transfer.height_bound_thue_siegel.exp_one_over_8M2_pow_identity M0).2, map_pow]; exact congrArg (· ^ 4) h

section
variable {κ : Type}
theorem conj_implies_same_norm {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : scaling_factor_existence y = scaling_factor_existence x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [scaling_factor_existence, mul_div_mul_left _ _ s0]
theorem conjugate_commutes_with_sigma (σ : ℂ ≃+* ℂ) (x : κ → ℂ) : scaling_factor_existence (fun i => σ (x i)) = fun i => σ (scaling_factor_existence x i) := by ext i; simp [scaling_factor_existence]
theorem same_norm_implies_conj {x y : κ → ℂ} (h : scaling_factor_existence y = scaling_factor_existence x) : valid_params_probabilistic_independence_bounds x y := by
  have z : ∀ j, y j = 0 ↔ x j = 0 := fun j => by
    have : y j / y j = x j / x j := congrFun h (j, j)
    by_cases a : x j = 0 <;> by_cases b : y j = 0 <;> simp_all
  by_cases hx : ∀ j, x j = 0
  · exact ⟨1, one_ne_zero, funext fun j => by simp [hx j, (z j).2 (hx j)]⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  have hy : y j ≠ 0 := fun e => hj ((z j).1 e)
  refine ⟨y j / x j, div_ne_zero hy hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at this ⊢
  linear_combination this
variable [Fintype κ]
theorem ht_nonneg_height_degree_bounds_3 {k : vector_field_and_frame_conditions} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem height_bound_under_sigma (h0 : quotient_ker_one_minus_sigma_mod_range) {v : κ → ℂ} (σ : ℂ ≃+* ℂ) {k k' : vector_field_and_frame_conditions} [NumberField k] [NumberField k'] {y : κ × κ → k}
    {y' : κ × κ → k'} (hy : ∀ i, (y i : ℂ) = scaling_factor_existence v i) (hy' : ∀ i, (y' i : ℂ) = σ (scaling_factor_existence v i)) {q : ℕ}
    (hq : Fintype.card κ ^ 2 ≤ q) : ht y' ≤ q * ht y := by
  rcases eq_or_ne v 0 with rfl | v0
  · have : y' = 0 := funext fun i => Subtype.ext (by simp [hy', scaling_factor_existence])
    rw [this]
    exact le_trans (by simp [ht]) (mul_nonneg (Nat.cast_nonneg q) (ht_nonneg_height_degree_bounds_3 y))
  have a := ((h0.1 κ fun i => σ (v i)).2.2.2 k' y' (fun e => v0 (funext fun i => by simpa using congrFun e i))
    (by rw [conjugate_commutes_with_sigma]; exact hy')).2
  rw [(h0.1 κ v).2.2.1] at a
  exact a.trans ((mul_le_mul_of_nonneg_left ((h0.1 κ v).2.2.2 k y v0 hy).1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (ht_nonneg_height_degree_bounds_3 y)))
end

section
variable {k : vector_field_and_frame_conditions} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {t t' : ℝ}
theorem wt_monotone (h : p_adic_condition k P t) (hQ : ∀ O, Q O → P O) (ht : t ≤ t') : p_adic_condition k Q t' := fun S hS =>
  (h S fun v boolean_component_weight => (hS v boolean_component_weight).imp fun O a => ⟨hQ O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem wt_vanishes_off_diagonal (ht : 0 ≤ t) (h : ∀ O, P O → p_adic_condition k P t) : p_adic_condition k P t := fun S hS => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, boolean_component_weight⟩
  · simpa using mul_nonneg ht (Nat.cast_nonneg _)
  · obtain ⟨O, a, -⟩ := hS v boolean_component_weight
    exact h O a S hS
theorem valuation_subring_additive (wt : flat_instance_indexed_norm_entropy_fiber) (h : p_adic_condition k P t) (h' : p_adic_condition k P' t')
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → P O ∨ P' O) : p_adic_condition k Q (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b t t') Q (by rintro (_ | _) - <;> assumption)
    fun O a b => (hQ O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  simpa using this
theorem sufficient_condition_multiplicative (wt : flat_instance_indexed_norm_entropy_fiber) {ι : Type} (s : Finset ι) (R : ι → ValuationSubring ℂ → Prop) (h : ∀ i ∈ s, p_adic_condition k (R i) t)
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, R i O) : p_adic_condition k Q (s.card * t) := by
  simpa using (wt k).1 ι s R (fun _ => t) Q h hQ
theorem sufficient_condition_with_valuation (wt : flat_instance_indexed_norm_entropy_fiber) {M : ℕ} (M0 : 0 < M) (h : p_adic_condition k (fun O => Q O ∧ O.valuation (M : ℂ) = 1) t) : p_adic_condition k Q (t + M) :=
  wt_monotone (valuation_subring_additive wt h ((wt k).2.1 M M0) fun O _ b =>
    ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt.imp (fun x => ⟨b, x⟩) _root_.id) (fun _ => _root_.id)
    (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)])
end

theorem bound_matrix_monotone {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : bounded_rational_submodule U N) (hN : N ≤ N') : bounded_rational_submodule U N' :=
  le_trans h (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 hN), c⟩)
theorem counting_function_monotone_in_k {𝔩 : Lie (g + r)} {N N' : ℕ} (h : spectral_gap_data 𝔩 N) (hN : N ≤ N') : spectral_gap_data 𝔩 N' := h.imp fun _ x => ⟨x.1,
  le_trans x.2 (Submodule.span_mono fun _ y => ⟨y.1, y.2.imp fun _ z => ⟨fun i j => (z.1 i j).trans (Int.ofNat_le.2 hN), z.2⟩⟩)⟩
theorem count_monotonicity {𝔲 : Sub r} {X X' : ℝ} {T T' : triplet_structure (g + r)} (h : lie_algebra_approximation_property 𝔲 X T T') (hX : X ≤ X') : lie_algebra_approximation_property 𝔲 X' T T' :=
  let ⟨q, N, a, b⟩ := h
  ⟨q, N, a.trans hX, b⟩
theorem relation_implies_nonneg {𝔲 : Sub r} {X : ℝ} {T T' : triplet_structure (g + r)} (h : lie_algebra_approximation_property 𝔲 X T T') : 0 ≤ X :=
  let ⟨_, N, a, _⟩ := h
  (Nat.cast_nonneg N).trans a
theorem nat_relation_monotone_in_bound {𝔲 : Sub r} {B B' : ℕ} {T : triplet_structure (g + r)} (h : exists_nontrivial_section_with_bound 𝔲 B T) (hB : B ≤ B') : exists_nontrivial_section_with_bound 𝔲 B' T :=
  let ⟨n, a, b, c, d⟩ := h
  ⟨n, a, b, c, counting_function_monotone_in_k d hB⟩
theorem relation_monotone_in_real_arg {X X' : ℝ} {T : triplet_structure (g + r)} (h : bounded_by_X X T) (hX : X ≤ X') : bounded_by_X X' T :=
  let ⟨γ, N, a, b, c⟩ := h
  ⟨γ, N, a, b.trans hX, c⟩
theorem property_closed_under_sup {𝔲 𝔳 : Sub r} (h : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h' : automorphic_data_structure_automorphic_equivariance_bounds 𝔳) : automorphic_data_structure_automorphic_equivariance_bounds (𝔲 ⊔ 𝔳) := fun S hS => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
  exact (h a ha).add (h' b hb)
end theta_series_lie_algebra.derivation_eval_structure

import Proofs.trace_z_transform_lie
import Proofs.equivariant_homomorphism
import Proofs.admissible_ring_torsion

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open p_adic_galois_framework (hermitian_complex_structure structure_special_element_closure_congruence)
open expressible_by_small_shifted_circuit (stabilizer_of_coloring)
variable {n m : ℕ} {D D₁ : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem exists_intermediate_set (h : y ∈ D.X) : ∃ U, D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.shift_deriv (D.minimal_sub_object y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ real_span_lie (D.minimal_sub_object y) ⊓ D.pp y ≤ real_span_lie U ∧ ∀ V, D.Sub V → real_span_lie (D.minimal_sub_object y) ⊓ D.pp y ≤ real_span_lie V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ real_span_lie (D.minimal_sub_object y) ⊓ D.pp y ≤ real_span_lie V}, sub_sInf fun _ => And.left, fun _ c => mem_real_span_sInf.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (projection_satisfies_relation h).2.1 inf_le_left
  have c : ∀ x ∈ D.minimal_sub_object y, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie U := fun x k => a ⟨(strong_implies_weak_condition (projection_satisfies_relation h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ transfer_structure_congruence.commutator_set D (D.minimal_sub_object y) U ↔ ∀ x ∈ D.minimal_sub_object y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [transfer_structure_congruence.commutator_set, ad_antisymmetric_simultaneous_diagonalization_lie w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.minimal_sub_object y ≤ transfer_structure_congruence.commutator_set D (D.minimal_sub_object y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, toR_mem_span_toR.2 fun φ => (e _).2 fun z q =>
    ad_map_linear_eq φ y z ▸ toR_mem_span_toR.1 (c z q) φ⟩) k) x' k'
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem span_of_algebra_map_image {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → sq_matrix n ℤ} {v : ℕ → sq_matrix m ℤ} {a : sq_matrix n ℤ_[l]} {b : sq_matrix m ℤ_[l]} {α β}
    (h : canonical_submodule_pair u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    reduce_mod_p_to_complex j b * le_pow_base_bound α = le_pow_base_bound β * reduce_mod_p_to_complex j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • le_pow_base_bound α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem polynomial_substitution_lemma (Q : hermitian_complex_structure m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : sq_matrix n ℂ, e_map_i_idempotent Q' g = e_map_i_idempotent Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem complement_mul_mu {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem mul_integral_extension_automorphism_4 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rank_commutes_with_real_vector_mapping (α : Matrix (Fin m) (Fin n) ℚ) (y : vec_2 n ℝ) : le_pow_base_bound α *ᵥ filter_mul_step y = filter_mul_step (map_to_real_x α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, unit_conjugate, map_to_real_x]))
theorem error_bound_for_injective_evaluation {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : vec_2 D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : vec_2 D₁.n ℂ} (a : ad_cubed_eq_ad D.L (φ *ᵥ x + c)) (k : compatible_data (commutator_x D₁.L ℂ) x x') : ∃ l : List (vec_2 D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ is_good_transform D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, commutator_x D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ commutator_x D₁.L ℂ a b := fun a b => by
    rw [commutator_x, commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie _ c, ad_self_zero]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := i
    obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := map_submodule_by_linear (y := φ *ᵥ q + c) (bracket_equivalence_preserves_nilpotent_trace (real_matrix_conjugation_identity (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨integer_matrix_one.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, total_scale⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (e2_product_nilpotent total_scale)).mul choice_q_H_pi_bound.1, (nilpotent_adjugate_in_group total_scale).mul choice_q_H_pi_bound.2⟩, (mulVec_mulVec _ _ _).symm.trans (m_divisible_by_three ▸ power_p_minus_one_in_closure.symm)⟩

theorem main_theorem_conjugation_vanishing : main_theorem_statement_lie_algebra_padic_definitions := fun _ _ to_function tower_one_lower_bound _ structural_property_under_many_hypotheses matrix_eval_at_one hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, double_submodule_via_product⟩ := exists_intermediate_set hk.1
  obtain ⟨D₁, φ, nat_literal_bound, i, rfl⟩ := structural_property_under_many_hypotheses.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, cancellation_mod_three⟩, m, tensor_extraction⟩ := hul D₁ nat_literal_bound.1
  obtain ⟨r₀, _, r2, submatrix_2⟩ := tower_one_lower_bound D' U₀ ⟨s1, E, p, s2, cancellation_mod_three⟩
  have y0_in_domain_X := ho.2 _ nat_literal_bound.1.1.1
  obtain ⟨a1, a2⟩ := structural_property_under_many_hypotheses.2 D₁ D (S.C _) (S.C _) φ _ y nat_literal_bound
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := structural_property_under_many_hypotheses.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨nat_literal_bound.1, y0_in_domain_X, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← coe_matrix_vecMul_commute, mulVec_mulVec, mulVec_mulVec, hom_equivariance_of_ad ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, choice_q_H_pi_bound, h2⟩ := (a_le_t_minus_invR_times_J_with_Q k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (submatrix_2 _ y0_in_domain_X (span_rational_comap_iff.1 (toR_mem_span_toR.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, bound_iterated, -⟩ := matrix_eval_at_one D _ k y l hk
  obtain ⟨ρ₁, k_leq_R_bound, -⟩ := matrix_eval_at_one D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := complement_mul_mu i
  obtain ⟨β, e2⟩ := complement_mul_mu i'
  replace e2 := (mul_integral_extension_automorphism_4 _ _).symm.trans ((congrArg le_pow_base_bound e2).trans one_integral_extension_automorphism)
  have hα : ∀ x, le_pow_base_bound α * ad D₁.L ℂ x = ad D'.L ℂ (le_pow_base_bound α *ᵥ x) * le_pow_base_bound α := ad_intertwining_map (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, le_pow_base_bound φ * ad D₁.L ℂ x = ad D.L ℂ (le_pow_base_bound φ *ᵥ x) * le_pow_base_bound φ := ad_intertwining_map (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (nat_literal_bound.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, stabilizer_of_coloring k₂ σ → structure_special_element_closure_congruence (S.C D') σ _ _ a → reduce_mod_p_to_complex j a * le_pow_base_bound α = le_pow_base_bound α * reduce_mod_p_to_complex j (ρ₁ σ) ∧ reduce_mod_p_to_complex j (ρ σ) * le_pow_base_bound φ = le_pow_base_bound φ * reduce_mod_p_to_complex j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, q_bracket_bound⟩ := ((k_leq_R_bound σ fun z h => f z (choice_q_H_pi_bound h)).1 _).2 rfl
      let ⟨_, p2, pm_identity⟩ := ((bound_iterated σ fun z h => f z (choice_q_H_pi_bound (l1 h))).1 _).2 rfl
      ⟨span_of_algebra_map_image j (a3 _ _ _ p1 p) q_bracket_bound q, span_of_algebra_map_image j (a1 _ _ _ p1 p2) q_bracket_bound pm_identity⟩
  have lin : ∀ X Y Z : sq_matrix D'.n ℂ, (∀ σ a, stabilizer_of_coloring k₂ σ → structure_special_element_closure_congruence (S.C D') σ _ _ a → X * reduce_mod_p_to_complex j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * over_implies (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := polynomial_substitution_lemma (.X (a, b) - .C (Z a b)) X Y
        simpa [e_map_i_idempotent, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [e_map_i_idempotent]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show over_implies _ 2 - over_implies _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [over_implies, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * le_pow_base_bound α = le_pow_base_bound α * (le_pow_base_bound β * ad D'.L ℂ h' * le_pow_base_bound α) := by
    have := congrArg (· * le_pow_base_bound α) (lin (1 - le_pow_base_bound α * le_pow_base_bound β) (le_pow_base_bound α * le_pow_base_bound β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (le_pow_base_bound α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (le_pow_base_bound β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, paired_weight_bracket_h_e_o⟩ := derivation_is_inner_simultaneous_diagonalization_lie D₁.mem (δ := le_pow_base_bound β * ad D'.L ℂ h' * le_pow_base_bound α) fun x => by
    generalize le_pow_base_bound β * ad D'.L ℂ h' * le_pow_base_bound α = δ at n1
    have : le_pow_base_bound α * ad D₁.L ℂ (δ *ᵥ x) = le_pow_base_bound α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (le_pow_base_bound β * ·) this
  rw [paired_weight_bracket_h_e_o] at n1
  have c := tensor_extraction _ h h' (rank_commutes_with_real_vector_mapping α _ ▸ adjoint_preserves_membership (connectedComponentIn_subset _ _ y0_in_domain_X)) (rank_commutes_with_real_vector_mapping α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((span_rational_characterization
      (U := D'.exists_commute (LinearMap.range α.mulVecLin))).2 fun f => mem_iff_ad_zero.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : vec_2 D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, cast_vec_int_to_rat] using congrFun e s
      have hB := mem_span_iff_ad_zero.1 (coe_mem_real_span (e ▸ Submodule.smul_mem _ _ a : cast_vec_int_to_rat B ∈ _)) (map_to_real_x α *ᵥ D₁.y₀)
        (span_rational_comap_iff.1 (toR_mem_span_toR.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (le_pow_base_bound (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (span_of_algebra_map_image j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N triangular_action_conditions s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using to_function D' _ σ _ w p B hB N s triangular_action_conditions⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = le_pow_base_bound (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (filter_mul_step y - le_pow_base_bound φ *ᵥ filter_mul_step D₁.y₀) * le_pow_base_bound φ = 0 := by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, ← hφ, filter_mul_step, filter_mul_step, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.mul_smul,
      ad_complex_lifts_real, ad_complex_lifts_real, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, int_to_rat_coe, map_to_real_x, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (nat_literal_bound.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := error_bound_for_injective_evaluation (φ := le_pow_base_bound φ) hφ z (by rw [add_sub_cancel]; exact adjoint_preserves_membership (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at W_cubed_zero
  refine ⟨_, w.get, _, fun s => (w_of_EE_identity _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((le_pow_base_bound φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, coe_mem_real_span (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [unit_conjugate, int_to_rat_coe]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := double_submodule_via_product (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := polynomial_substitution_lemma Q (le_pow_base_bound φ * le_pow_base_bound β) (le_pow_base_bound α * le_pow_base_bound B)
  have k : ∀ {X : sq_matrix D'.n ℂ} {Y : sq_matrix D₁.n ℂ}, X * le_pow_base_bound α = le_pow_base_bound α * Y → le_pow_base_bound φ * le_pow_base_bound β * X * (le_pow_base_bound α * le_pow_base_bound B) = le_pow_base_bound φ * Y * le_pow_base_bound B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (le_pow_base_bound α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (le_pow_base_bound β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = over_implies (ad D.L ℂ (filter_mul_step y)) x by
    simp only [over_implies, data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, filter_mul_step, ad_smul_linear_bilinear_symplectic_bounds, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← intertwining_preserves_conjugation (w_of_WEx_identity.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 w_of_WEx_identity.1), W_cubed_zero, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc,
    intertwining_preserves_conjugation (B := ad D₁.L ℂ h) (by rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (intertwining_preserves_conjugation n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4]
  exact q σ _ (fun z h => f z (choice_q_H_pi_bound (l1 h))) (((bound_iterated σ fun z h => f z (choice_q_H_pi_bound (l1 h))).1 _).2 rfl)

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K

import Proofs.transcendence_basis_extension
import Proofs.transcendence_main_hypotheses

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.transcendence_basis_automorphism
open MvPolynomial almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open almost_complex_lattice_automorphic.N (section_retraction_structure monotone_predicate_le)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem up_shift_preserves_ring (s) : up T E s ∈ over_element_in_subring T := by
  rcases s with s | s
  exacts [pow_mem (T_i_in T _) E, T_i_in T _]
theorem mem_up_iff (mu_prime_at_base : 0 < E) (s) : T s ∈ over_element_in_subring (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ adjoin_power_root mu_prime_at_base (T_i_in (up T E) (.inl 0)), T_i_in (up T E) (.inr s)]
theorem automorphism_preserves_original_ring (mu_prime_at_base : 0 < E) (g : L ≃ₐ[kernel_sub (up T E)] L) (a : L) (h : a ∈ over_element_in_subring T) : g a ∈ over_element_in_subring T :=
  adjoin_membership_transfer (.id L) up_shift_preserves_ring (ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) (adjoin_membership_transfer (.id L) (mem_up_iff mu_prime_at_base) h))
theorem up_shift_is_transcendence_basis (mu_prime_at_base : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := shift_y hT fun s => subset_transcendence_valuation_bounds (mem_up_iff mu_prime_at_base s)
theorem matrix_conjugate (mu_prime_at_base : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : over_element_in_subring T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[kernel_sub (up T E)] L, ∀ b ∈ over_element_in_subring T, s (val φ b) = val φ (g b) := by
  have := (up_shift_is_transcendence_basis mu_prime_at_base hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := almost_complex_lattice_automorphic.N.galois_extension_of_ring_hom (automorphism_preserves_original_ring mu_prime_at_base) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (algebraic_independence_implies_property (up_shift_is_transcendence_basis mu_prime_at_base hT).1).integral_element_in_image_transcendence_valuation_bounds (b := k) (e ▸ mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (adjoin_membership_transfer (.id L) (mem_up_iff mu_prime_at_base) b.2))
    rw [← val_finite_eq_eval φ, ← val_finite_eq_eval (s.comp φ), ← e, ← hf]
    exact (val_phi_aeval φ up_shift_preserves_ring f).trans (.trans (by simp only [val_composition, h]) (val_phi_aeval _ up_shift_preserves_ring f).symm)
  exact ⟨g, fun b hb => by rw [for_all_F_S φ hb, for_all_F_S φ (automorphism_preserves_original_ring mu_prime_at_base g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure good_tuple_structure_polynomial_representation_and_determinant_solvers (Λ : AuxiliaryDataStructure C ζ m l Y) (c₀ : Fin (C.r 3)) (p : vec_2 D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : h_linear_dependence_transfer
  hz : is_admissible_algebraic_number C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : coeff_ratio_eq Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = root_of_unity_or_theta C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  evaluation_tuple_selector : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ over_element_in_subring T
variable {Λ : AuxiliaryDataStructure C ζ m l Y} {c₀ : Fin (C.r 3)} {p : vec_2 D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.multiplicative_action_instance (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.iterated_power_tower_bounded_height_finiteness g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => for_all_F_S _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.evaluation_tuple_selector x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.evaluation_tuple_selector _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.i_t_in_generated_ring (r) : i (t r) ∈ over_element_in_subring T := S.mon r ▸ mul_mem (pow_mem (T_i_in T _) _) (T_i_in T _)
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.N_times_i_psi_in_ring {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ over_element_in_subring T := by simpa using adjoin_membership_transfer i S.i_t_in_generated_ring (S.tow.2.2.1 ψ h)
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphism_fixes_i_t (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphism_fixes_i_psi (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ over_element_in_subring T, ∀ y ∈ over_element_in_subring T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using adjoin_membership_transfer (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.i_t_in_generated_ring r) (S.tow.2.2.1 ψ b)) (S.N_times_i_psi_in_ring b)) _
    (adjoin_membership_transfer i S.i_t_in_generated_ring d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.div_p_in_V (automorphism_power_factorization_height_bound_galois_descent : almost_complex_lattice_automorphic.N.automorphism_power_factorization_analytic_structural_axioms) (hψ : ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, proportional_entries_from (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : ramification_controlled_set T W (ν * V x) := fun O coefficient_true_branch => by
  classical
  obtain ⟨π, hπ, o⟩ := coefficient_true_branch.1
  have h_aeval_in_o : ∀ b ∈ over_element_in_subring T, b ∈ O := fun b h => (den_one_iff_int_mul _).1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (h_aeval_in_o b h)
  refine ⟨h_aeval_in_o _ (S.evaluation_tuple_selector x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (T_i_in T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, matrix_right_inverse, matrix_left_inverse, -, pair_four_eq_neg_2⟩ := automorphism_power_factorization_height_bound_galois_descent _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.shift_associativity hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (alg_equiv_fixes_T g) fun b h => hg b (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 h)
    obtain ⟨γ, hγ⟩ := S.multiplicative_action_instance (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.automorphism_fixes_i_t κ (Sum.forall.2 ⟨fun _ => matrix_right_inverse, fun _ => matrix_left_inverse _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.iterated_power_tower_bounded_height_finiteness (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (pair_four_eq_neg_2 _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (coefficient_true_branch.2 _ (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (natCast_mem _ _)) l).ne un
  have h_indep_pair_17 := divisor_valuation_is_unit (a := N) ⟨M * ν * NF, by ring⟩ u1
  have valuation_bounds_for_polynomial_evaluation : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O coefficient_true_branch ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.multiplicative_action_instance g (S.automorphism_fixes_i_psi g (fun r => by rw [S.mon]; simp [alg_equiv_fixes_T]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact almost_complex_lattice_automorphic.N.value_group_mul_lt_one (le y b) c) (fun ψ b => hg _ (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (S.N_times_i_psi_in_ring b)))
    fun ψ b => by simp [h_indep_pair_17, valuation_bounds_for_polynomial_evaluation ψ b])
  obtain ⟨O', hO⟩ := affine_set (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have psi_alpha : ∀ c, proportional_entries_from (C.θ 3) c₀ p c ≠ 0 → O'.valuation (proportional_entries_from (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← valuation_bounds_for_polynomial_evaluation ψ b, ← z, map_mul, divisor_valuation_is_unit (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (base_three_property_automorphism_valuation_transfer C).model.Z_F_family p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (divisor_valuation_is_unit (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, q_bracket_bound, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (proportional_entries_from (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (psi_alpha c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => psi_alpha c (div_ne_zero (Finset.prod_ne_zero_iff.1 pm_identity c h) S.p0)
  have := hg _ (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (S.evaluation_tuple_selector (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, divisor_valuation_is_unit (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.evaluation_tuple_selector _).1, ← (S.evaluation_tuple_selector _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def good_tuple_structure_polynomial_representation_and_determinant_solvers.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[kernel_sub (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ over_element_in_subring T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.iterated_power_tower_bounded_height_finiteness z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (automorphism_preserves_original_ring S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (automorphism_preserves_original_ring S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.unit_sum_mod_p (g : L ≃ₐ[kernel_sub (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (alg_equiv_fixes_T g (.inl 0))
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.perm_constant_on_fibers (pu : h_polynomial_valuation_bound) (hT : ∀ s, T s ∈ W) (un : ∀ x, ramification_controlled_set T W (ν * V x)) (sub_zero_one : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have scaling_factor_existence : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_of_root_of_unity W.valuation S.e0.ne' b
    have height_zero_real := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq height_zero_real).1 (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.root_of_unity_close_to_one_is_one W.valuation sub_zero_one (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one height_zero_real, map_div₀, r1, div_one]))
  have nat_poly_bound_growth_bound_predicates : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := scaling_factor_existence (by rw [← map_pow, S.unit_sum_mod_p, map_one]) (S.unit_sum_mod_p z.1) (hz.1 _ (adjoin_power_root S.e0 (S.unit_sum_mod_p z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.rho_structure.automorphism_agreeing_on_basis S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((nat_poly_bound_growth_bound_predicates y hy k).trans (.trans (congrArg (· * _) (scaling_factor_existence
      (by rw [pow_right_comm, S.unit_sum_mod_p, one_pow]) (by rw [pow_right_comm, S.unit_sum_mod_p, one_pow]) h)) (nat_poly_bound_growth_bound_predicates z hz s).symm)), fun r =>
      alg_equiv_fixes_T (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => U_injective_in_second_arg Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.evaluation_tuple_selector _).1, ← (S.evaluation_tuple_selector _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, q_bracket_bound, pm_identity, ev_negation_identity⟩ := top _ _ ne
  refine ev_negation_identity (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T)) ?_) q_bracket_bound) pm_identity)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end almost_complex_lattice_automorphic.H.transcendence_basis_automorphism

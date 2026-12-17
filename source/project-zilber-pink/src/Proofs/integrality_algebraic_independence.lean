import Proofs.bordered_det_interpolation
import Proofs.algebraic_elimination_height
import Proofs.schwarz_lemma_growth_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.eigendecomposition_data
open Matrix MvPolynomial almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar structure_ambient_group_axioms is_good_basis is_zariski_dense_subset)
variable {A κ : Type} {Y : Set A} {k k' : ℕ} {a : A → κ → ℂ} {f : A → ℂ}

def cast_vec_to_field (Y : Set A) (k : ℕ) (f : A → ℂ) : Y → Polynomial ℂ := fun y => Polynomial.X ^ k * Polynomial.C (f y)
theorem encode_triple_forward (h : W.Int Y Set.univ k f a) : IsIntegral (span_membership_set Y 1 a).range (cast_vec_to_field Y k f) :=
  let ⟨P, m, e⟩ := monic_polynomial_root_existence_weighted_homogeneous_constructions h; ⟨P.map (span_membership_set Y 1 a).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem decode_triple_to_pair (h : IsIntegral (span_membership_set Y 1 a).range (cast_vec_to_field Y k f)) : W.Int Y Set.univ k f a := by
  obtain ⟨p, hp, he⟩ := h
  choose q hq using fun m => (p.coeff m).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, Finset.sum_range] at he
  generalize p.natDegree = N at he
  have lt := Polynomial.degree_sum_fin_lt fun m : Fin N => homogeneousComponent ((N - m) * k) (q m)
  refine ⟨_, Polynomial.monic_X_pow_add lt, fun m => ⟨?_, fun _ => trivial⟩, fun y hy => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow, Polynomial.coeff_add,
      Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    refine .add ?_ (.sum _ _ _ fun i _ => ?_)
    · split_ifs with e
      exacts [by simpa [e] using isHomogeneous_one κ ℂ, isHomogeneous_zero _ _ _]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with e
      exacts [e ▸ homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · have := congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff (N * k)) he
    simp only [Pi.add_apply, Finset.sum_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Pi.mul_apply, Pi.pow_apply, cast_vec_to_field, mul_pow,
      ← pow_mul, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm k, Polynomial.coeff_X_pow_self, one_mul] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    refine (add_comm _ _).trans (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_)) this)
    rw [show N * k = (N - m) * k + m * k by rw [← add_mul, Nat.sub_add_cancel m.2.le], Polynomial.coeff_mul_X_pow]
    exact (co_set_is_cone Y 1 a (q m) ⟨y, hy⟩ _).symm.trans (congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff _) (hq m))
theorem wint_linear_combination {r : ℕ} {u : A → Fin r → ℂ} (h : ∀ l, W.Int Y Set.univ k (u · l) a) {c : ℂ} (c0 : c ≠ 0) {x} (e : ∀ y ∈ Y, c * f y = x ⬝ᵥ u y) :
    W.Int Y Set.univ k f a := decode_triple_to_pair <| by
  convert IsIntegral.sum (s := Finset.univ) _ fun l _ => (encode_triple_forward (h l)).smul (c⁻¹ * x l) using 1
  funext y
  simp only [cast_vec_to_field, (eq_inv_mul_iff_mul_eq₀ c0).2 (e y y.2), dotProduct, Finset.mul_sum, map_sum, Finset.sum_apply, Pi.smul_apply,
    Polynomial.smul_eq_C_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem wint_scalar_multiple (h : W.Int Y Set.univ k f a) {ρ : ℂ} (n : ρ ≠ 0) : W.Int Y Set.univ k f fun y => ρ • a y := by
  obtain ⟨P, m, h, e⟩ := h
  refine ⟨P.map (aeval fun o => C ρ⁻¹ * X o : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, m.map _, fun j => ⟨?_, fun _ => trivial⟩, fun y u => ?_⟩
  · rw [m.natDegree_map, Polynomial.coeff_map]
    exact one_mul (_ * k) ▸ (h j).1.aeval _ fun o => isHomogeneous_C_mul_X _ o
  · rw [Polynomial.eval₂_map, ← e y u]
    congr 1
    exact ringHom_ext (by simp) (by simp [n])
theorem wint_vanishing (h : W.Int Y Set.univ k f a) (kappa_injective : 0 < k) {y : A} (u : y ∈ Y) (z : a y = 0) : f y = 0 := by
  obtain ⟨P, m, h, e⟩ := h
  have := e y u
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, z, Finset.sum_eq_zero fun j l =>
    mul_eq_zero_of_left ((RingHom.congr_fun eval_zero _).trans ((h j).1.coeff_eq_zero (by
      rw [map_zero]; exact (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 l)) kappa_injective).ne))) _, zero_add] at this
  exact pow_eq_zero_iff'.1 this |>.1
theorem one_point_case_split_teichmuller_lift_aggregation {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {e : ℕ} {x : κ → R} {F : Fin e → R} (i : AlgebraicIndependent ℂ F)
    (h : ∀ r : R, IsIntegral (Algebra.adjoin ℂ (Set.range x)) r) : ∃ J : Fin e → κ, AlgebraicIndependent ℂ fun j => x (J j) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := ⟨fun r => (h r).isAlgebraic⟩
  obtain ⟨t, existence_of_torsion_free_subalgebra, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 (i.cardinalMk_le_trdeg.trans ht.cardinalMk_eq_trdeg.ge)
  choose J left_kernel_of_one_minus_eps using fun j => existence_of_torsion_free_subalgebra (ι j).2
  exact ⟨J, (funext left_kernel_of_one_minus_eps).symm ▸ ht.1.comp ι ι.injective⟩
theorem lift_equiv {e : ℕ} {b : A → Fin e → ℂ} (kappa_injective : 0 < k) (n_drop_first_var : 0 < k') (ne : Y.Nonempty)
    (ir : irreducible_set_property Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k) (hb : is_good_basis Y b)
    (hi : ∀ j, W.Int Y Set.univ k' (b · j ^ k) a) : ∃ J : Fin e → κ, is_good_basis Y fun y => a y ∘ J := by
  haveI := W.weighted_homogeneous_constructions.affine_set ir ne
  set φ := span_membership_set Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k with h_phi_compat
  have ev : ∀ {τ : Type} (g : τ → κ ⊕ Fin e) P, (aeval (fun o => φ.rangeRestrict (X (g o))) P).1 = span_membership_set Y (Sum.elim 1 (fun _ => k') ∘ g)
      (fun y => Sum.elim (a y) (fun j => b y j ^ k) ∘ g) P := fun g P =>
    (comp_aeval_apply (fun o => φ.rangeRestrict (X (g o))) φ.range.val P).trans (congrArg (aeval · P) (funext fun o => aeval_X _ (g o)))
  have residue_field_alg_inst : AlgebraicIndependent ℂ fun j => φ.rangeRestrict (X (.inr j)) := algebraicIndependent_iff.2 fun P z => by
    have z : span_membership_set Y (fun _ => k') (fun y j => b y j ^ k) P = 0 := (ev .inr P).symm.trans (congrArg _ z)
    have c : ∀ y P, Polynomial.expand ℂ k' (span_membership_set Y 1 b (expand k P) y) = Polynomial.expand ℂ k (span_membership_set Y (fun _ => k') (fun y j => b y j ^ k) P y) :=
      fun y P => by
        induction P using MvPolynomial.induction_on with
        | C c => simp [span_membership_set]
        | add _ _ i i' => simp only [map_add, Pi.add_apply, i, i']
        | mul_X _ j i => simp only [map_mul, Pi.mul_apply, i]; refine congrArg _ ?_; simp only [span_membership_set, expand_X, map_pow, aeval_X, Pi.pow_apply, map_mul,
            Polynomial.expand_X, Polynomial.expand_C, Pi.one_apply]; ring
    refine expand_injective kappa_injective ((sum_homogeneousComponent _).symm.trans ((Finset.sum_eq_zero fun j _ => hb j _
      (homogeneousComponent_isHomogeneous _ _) fun y u => (co_set_is_cone Y 1 b _ ⟨y, u⟩ j).symm.trans ?_).trans (map_zero _).symm))
    rw [(Polynomial.expand_eq_zero n_drop_first_var).1 ((c ⟨y, u⟩ P).trans (by rw [z, Pi.zero_apply, map_zero])), Polynomial.coeff_zero]
  set s := Set.range fun i => φ.rangeRestrict (X (.inl i))
  have it : ∀ x : φ.range, IsIntegral (Algebra.adjoin ℂ s) x := fun x => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C c => exact (φ.rangeRestrict.commutes c).symm ▸ isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add _ _ i i' => exact map_add φ.rangeRestrict _ _ ▸ i.add i'
    | mul_X _ o i =>
      rw [map_mul]
      refine i.mul ?_
      rcases o with o | o
      · exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ s))
      · obtain ⟨P, m, z⟩ := monic_polynomial_root_existence_weighted_homogeneous_constructions (hi o)
        refine ⟨P.map (aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : _ →ₐ[ℂ] Algebra.adjoin ℂ s).toRingHom, m.map _, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_map]
        refine (Polynomial.hom_eval₂ _ _ φ.range.val.toRingHom _).trans (Eq.trans ?_ z)
        congr 1
        · exact RingHom.ext fun Q => (congrArg Subtype.val (comp_aeval_apply _ (Algebra.adjoin ℂ s).val Q)).trans (ev .inl Q)
        · exact aeval_X _ _
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := one_point_case_split_teichmuller_lift_aggregation residue_field_alg_inst it
  refine ⟨J, fun j P h z => algebraicIndependent_iff.1 left_kernel_of_one_minus_eps P ?_⟩
  exact Subtype.ext ((ev (.inl ∘ J) P).trans (funext fun y => (aeval_homogeneous_X_substitution Y 1 (fun y => a y ∘ J) h y).trans (by rw [z y y.2]; simp)))
theorem scaling [Fintype κ] {ι : Type} [Fintype ι] {d : ι → ℂ} {U T : ℝ} (upper_sub : 0 ≤ U) (l : Fintype.card ι ≤ T) (h : ∀ o, bounded_integral_element_conjecture_hypothesis_coercions U (d o)) :
    bounded_integral_element_conjecture_hypothesis_coercions (T * U) (∏ o, d o) ∧ ∀ o, structure_ambient_group_axioms Y U k (fun y => d o * f y) a → structure_ambient_group_axioms Y (U + T * U) k (fun y => (∏ o, d o) * f y) a := by
  classical
  have p : ∀ s : Finset ι, bounded_integral_element_conjecture_hypothesis_coercions (T * U) (∏ o ∈ s, d o) := fun s => W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.height_prod_le s d _ fun o _ => h o) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.card_le_univ).trans l) upper_sub)
  refine ⟨p _, fun o u => ?_⟩
  simpa only [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ o)] using
    (W.algebraic_closure_elimination.algebraic_closure_main_theorem _ _ κ _ _ _ _ 1 _ _ 0 one_pos u).2.2.2.1 _ (p (Finset.univ.erase o))

theorem lift_zmod_equidistribution_approximation : goal_c := fun commutator_x li n => by
  obtain ⟨c₁, li⟩ := li n
  choose c₂ nat_literal_bound using rel
  obtain ⟨c, hc⟩ := lie_adjugation_intertwining.analytic_with_poly_derivatives.real_polynomial_big_O_power ((1 + .X) * (4 * ((2 * .X ^ 2 + 2 * .X) ^ c₁ + .X + .X ^ (1 + n ^ 2 + 2 * n)) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e +
    (.X * (.X ^ (1 + n ^ 2 + 2 * n) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e + 2 * .X ^ 2))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun D r M w z Δ bounded_of_succ h_witness_87 E k k' m m' r' a b u S B e_base_sequence kappa_injective n_drop_first_var l_degree property_embedding_monotone_in_R fa fb valuation_prime_not_dvd sp it ⟨I, ib⟩ index_three hS => ?_⟩
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, ch⟩ := ex commutator_x hβ
  have M0 := E.pos.2.1
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.derivation_as_end D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans bounded_of_succ
  have cl := Finset.single_le_sum (f := c₂) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le en))
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.derivation_as_end D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left bounded_of_succ 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize ∑ e ∈ Finset.range (n + 1), c₂ e = c₃ at hc cl
  generalize 1 + n ^ 2 + 2 * n = g at hc one_point_weighted_sum_probabilistic_independence_bounds
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have real_part : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_pow_le_mul : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 real_part h_pow_le_mul ⊢
  have spec_condition_a : 0 ≤ T := e_base_sequence.trans h_pow_le_mul
  have complex_test_function : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have ceil_t_pow : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have triple_y_one_one_y_inv : ∀ l, D.symplectic_change_of_basis M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_sum_cube_bound : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 triple_y_one_one_y_inv valuation_prime_not_dvd).trans (one_point_weighted_sum_probabilistic_independence_bounds _ ceil_t_pow))).trans complex_test_function
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.symplectic_change_of_basis M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, nonvanishing_up_to_scalar B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, bounded_integral_element_conjecture_hypothesis_coercions ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ bounded_of_succ h_witness_87 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨property_embedding_monotone_in_R.1, fun j v => property_embedding_monotone_in_R.2 j (by omega)⟩ triple_y_one_one_y_inv valuation_prime_not_dvd (fun j => ⟨e ▸ power_of_bounded_function_q_submodule_and_formal_series (fa j) k₂, (sp _).1 (e ▸ power_of_bounded_function_q_submodule_and_formal_series (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, y0_in_domain_X, n _ y0_in_domain_X⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.matrix_determinant_and_nullspace.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.matrix_determinant_and_nullspace.mono (mul_pow s _ _ ▸ W.matrix_determinant_and_nullspace.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_pow_le_mul e_base_sequence spec_condition_a)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le ceil_t_pow)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.matrix_determinant_and_nullspace.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, p_adic_prime_nonzero, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb index_three fun y v => (hS y v).2.1
  obtain ⟨l', α, h_l_exists_4, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => index_three y v (funext fun j => (pow_eq_zero_iff'.1
    (wint_vanishing (wint_linear_combination (fun i => (it i).1) p_adic_prime_nonzero fun y v => eγ y v j) n_drop_first_var v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_rho_3⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) n_drop_first_var
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_rho_3]; field_simp
  have ia := fun i => wint_scalar_multiple (it i).1 (ρ := ρ) fun z => div_ne_zero h_l_exists_4 p_adic_prime_nonzero (by rw [← h_rho_3, z, zero_pow n_drop_first_var.ne'])
  have fa : ∀ i, D.symplectic_change_of_basis M k fun y => (ρ • a y) i := fun i => bounded_fn_smul ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have unit_factor_two : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.symplectic_change_of_basis M (k' * k) f →
      (∀ j, D.symplectic_change_of_basis M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.derivation_as_end D + 1) → _, is_good_basis D.X fun y => b y ∘ I) →
      (∀ i, bounded_integral_element_conjecture_hypothesis_coercions V (α i)) → (∀ j i, bounded_integral_element_conjecture_hypothesis_coercions V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ structure_ambient_group_axioms D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ kappa_injective n_drop_first_var l_degree d_dx2 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_finrank_nonneg_2, h, h'⟩ := nat_literal_bound _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.submatrix_2 E M0 n_drop_first_var (by
      rintro (_ | o); exacts [d_dx2, (mul_one k').symm ▸ fb o]) property_embedding_monotone_in_R (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, etale_and_subring⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) kappa_injective
      have q : ∀ x α, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions V (α i)) → l * x = α ⬝ᵥ u y → bounded_integral_element_conjecture_hypothesis_coercions (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [etale_and_subring, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact lifting_condition_integrality_embedding_bounded.dot_product h hs
      refine ⟨t, fun z => mul_ne_zero s0 p_adic_prime_nonzero (by rw [← etale_and_subring, z, zero_pow kappa_injective.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (property_embedding_monotone_in_R.1 v)), lifting_condition_integrality_embedding_bounded.factorization_exponent_stability_result kappa_injective (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (property_embedding_monotone_in_R.1 v) o))])
      (one_point_weighted_sum_probabilistic_independence_bounds _ (by nlinarith))) ib (wint_linear_combination it p_adic_prime_nonzero eα)
    have l_degree : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast l_degree
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.derivation_as_end D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_finrank_nonneg_2, W.matrix_determinant_and_nullspace.mono h le, dim_monotone_in_subspace h' le⟩
  choose d n1 h2 h3 using fun i => unit_factor_two k k' m' _ b _ γ kappa_injective n_drop_first_var (by omega) (power_of_bounded_function_q_submodule_and_formal_series (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have frobenius_lift_degree_bound_result : ∀ o, D.symplectic_change_of_basis M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, power_of_bounded_function_q_submodule_and_formal_series (fb _) k]
  choose d' shift_two h4 h5 using fun j => unit_factor_two k' k m _ (fun y => ρ • a y) _ α n_drop_first_var kappa_injective (by omega) (power_of_bounded_function_q_submodule_and_formal_series (fb j) k) fa ia (lift_equiv kappa_injective n_drop_first_var ⟨_, y0_in_domain_X⟩
    (fun j j' P P' p p' e => ch.minimal_primes_degree_bound (bounded_fn_weighted_homogeneous_eval frobenius_lift_degree_bound_result p).1.1 (bounded_fn_weighted_homogeneous_eval frobenius_lift_degree_bound_result p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => wint_linear_combination ia p_adic_prime_nonzero fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have upper_sub : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have l_degree : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @scaling _ κ D.X k a f _ _ _ (Sum.elim d d') _ T upper_sub (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, shift_two o]), W.matrix_determinant_and_nullspace.mono (sc _ 0 b 0).1 (by linarith),
    fun i => dim_monotone_in_subspace ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => dim_monotone_in_subspace ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.eigendecomposition_data

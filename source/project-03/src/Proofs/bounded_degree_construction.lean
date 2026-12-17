module
public import Proofs.simultaneous_vanishing_lift_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.gaussian_theta_transformations Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem bounded_degree_monotone_simultaneous_vanishing_lift {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent b P) :
    main_estimates_and_descent b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem of_X_x {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : main_estimates_and_descent b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem one_bounded_degree_simultaneous_vanishing_lift {σ : Type} (b : ℕ) : main_estimates_and_descent b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem scalar_mul_bounded_degree {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : main_estimates_and_descent b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem height_monotone_height_bounds_and_integral_closure {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : bounded_dependence_with_constant b y x) : bounded_dependence_with_constant b' y x := by
  obtain ⟨H, hH, h_second_component_15, h_remaining_18⟩ := hx
  exact ⟨H, hH, bounded_degree_monotone_simultaneous_vanishing_lift h h_second_component_15, h_remaining_18⟩

private theorem factorial_le_pow_two_sq (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem algebra_map_eq_aeval_simultaneous_vanishing_lift (T : ConeData g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk P) = aeval (fun l => cone_target_map T (.inl l)) P := by
  rw [T.alg_map_poly_eq_eval_alt]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (ring_hom_def_gaussian_theta_transformations g).comp T.ρ)
    (g := (aeval (fun l => cone_target_map T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show ring_hom_def_gaussian_theta_transformations g (T.ρ (X l)) = aeval (fun l => cone_target_map T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem algebraic_independence_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {s : ℕ} (T : ConeData g M)
    (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (hN : 0 < N) (h_family_bound_2 : N ∣ (G s)!)
    {F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g} (hF : T.cone_fibration_structure N F)
    (hypothesis_name : ∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) (hcard : card F.base_type ≤ s) (i : F.Open)
    (c : F.base_type) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → complex_extension_type g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → complex_extension_type g) (π : MvPolynomial ι ℤ →+* adjoin_subalgebra (adjoin_inverse_eval (complex_extension_type g) (F.den i)) F.coord c),
      (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy).good_tuple_structure_truncated_gauge_approximation (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = kernel_eval_hom w ∧
      ∀ a, ∃ l, (π (X l) : complex_extension_type g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, bounded_dependence, hsize⟩ := hs.sized
  have ht_component_2 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have h_le_self_pow_2 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have quadratic_form_bound_by_rank : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) h_family_bound_2).trans (factorial_le_pow_two_sq _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → complex_extension_type g := fun l => cone_target_map T (.inl l)
  let A := adjoin_inverse_eval (complex_extension_type g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.base_type → complex_extension_type g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, bounded_dependence_with_constant (2 * G s ^ 2) y (u l) := fun l => height_monotone_height_bounds_and_integral_closure quadratic_form_bound_by_rank (hsize (.inl l))
  have hfc : ∀ a, bounded_dependence_with_constant (2 * G s ^ 2) y (algebra_map_coefficient M a) := fun a =>
    height_monotone_height_bounds_and_integral_closure quadratic_form_bound_by_rank (hsize (.inr a))
  have hden : algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.algebraMap_gen_injective).2 (hF.den_eq i ▸ T.scaled_generator_nonzero hN _)
  have h_bounded_dep_6 : bounded_dependence_with_constant (G (2 * G s ^ 2)) y (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (F.den i))⁻¹ := by
    refine (ht_component_2 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.cone_fibration_equiv i), one_bounded_degree_simultaneous_vanishing_lift _,
      scalar_mul_bounded_degree N (hs.triple_from_pair.2.2.1 _) quadratic_form_bound_by_rank hN', ?_, ?_⟩
    · rw [← algebra_map_eq_aeval_simultaneous_vanishing_lift, ← ConeData.mk_n_pair, ← hF.den_eq]
      exact hden
    · rw [← algebra_map_eq_aeval_simultaneous_vanishing_lift, ← ConeData.mk_n_pair, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have bounded_coord_ratio : ∀ a, bounded_dependence_with_constant (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨mv_poly_add_coeff, hca⟩ := hypothesis_name a
    obtain ⟨cc, hcc⟩ := hypothesis_name c
    refine (ht_component_2 E (2 * G s ^ 2) _).1 (algebra_map_coefficient M) _ hfc ?_
    refine ⟨X mv_poly_add_coeff, X cc, of_X_x hb1 _, of_X_x hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system c)
  have hR : ∀ r : T.cone.quotient_ring_2, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) r ∈ adjoin_subalgebra A F.coord c := fun r =>
    (adjoin_subalgebra A F.coord c).algebraMap_mem (algebraMap T.cone.quotient_ring_2 A r)
  have hinv : (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (F.den i))⁻¹ ∈ adjoin_subalgebra A F.coord c :=
    (adjoin_subalgebra A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ adjoin_subalgebra A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.quotient_mk (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ adjoin_subalgebra A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have cyclic_cond : ∀ r : T.cone.quotient_ring_2, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (algebra_map_eq_aeval_simultaneous_vanishing_lift T P).symm⟩
  have hA : ∀ x : A, (x : complex_extension_type g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact cyclic_cond r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ adjoin_subalgebra A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).toRingHom.codRestrict (adjoin_subalgebra A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 quadratic_form_bound_by_rank)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have card_sum_bound : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ bounded_dependence
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact height_monotone_height_bounds_and_integral_closure (hsG.le.trans (hG.1 quadratic_form_bound_by_rank)) (hsize (.inl l))
    · exact h_bounded_dep_6
    · exact bounded_coord_ratio a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system a) (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system c)

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

import Proofs.filtration_convergence_transfer
import Proofs.prime_normal_subgroup
import Proofs.finite_index_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.valuation_ring_existence
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open matrix_degree_bounded (transcendental_witness multiplier_structure toroidal_decomposition_data admissible_moduli has_good_index)

variable {D : data_bundle_almost_complex_lattice_automorphic} {p M N : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {𝔱 : nat_le_mul_class D.n}
theorem coprime_from_set_membership {n : ℕ} (hp : p.Prime) (h : N ∈ admissible_moduli n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem integral_eigenvalue_implies_lattice {ι : Type} (b : Module.Basis ι ℂ (vec_2 D.n ℂ)) {h} (a : h ∈ cons_bit 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    centralizing_element 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem prime_ideal_quotient_field_existence_valuation_ring_existence {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem field_ring_existence (G : hypothesis_structure_nonzero_weights m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), divisibility_structure r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.p_prime_in_ring; prime_ideal_quotient_field_existence_valuation_ring_existence (m.closure_transfer_across_spans V ⊤)
theorem divisor_inheritance {h δ} (k : M ∣ N) (t : toroidal_decomposition_data v 𝔱 N h δ) : toroidal_decomposition_data v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem finite_dim_number_field_valuation (K : filtration_structure_filtration_weight_decomposition) [f : FiniteDimensional ℚ K] : group_action_analytic_solution fun p v => weight_data_structure_analytic_structural_axioms K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem positive_d (D : data_bundle_almost_complex_lattice_automorphic) : multiplier_structure D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem inverse_shift_cancels (main_result_step_three : m_def_11) (nb : m_def_7) (ta : torus_eigenvalue_factorization_condition) (div : valuation_bound_under_galois) (tor : existence_x) (gp : gl_n_over_l) (den : nullstellensatz_closure) (five_hypotheses_imply_coprime_valuation_property : coprime_valuation_property) (lie_main_result : m_def_5)
    (to_witness : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) : m_def_13 := by
  intro D 𝔱 ρ C M T o m on M0 block_matrix_type is
  obtain ⟨K, d, x, _, d0, one_point_to_k, height_zero_real, h⟩ := main_result_step_three D 𝔱 ρ C M T o m on M0 block_matrix_type is
  have r' : m.rational_point_def algebraic_closure_Q_in_C x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, height_zero_real i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 block_matrix_type is x one_point_to_k
  refine isUnit'_monotone (gp D 𝔱 ρ C M T o m on M0 block_matrix_type is) fun r _ hr gp => isUnit'_monotone (isUnit'_conj (isUnit'_conj (finite_dim_number_field_valuation K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (isUnit'_conj (finite_index_pow_mem D.n hr.pos) (isUnit'_conj (isUnit'_conj (isUnit'_conj (valuation_from_predicate h)
      (valuation_from_predicate (nb D 𝔱 ρ M M0 block_matrix_type on.2.1))) (prime_predicate_of gp)) (isUnit'_conj (prime_predicate_of (five_hypotheses_imply_coprime_valuation_property D C M T o m M0 block_matrix_type is)) (prime_predicate_of (lie_main_result D C M T o m M0 block_matrix_type is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, iterate_f_bound, -, commutator_x, -⟩ Δ y to_onnf_abbrev one_point_to_pair_snd nonvanishing_specialization_derivation_wronskian_galois_invariance
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (integral_eigenvalue_implies_lattice ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := field_ring_existence G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have fintype_index : ∀ j, fintype_index m m (δ j)⁻¹ ≤ p + 1 := fun j => (is_vanishing_on_set.six_zero_instance hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (positive_d D) (mul_one _)
      (Commute.one_left _) (divisor_inheritance (by simp) (h' j)))
  have cr : ∀ j, main_hypothesis_bundle_derivations_valuations_frobenius m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, choice_q_H_pi_bound, m_divisible_by_three, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := zeta_one_nonzero m (δ j • x)
    have q := ev_smul_eq_mul_valuation_integral_closure_galois (m := m) t (δ j • x) i
    have q' := ev_smul_eq_mul_valuation_integral_closure_galois (m := m) (s j) (δ j • x) i
    rw [m_divisible_by_three] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, fintype_index j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation choice_q_H_pi_bound⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← rho_ev_commute]
    exact div_mem (r' _) (proportional_entries_from r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ to_onnf_abbrev fun j => ⟨divisor_inheritance (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have bounded_of_succ := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((to_onnf_abbrev η).1 (le a)).1
    refine iterate_f_bound (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_from_set_membership hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : matrix_degree_bounded.transpose_2 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (commutator_x x').2 (annihilator_is_zero cp x')) g fintype_index fun j => ⟨(l j).1, to_witness T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (one_point_to_k.trans one_point_to_pair_snd.symm)
  refine fun a va => bounded_of_succ a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, normalize_unit_evaluation pt nonvanishing_specialization_derivation_wronskian_galois_invariance])
  rwa [T.mapped_G_satisfies_condition, mul_smul, inv_smul_smul] at this

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.valuation_ring_existence

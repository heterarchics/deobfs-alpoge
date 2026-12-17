import Proofs.bounded_degree_ideals

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.seminorm_structure
open MvPolynomial Matrix

def extract_witness_from_existential_bounded_field_degree_framework (h : ℕ → ℕ) (R : ℕ) : ℕ := ((approx_star h)^[2 * (R * (R * (3 * R + 3 * R * R)))] (R * (3 * R + 3 * R * R) + 2 * R + 1) + R) * (R + 1)
theorem monic_transform_of_nonzero_mvpoly {k σ : Type} [Field k] [Infinite k] [Fintype σ] [Nonempty σ] {D : MvPolynomial σ k} (h : D ≠ 0) :
    ∃ (τ : Type) (ψ : MvPolynomial σ k ≃+* Polynomial (MvPolynomial τ k)) (c : k), (ψ (C c * D)).Monic ∧
      (ψ (C c * D)).natDegree ≤ D.totalDegree := by
  classical
  let e := renameEquiv k (Equiv.optionSubtypeNe (Classical.arbitrary σ)).symm
  obtain ⟨ψ, c, hc⟩ := apply_equiv_x ((map_ne_zero_iff _ e.injective).2 h)
  rw [totalDegree_renameEquiv, show C c * e D = e (C c * D) by simp [e]] at hc
  exact ⟨_, (e.trans ψ).toRingEquiv, c, hc⟩
theorem p_adic_norm_formula {A S ι : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S] [Algebra A S] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A S) {x : S} (h : x ≠ 0) :
    (Algebra.leftMulMatrix b x).det ≠ 0 ∧ x ∣ algebraMap A S (Algebra.leftMulMatrix b x).det := by
  refine ⟨Algebra.norm_eq_matrix_det b x ▸ (Algebra.norm_ne_zero_iff_of_basis b).2 h, ?_⟩
  obtain ⟨y, hy⟩ := b.equivFun.surjective ((Algebra.leftMulMatrix b x).adjugate *ᵥ b.repr 1)
  refine ⟨y, b.equivFun.injective (Eq.trans ?_ (Algebra.leftMulMatrix_mulVec_repr b x y))⟩
  rw [← b.equivFun_apply y, hy, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Algebra.algebraMap_eq_smul_one, map_smul]
  rfl
theorem det_total_degree_bound_integral_element_scaling_ackermann {k σ ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ k)} {g : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ g) : M.det.totalDegree ≤ Fintype.card ι * g := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : k →+* _), totalDegree_C, zero_add]
  exact (totalDegree_finset_prod _ _).trans (Finset.sum_le_card_nsmul _ _ g fun i _ => h _ _)
theorem normalize_nonzero_vector_homogeneous_vanishing_approximation {k σ S : Type} [Field k] [CharZero k] [Fintype σ] [Nonempty σ] {b R : ℕ} {h : ℕ → ℕ} (H : bounded_kernel_degree_bound k b h) [CommRing S]
    [IsDomain S] [Algebra (MvPolynomial σ k) S] (pb : PowerBasis (MvPolynomial σ k) S) {q} (hq : minpoly (MvPolynomial σ k) pb.gen = q)
    (r1 : b ≤ R)    (r2 : Fintype.card σ ≤ R) (minimum_exponential_sum_implies_zero_derivative : q.natDegree ≤ R) (fin24_to_fin4_integer_table : ∀ i, (q.coeff i).totalDegree ≤ R) (P : S → Prop) (hP : ∀ s, P s ↔ IsIntegral S
      (algebraMap S (FractionRing S) s / algebraMap S _ (q.derivative.aeval pb.gen))) (s : S) (hs : P s) :
    s ∈ Submodule.span (MvPolynomial σ k) {s | P s ∧ ∀ i, (pb.basis.repr s i).totalDegree ≤ extract_witness_from_existential_bounded_field_degree_framework h R} := by
  classical
  have := Module.Free.of_basis pb.basis
  have := pb.finite
  have := IsNoetherianRing.of_finite (MvPolynomial σ k) S
  have good_dim : pb.dim ≤ R := by rwa [← pb.natDegree_minpoly, hq]
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial (Option σ) k →+* S, ∀ p, π p = (optionEquivLeft k σ p).aeval pb.gen :=
    ⟨(Polynomial.aeval pb.gen).toRingHom.comp (optionEquivLeft k σ).toRingHom, fun _ => rfl⟩
  have perm_cond_apply : ∀ p, π ((optionEquivLeft k σ).symm p) = p.aeval pb.gen := fun p => by rw [hπ, AlgEquiv.apply_symm_apply]
  have one_point_to_k : π (X none) = pb.gen := by rw [hπ, optionEquivLeft_X_none, Polynomial.aeval_X]
  have dvd_map := minpoly.isIntegrallyClosed_dvd_iff pb.isIntegral_gen
  have h2 := (minpoly.natDegree_pos pb.isIntegral_gen).ne'
  rw [hq] at dvd_map h2
  have trace_zero_sl2_subalgebra : Function.Surjective π := fun s => (pb.exists_eq_aeval' s).elim fun p e => ⟨_, (perm_cond_apply p).trans e.symm⟩
  have total_degree_bound_7 : ∀ g p, p.totalDegree ≤ g → ∀ (j : Fin pb.dim) i, (pb.basis.repr (π p * pb.basis j) i).totalDegree ≤ g + R + (g + R) * R :=
    fun g p l j i => by
      rw [pb.basis_eq_pow, ← one_point_to_k, ← map_pow, ← map_mul, hπ]
      exact truncated_composition_in_kernel pb (by rwa [hq]) ((totalDegree_mul _ _).trans (add_le_add l ((totalDegree_X_pow _ _).le.trans (j.2.le.trans good_dim)))) i
  have e1 := up (p := q.derivative) ((Polynomial.natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans minimum_exponential_sum_implies_zero_derivative)) fun i => by
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ, ← map_natCast C]
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, add_zero] using fin24_to_fin4_integer_table _)
  have n0 : q.derivative.aeval pb.gen ≠ 0 := fun z => h2 (Polynomial.derivative_eq_zero.1
    (Polynomial.eq_zero_of_dvd_of_natDegree_lt ((dvd_map _).1 z) (Polynomial.natDegree_derivative_lt h2)))
  have h_lambda_decay := perm_cond_apply q.derivative
  rw [← h_lambda_decay] at hP n0
  generalize (optionEquivLeft k σ).symm q.derivative = e at e1 h_lambda_decay hP n0
  obtain ⟨zero_pos_def, D2⟩ := p_adic_norm_formula pb.basis n0
  have D1 := (det_total_degree_bound_integral_element_scaling_ackermann (M := Algebra.leftMulMatrix pb.basis (π e)) (g := 3 * R + 3 * R * R) fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact (total_degree_bound_7 _ e e1 j i).trans (le_of_eq (by ring))).trans (Nat.mul_le_mul_right _ ((Fintype.card_fin _).le.trans good_dim))
  generalize (Algebra.leftMulMatrix pb.basis (π e)).det = D at zero_pos_def D1 D2
  obtain ⟨τ, ψ, c, monomial_to_poly, hμ⟩ := monic_transform_of_nonzero_mvpoly zero_pos_def
  have ring_hom_valuation_descend : C c * D ≠ 0 := fun z => monomial_to_poly.ne_zero (by rw [z, map_zero])
  obtain ⟨d, m, sq, d1, d2⟩ := exists_squarefree_dvd_pow_of_ne_zero ring_hom_valuation_descend
  have r := gamma_existence_2 pb ψ monomial_to_poly (hμ.trans D1) sq.isRadical d1 d2 sq.ne_zero (𝒟 := π e) (by rwa [hq]) (by rw [map_mul]; exact D2.mul_left _)
  rw [show algebraMap _ S d = π (rename some d) by rw [hπ, gamma_bound_to_self_bound, Polynomial.aeval_C]] at r
  have D4_vec_mul_injective := (totalDegree_rename_le some d).trans ((totalDegree_le_of_dvd_of_isDomain d1 ring_hom_valuation_descend).trans ((totalDegree_mul _ _).trans
    (add_le_add (totalDegree_C c).le D1)))
  have G := (bounded_degree_integral_closure_ideal π (g₀ := R * (3 * R + 3 * R * R) + 2 * R + 1) H trace_zero_sl2_subalgebra (q := (optionEquivLeft k σ).symm q) (fun p => by
      rw [← map_dvd_iff (optionEquivLeft k σ), AlgEquiv.apply_symm_apply, hπ, dvd_map]) r (by have := up minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table; omega) (by omega) (by omega)
    (by rw [Fintype.card_option]; omega)).mono (Function.monotone_iterate_of_id_le (f := approx_star h) (fun g => Nat.le_add_left _ _)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ good_dim)) _)
  have degree_bound_preservation_vanishing_ideal_approximation_3 : ∀ p, p ∈ monotone_sub π e (integralClosure S (FractionRing S)).toSubmodule ↔ P (π p) := fun p => by
    rw [hP, div_eq_mul_inv, ← Algebra.smul_def]; rfl
  obtain ⟨p, rfl⟩ := trace_zero_sl2_subalgebra s
  rw [← mul_one (π p)]
  refine Submodule.span_induction (p := fun p _ => ∀ w, π p * w ∈ _) (fun p a w => ?_) (by simp)
    (fun _ _ _ _ a b w => by rw [map_add, add_mul]; exact add_mem (a w) (b w))
    (fun c p _ a w => by rw [smul_eq_mul, map_mul, mul_comm (π c), mul_assoc]; exact a _) (G ((degree_bound_preservation_vanishing_ideal_approximation_3 p).2 hs)) 1
  rw [← pb.basis.sum_repr w, Finset.mul_sum]
  simp only [mul_smul_comm]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨?_, fun i => (total_degree_bound_7 _ p a.2 j i).trans ((add_comm _ _).trans (mul_add_one _ R).symm).le⟩)
  obtain ⟨v, boolean_component_weight⟩ := trace_zero_sl2_subalgebra (pb.basis j)
  rw [← boolean_component_weight, ← map_mul]
  exact (degree_bound_preservation_vanishing_ideal_approximation_3 _).1 (Ideal.mul_mem_right _ _ a.1)

theorem integral_coefficient_degree_bound {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {b R : ℕ} {h : ℕ → ℕ} (H : bounded_kernel_degree_bound k b h) [Field L]
    [Algebra (MvPolynomial σ k) L] (η : L) (q : Polynomial (MvPolynomial σ k)) (r1 : b ≤ R) (r2 : Fintype.card σ ≤ R)
    (i : Function.Injective (algebraMap (MvPolynomial σ k) L)) (m : q.Monic) (ir : Irreducible q) (minimum_exponential_sum_implies_zero_derivative : q.natDegree ≤ R)
    (fin24_to_fin4_integer_table : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ extract_witness_from_existential_bounded_field_degree_framework h R} := by
  rcases isEmpty_or_nonempty σ with _ | _
  · exact Submodule.subset_span ⟨hg, fun i => by rw [eq_C_of_isEmpty (g i), totalDegree_C]; exact Nat.zero_le _⟩
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have := AdjoinRoot.isDomain_of_prime ir.prime
  let pb := AdjoinRoot.powerBasis' m
  have := Module.Free.of_basis pb.basis
  have := pb.finite
  have hq : minpoly _ pb.gen = q := map_int_poly_to_rat m ir (AdjoinRoot.aeval_eq q ▸ AdjoinRoot.mk_self)
  have z' := (congrArg (Polynomial.aeval η) hq).trans z
  let f := pb.lift η z'
  have proper_subgroup_existence : Function.Injective f := (injective_iff_map_eq_zero _).2 fun s e => by
    obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' s
    rw [pb.lift_aeval, minpoly.isIntegrallyClosed_dvd_iff ⟨q, m, z⟩, map_int_poly_to_rat m ir z] at e
    rwa [minpoly.isIntegrallyClosed_dvd_iff pb.isIntegral_gen, hq]
  let φ := IsFractionRing.liftAlgHom (K := FractionRing (AdjoinRoot q)) proper_subgroup_existence
  have e : ∀ s, φ (algebraMap (AdjoinRoot q) _ s) = f s := fun s => IsFractionRing.lift_algebraMap (g := f.toRingHom) proper_subgroup_existence s
  have e1 : ∀ s, f s = ∑ i, pb.basis.equivFun s i • η ^ (i : ℕ) := fun s => by
    conv_lhs => rw [← pb.basis.sum_equivFun s]
    simp only [map_sum, map_smul, pb.basis_eq_pow, map_pow, f, pb.lift_gen]
  obtain ⟨s, rfl⟩ := pb.basis.equivFun.surjective g
  refine (Submodule.span_le (p := Submodule.comap pb.basis.equivFun.toLinearMap (Submodule.span _ {g | IsIntegral
    (MvPolynomial σ k) ((∑ i, g i • η ^ (i : Fin pb.dim).1) / q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ extract_witness_from_existential_bounded_field_degree_framework h R}))).2 (fun s a => by
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨a.1, a.2⟩))
    (normalize_nonzero_vector_homogeneous_vanishing_approximation H pb hq r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table (fun s => IsIntegral (MvPolynomial σ k) ((∑ i, pb.basis.equivFun s i • η ^ (i : ℕ)) /
      q.derivative.aeval η)) (fun s => ?_) s hg)
  rw [← e1, ← pb.lift_aeval η z', ← e, ← e, ← map_div₀, isIntegral_algHom_iff φ φ.toRingHom.injective]
  exact ⟨fun a => a.tower_top, isIntegral_trans _⟩

theorem ack_monotone_add (m x : ℕ) : 2 ^ x ≤ ack (m + 3) x ∧ 2 * x + 3 ≤ ack (m + 3) x := by
  refine ⟨le_trans ?_ (ack_mono_left x (Nat.le_add_left 3 m)), ack_two x ▸ ack_mono_left x (by omega : 2 ≤ m + 3)⟩
  show _ ≤ ack 3 x
  rw [ack_three, pow_add]
  have := Nat.one_le_two_pow (n := x)
  omega
theorem ackermann_double_iteration_bound (m x : ℕ) : 2 * ((x + 1) * x) + 3 ≤ ack (m + 3) (ack (m + 3) x) := by
  refine le_trans ?_ ((ack_monotone_add m _).1.trans (ack_mono_right _ (ack_monotone_add m x).2))
  rw [pow_add, mul_comm 2 x, pow_mul]
  have := Nat.lt_two_pow_self (n := x)
  nlinarith
theorem iterate_le_g_r (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right _ ih
theorem iterated_bound_succ {n x : ℕ} (h : n ≤ x) : (2 ^ ·)^[3 * n] x ≤ (ack 4)^[3] x := by
  exact ((ack_mono_right 3).le_iterate_of_le (fun y => (ack_monotone_add 0 y).1) _ x).trans ((iterate_le_g_r 3 _ x).trans (ack_mono_right 4
    (le_trans (by omega) ((ack_monotone_add 1 (2 * x + 3)).2.trans (ack_mono_right 4 (ack_monotone_add 1 x).2)))))
theorem exp_poly_monotone {h : ℕ → ℕ} {m c R : ℕ} (hh : ∀ x, h x ≤ (ack (m + 3))^[c] x) (hc : c ≤ R) : extract_witness_from_existential_bounded_field_degree_framework h R ≤ (ack (m + 4))^[7] R := by
  have id : ∀ m c x, x ≤ (ack m)^[c] x := fun m c => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right m n).le) c
  have s : ∀ g, approx_star h g ≤ (ack (m + 3))^[c + 3 + 1] g := fun g => by
    have a : (2 * g + 1) ^ g ≤ 2 ^ ((g + 1) * g) := by
      rw [pow_mul, pow_succ]
      exact Nat.pow_le_pow_left (by have := Nat.lt_two_pow_self (n := g); omega) _
    have b : g < 2 ^ ((g + 1) * g) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left g g.succ_pos))
    have w : ((2 * g + 1) ^ g + 1) ^ 2 + 2 * g ≤ (ack (m + 3))^[3] g :=
      le_trans (by rw [pow_add, mul_comm 2 (_ * _), pow_mul 2 _ 2]; nlinarith [Nat.pow_le_pow_left a 2])
        ((ack_monotone_add m _).1.trans (ack_mono_right _ (ackermann_double_iteration_bound m g)))
    have := (hh _).trans ((ack_mono_right _).iterate c w)
    rw [← Function.iterate_add_apply] at this
    rw [Function.iterate_succ_apply', approx_star]
    exact le_trans (by have := id (m + 3) (c + 3) g; omega) (ack_monotone_add m ((ack (m + 3))^[c + 3] g)).2
  have monomial_to_poly := ack_mono_right (m + 4)
  have p : R * (3 * R + 3 * R * R) + 2 * R + 1 + (c + 3 + 1) * (2 * (R * (R * (3 * R + 3 * R * R)))) ≤ (ack (m + 4))^[4] R := by
    refine le_trans ?_ ((ack_monotone_add (m + 1) _).1.trans (monomial_to_poly ((ack_monotone_add (m + 1) _).2.trans (monomial_to_poly ((ack_monotone_add (m + 1) _).2.trans (monomial_to_poly (ack_monotone_add (m + 1) R).2))))))
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (by omega : R * 5 + 7 ≤ _))
    rw [pow_add, pow_mul]
    have a := Nat.lt_two_pow_self (n := R)
    generalize 2 ^ R = y at a
    have b : R ≤ y := a.le
    have u : ∀ i ≤ 5, y ^ i ≤ y ^ 5 := fun i l => Nat.pow_le_pow_right (by omega) l
    calc _ ≤ y * (3 * y + 3 * y * y) + 2 * y + 1 + (y + 3 + 1) * (2 * (y * (y * (3 * y + 3 * y * y)))) := by gcongr; omega
      _ = y ^ 0 + 2 * y ^ 1 + 3 * y ^ 2 + 27 * y ^ 3 + 30 * y ^ 4 + 6 * y ^ 5 := by ring
      _ ≤ _ := by linarith [u 0 (by omega), u 1 (by omega), u 2 (by omega), u 3 (by omega), u 4 (by omega)]
  have G := (((ack_mono_right _).iterate _).le_iterate_of_le s _ _).trans
    ((congrFun (Function.iterate_mul _ _ _) _).ge.trans ((iterate_le_g_r _ _ _).trans (monomial_to_poly p)))
  refine le_trans ?_ (ackermann_double_iteration_bound (m + 1) (ack (m + 4) ((ack (m + 4))^[4] R)))
  have := (id (m + 4) 4 R).trans (lt_ack_right (m + 4) _).le
  rw [extract_witness_from_existential_bounded_field_degree_framework]
  nlinarith [Nat.mul_le_mul (Nat.add_le_add G this) (Nat.succ_le_succ this)]

end fast_growing_bounds_algebraic.K.seminorm_structure

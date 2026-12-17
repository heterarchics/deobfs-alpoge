import Proofs.homogeneous_vanishing_2
import Proofs.alg_indep_matroid_closure
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.finite_orbit_finiteness
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main height_chain_conjectures.W
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system Lift torus_embedding_data derivative_integral_vanishing iterate_property_transfer)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem G_base_constant {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem eval_comp_ring_hom {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def linear_map_preserves_reduction (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : homogeneous_injective_system Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  factorial_from_nonvanishing y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem linear_form_map_eval_algebra [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (linear_map_preserves_reduction M h).primrec_fst_of_tuple t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [linear_map_preserves_reduction, homogeneous_injective_system.primrec_fst_of_tuple, mulVec, dotProduct]
theorem linear_form_map_eval_omega {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (linear_map_preserves_reduction M h).primrec_fst_of_tuple t = M *ᵥ t := linear_form_map_eval_algebra h t
theorem pull_eval_commute (f : homogeneous_injective_system Ω N) (y : Fin (N + 1) → Ω) (A : hermitian_complex_structure Ω N) : eval y (f.pull A) = eval (f.primrec_fst_of_tuple y) A := f.pull_aeval_commute y A

def valuation_subring_not_mem_iff {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem cross_product_matrix_map_commute (e : Ω →+* W) (a b c : Fin 2 → Ω) : (valuation_subring_not_mem_iff a b c).map e = valuation_subring_not_mem_iff (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [valuation_subring_not_mem_iff]
theorem cross_product_matrix_inverse {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (valuation_subring_not_mem_iff a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have index_three : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have box_power : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, index_three, box_power]; ring
  have k : γ • (valuation_subring_not_mem_iff a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, index_three] at c0
    rw [a1, box_power] at c1
    rw [D, eta_fin_two M, a0, a1, index_three, box_power, valuation_subring_not_mem_iff, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def mul_mem_pow_subgroup (e : Ω →+* W) (f : homogeneous_injective_system Ω N) : homogeneous_injective_system W N := letI := e.toAlgebra; span_2 W f
theorem map_poly_coeff_isogeny_data_and_algebraic_independence (e : Ω →+* W) (f : homogeneous_injective_system Ω N) (i) : (mul_mem_pow_subgroup e f).F i = map e (f.F i) := rfl
theorem eval_map_algebra_map_isogeny_data_and_algebraic_independence [Algebra Ω W] (f : homogeneous_injective_system Ω N) (y : Fin (N + 1) → W) : (mul_mem_pow_subgroup (algebraMap Ω W) f).primrec_fst_of_tuple y = f.primrec_fst_of_tuple y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem map_poly_leading_coeff (e : Ω →+* W) (f : homogeneous_injective_system Ω N) : (mul_mem_pow_subgroup e f).to_matrix = map e f.to_matrix := by
  rw [homogeneous_injective_system.to_matrix, homogeneous_injective_system.to_matrix, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem map_poly_mul (e : Ω →+* W) (f g : homogeneous_injective_system Ω N) : mul_mem_pow_subgroup e (f.compose_morphism_pullback_composition g) = (mul_mem_pow_subgroup e f).compose_morphism_pullback_composition (mul_mem_pow_subgroup e g) :=
  homogeneous_injective_system.ext_of_F_and_d (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem map_poly_comp (e : Ω →+* W) (φ : ℕ → homogeneous_injective_system Ω 1) : ∀ n, comp (fun j => mul_mem_pow_subgroup e (φ j)) n = mul_mem_pow_subgroup e (comp φ n)
  | 0 => homogeneous_injective_system.ext_of_F_and_d (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (homogeneous_injective_system.compose_morphism_pullback_composition · _) (map_poly_comp e φ n)).trans (map_poly_mul e _ _).symm
theorem alg_indep_map [Algebra Ω W] (f : homogeneous_injective_system Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.primrec_fst_of_tuple w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.pull_map_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.pull_aeval_commute w A).trans e))
theorem measure_nonzero_and_finite (f : homogeneous_injective_system Ω N) (i) : f.F i ≠ 0 := f.pull_X i ▸ (map_ne_zero_iff _ f.pull_map_injective).2 (X_ne_zero i)

theorem ae_proportional (Θ : homogeneous_injective_system Ω 1) {G : Fin 2 → hermitian_complex_structure Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have frobenius_composition := relprime_preserved_under_injective_integral_map Θ.pull.toRingHom Θ.pull_map_injective Θ.pull_is_integral
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.pull_X 0 ▸ Θ.pull_X 1 ▸ frobenius_composition
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (measure_nonzero_and_finite Θ 0) z, (Θ.hom 0).totalDegree (measure_nonzero_and_finite Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (measure_nonzero_and_finite Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem cons_zero_extend (g : Ω →+* W) {J : hermitian_complex_structure Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : reduction_valuation_roth.problem_valid.iterate_F_R (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (homogeneous_vanishes_implies_zero_approximation_germ_main h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => parameter_b_is_nonzero h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 h] at hs
  refine (reduction_valuation_roth.problem_valid.poly_eval_shift_eval_compat _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((eval_comp_ring_hom g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : hermitian_complex_structure Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, morphism_evaluation_at_points⟩ := cons_zero_extend g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => valuation_subring_not_mem_iff p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := morphism_evaluation_at_points _ (r _ (.inl rfl))
  obtain ⟨b, box_power, β, box_scalar_multiple⟩ := morphism_evaluation_at_points _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := morphism_evaluation_at_points _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := cross_product_matrix_inverse hM a2 box_scalar_multiple c2
  rw [← cross_product_matrix_map_commute] at hν
  refine ⟨valuation_subring_not_mem_iff a b c, ⟨(a, b, c), ⟨a1, box_power, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → hermitian_complex_structure Ω 1} {q q' r : hermitian_complex_structure Ω 2}

omit [IsAlgClosed Ω] in
theorem eval_substitution_bind [Algebra Ω W] (t : Fin 2 → W) (r : hermitian_complex_structure Ω 2) : aeval t (bind₁ ι r) = aeval (scaled_y0 ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem substitution_scaling [Algebra Ω W] (h : homogeneous_prime_annihilator m ι q) (c : W) (t : Fin 2 → W) : scaled_y0 ι (c • t) = c ^ m • scaled_y0 ι t :=
  _root_.funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem eval_2 (h : homogeneous_prime_annihilator m ι q) : complex_structure_matrix q ∧ q.totalDegree = m := complex_structure_matrix.is_nonzero_homogeneous_intro h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : homogeneous_prime_annihilator m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (scaled_y0 ι t) r = 0 :=
  d.elim fun c e => (eval_substitution_bind t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem prime_pull_divisibility (h : homogeneous_prime_annihilator m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.dvd_eventually (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.to_nat_primrec c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : homogeneous_prime_annihilator m ι q) : ∃ D : hermitian_complex_structure Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → scaled_y0 ι s' = a • scaled_y0 ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.inv_2
  refine ⟨_, mt (h.dvd_eventually hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, eval_substitution_bind] at k k' ⊢
  rw [e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem eval_nonzero_of_invertible_matrix {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (linear_map_preserves_reduction M h).to_matrix ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((linear_map_preserves_reduction M h).jacobian_is_homogeneous.totalDegree (linear_map_preserves_reduction M h).nonzero_charzero)
  rw [e, eval_C]
  exact fun z => (linear_map_preserves_reduction M h).nonzero_charzero (e.trans (by rw [z, map_zero]))

theorem equiv_centers (rational_point_extension : good_triple_properties) (h : homogeneous_prime_annihilator m ι q) (h' : homogeneous_prime_annihilator m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, scaled_y0 ι' t = scaled_y0 ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (eval_2 h).2, ← (eval_2 h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (rational_point_extension Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.dvd_eventually h.hom.2).2 d'⟩⟩

theorem relation_preserved_under_ring_hom_isogeny_data_and_algebraic_independence (rational_point_extension : good_triple_properties) [IsAlgClosed W] (e : Ω →+* W) (h : homogeneous_prime_annihilator m ι q) : homogeneous_prime_annihilator m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (rational_point_extension Ω m ι q h).2.2.2.1 W

end
end height_chain_conjectures.finite_orbit_finiteness

import Proofs.homogeneous_vanishing_2
import Proofs.symmetry_defect_polynomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425 Matrix
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal Over valuation_ideal_condition)
noncomputable section
open reduction_valuation_roth.problem_valid (iterate_F_R poly_eval_shift_eval_compat homogeneous_poly_eval_shift_degree_bound)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def approximates_approximation_germ_main (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem approximates_algebra_map (O : ValuationSubring Ω) (c : κ) : approximates_approximation_germ_main O (algebraMap κ Ω c) c := by simp [approximates_approximation_germ_main]
theorem approximates_zero_iff : approximates_approximation_germ_main O a (0 : κ) ↔ O.valuation a < 1 := by simp [approximates_approximation_germ_main]
theorem approximates_approximation_germ_main.add (h : approximates_approximation_germ_main O a c) (h' : approximates_approximation_germ_main O a' c') : approximates_approximation_germ_main O (a + a') (c + c') := by
  rw [approximates_approximation_germ_main, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem approximates_approximation_germ_main.sub_2 (h : approximates_approximation_germ_main O a c) (h' : approximates_approximation_germ_main O a' c') : approximates_approximation_germ_main O (a - a') (c - c') := by
  rw [approximates_approximation_germ_main, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem approximates_approximation_germ_main.mul (hO : Over κ O) (h : approximates_approximation_germ_main O a c) (h' : approximates_approximation_germ_main O a' c') : approximates_approximation_germ_main O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [approximates_approximation_germ_main, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem approximates_approximation_germ_main.mem_and_inv_mem_implies_reduction_nonzero (hO : Over κ O) (h : approximates_approximation_germ_main O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem approximates_aeval {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, approximates_approximation_germ_main O (Y i) (y i)) (P : MvPolynomial σ κ) :
    approximates_approximation_germ_main O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact approximates_algebra_map O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem approximates_taylor_expansion {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, approximates_approximation_germ_main O (Y i) (y i))
    (h' : ∀ i, approximates_approximation_germ_main O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, approximates_approximation_germ_main O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [approximates_approximation_germ_main]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((approximates_aeval hO h P).mul hO (approximates_aeval hO h _)).add ((h' i).mul hO (n j))

theorem hensel_valuation_root [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem dependent_fin2_vectors {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem exists_transcendental_algebraically_closed_extension (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := reduction_valuation_roth.D.shift_by_neg_mean y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → hermitian_complex_structure κ 1} {q : hermitian_complex_structure κ 2}

theorem approximates_proportional_fin3 [IsAlgClosed Ω] (hO : Over κ O) (f : homogeneous_injective_system κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, approximates_approximation_germ_main O (Y i) (y i))
    (h' : ∀ i, approximates_approximation_germ_main O (Y' i) (y i)) (residual_vector : y ≠ 0) (hj : eval y f.to_matrix ≠ 0) {l : Ω} (hl : f.primrec_fst_of_tuple Y' = l • f.primrec_fst_of_tuple Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.eval_nonzero residual_vector)
  have h1 := (approximates_aeval hO h' (f.F i)).sub_2 (approximates_aeval hO h (f.F i))
  rw [sub_self, approximates_zero_iff, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (approximates_aeval hO h (f.F i)).mem_and_inv_mem_implies_reduction_nonzero hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := approximates_approximation_germ_main.mem_and_inv_mem_implies_reduction_nonzero (c := 1) hO (by rwa [approximates_approximation_germ_main, map_one]) one_ne_zero
  obtain ⟨z, term_one_x, total_scale⟩ := hensel_valuation_root (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : approximates_approximation_germ_main O (1 + z) (1 : κ) := by simpa [approximates_approximation_germ_main] using term_one_x
  have h4 : f.primrec_fst_of_tuple ((1 + z) • Y) = f.primrec_fst_of_tuple Y' := by
    rw [f.lin_map_smul, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using total_scale]
  choose g e n using fun i => approximates_taylor_expansion hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : approximates_approximation_germ_main O (Matrix.of g).det (eval y f.to_matrix) := by
    rw [homogeneous_injective_system.to_matrix, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have implication_chain_14 := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((implication_chain_14 0 1 2).sub_2 (implication_chain_14 0 2 1)).sub_2 (implication_chain_14 1 0 2)).add (implication_chain_14 1 2 0)).add (implication_chain_14 2 0 1)).sub_2 (implication_chain_14 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.mem_and_inv_mem_implies_reduction_nonzero hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.mem_and_inv_mem_implies_reduction_nonzero hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem homogeneous_prime_annihilator.root_continuation_separable (h : homogeneous_prime_annihilator m ι q) (f : homogeneous_injective_system κ 2) (φ : homogeneous_injective_system κ 1) (ι' : Fin 3 → hermitian_complex_structure κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.primrec_fst_of_tuple t' = a • φ.primrec_fst_of_tuple t) (h2 : scaled_y0 ι t' = a' • scaled_y0 ι t) (hj : eval (scaled_y0 ι t) f.to_matrix ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : scaled_y0 ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, residual_vector⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => residual_vector (funext fun j => by
    have := aeval_smul_homogeneous_valuation_ring_hom_properties_8 (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.to_nat_primrec.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (dependent_fin2_vectors t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := exists_transcendental_algebraically_closed_extension κ
  have galois_topology_filter : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), approximates_approximation_germ_main O z ζ → ∀ i, approximates_approximation_germ_main O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (approximates_algebra_map O _).add ((approximates_algebra_map O _).mul hO hz)
  obtain ⟨T, z_j_not_in_T, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, approximates_approximation_germ_main O (T i) (t i)) ∧ ∀ (H : hermitian_complex_structure κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using galois_topology_filter t t' ε 0 (approximates_zero_iff.2 e1) i, fun H e hH h0 => by_contra fun h_alg_indep_apply =>
    e2 ⟨iterate_F_R t t' H, fun e => h_alg_indep_apply (homogeneous_vanishes_implies_zero_approximation_germ_main hH (fun e => hD (by linear_combination -e)) e), (poly_eval_shift_eval_compat t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.primrec_fst_of_tuple (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.primrec_fst_of_tuple T 1 -
        φ.primrec_fst_of_tuple (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.primrec_fst_of_tuple T 0 :=
    ⟨(iterate_F_R t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.primrec_fst_of_tuple T 1) -
      (iterate_F_R t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.primrec_fst_of_tuple T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, poly_eval_shift_eval_compat]
        rfl⟩
  have alg_closed_val_extension_root : ∀ ζ : κ, approximates_approximation_germ_main O (p.eval (algebraMap κ Ω ζ)) (φ.primrec_fst_of_tuple (fun i => t' i + t i * ζ) 0 * φ.primrec_fst_of_tuple t 1 -
      φ.primrec_fst_of_tuple (fun i => t' i + t i * ζ) 1 * φ.primrec_fst_of_tuple t 0) := fun ζ => by
    have := fun i j => (approximates_aeval hO (galois_topology_filter t' t _ ζ (approximates_algebra_map O ζ)) (φ.F i)).mul hO (approximates_aeval hO z_j_not_in_T (φ.F j))
    rw [hp]
    exact (this 0 1).sub_2 (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.primrec_fst_of_tuple (fun i => t' i + t i * ζ) 0 * φ.primrec_fst_of_tuple t 1 -
      φ.primrec_fst_of_tuple (fun i => t' i + t i * ζ) 1 * φ.primrec_fst_of_tuple t 0 ≠ 0 := by
    by_contra hc
    have h3 := homogeneous_vanishes_implies_zero_approximation_germ_main (φ.pull_preserves_homogeneity (((isHomogeneous_X κ 0).C_mul (φ.primrec_fst_of_tuple t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.primrec_fst_of_tuple t 0)))) hD (Polynomial.funext fun ζ => by
        refine (poly_eval_shift_eval_compat t' t ζ _).trans ((φ.pull_aeval_commute _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.pull_map_injective] at h3
    exact φ.eval_nonzero t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, term_one_x, total_scale⟩ := hensel_valuation_root (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := alg_closed_val_extension_root 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(alg_closed_val_extension_root ζ).mem_and_inv_mem_implies_reduction_nonzero hO hζ, ← approximates_zero_iff (κ := κ)]
    convert this using 1
    ring)
  have h_action_relations : ∀ i, approximates_approximation_germ_main O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using galois_topology_filter t' t z 0 (approximates_zero_iff.2 term_one_x) i
  rw [hp] at total_scale
  replace h_action_relations : ∀ i, approximates_approximation_germ_main O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := h_action_relations
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at total_scale h_action_relations
  obtain ⟨ν, hν⟩ := dependent_fin2_vectors (φ.eval_nonzero fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) total_scale
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.primrec_fst_of_tuple U) (ι' i) = algebraMap κ Ω c * f.primrec_fst_of_tuple (scaled_y0 ι U) i := fun U i => by
    rw [← φ.pull_aeval_commute, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, mu_is_nonzero, hμ⟩ := approximates_proportional_fin3 hO f (Y := scaled_y0 ι T) (Y' := algebraMap κ Ω a'⁻¹ • scaled_y0 ι T') (fun i => approximates_aeval hO z_j_not_in_T (ι i))
    (fun i => by
      have := (approximates_algebra_map O a'⁻¹).mul hO (approximates_aeval hO h_action_relations (ι i))
      rwa [show aeval t' (ι i) = a' * scaled_y0 ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) residual_vector hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.lin_map_smul, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, reduction_coordinate_height_dichotomy⟩ := h.inv_2
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (scaled_y0 ι U) A = U 1 * aeval (scaled_y0 ι U) B := fun U => by
    have := congrArg (aeval U) reduction_coordinate_height_dichotomy
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have z_sub_x_ne_zero := h7 T'
  rw [hμ, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hB] at z_sub_x_ne_zero
  have h_sub_ne_zero : aeval (scaled_y0 ι T) A ≠ 0 := fun e => h5 ((h.dvd_eventually hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((h_action_relations 0).mul hO (z_j_not_in_T 1)).sub_2 ((h_action_relations 1).mul hO (z_j_not_in_T 0))).mem_and_inv_mem_implies_reduction_nonzero hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) mu_is_nonzero)) h_sub_ne_zero) (by
      linear_combination T 1 * z_sub_x_ne_zero - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem homogeneous_prime_annihilator.map (h : homogeneous_prime_annihilator m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    homogeneous_prime_annihilator m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (reduction_valuation_roth.algebraic_closure_transfer.irreducible_map_preserved h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := nullstellensatz_homogeneous ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem rational_point_extension : good_triple_properties := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.dvd_eventually hG.2, fun _ _ _ _ ht => h.rational_point_extension ht, fun _ h' => h.floor_div_unique h',
  fun Ω _ _ _ => h.map Ω, h.root_continuation_separable⟩

end
end height_chain_conjectures.approximation_germ_main

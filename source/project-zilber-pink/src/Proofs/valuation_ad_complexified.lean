import Proofs.galois_ramification_bound
import Proofs.lie_algebra_intertwining
import Proofs.nonarchimedean_composition
import Proofs.eigenvalue_matrix_commute
import Proofs.bounded_lattice_approximation_2
import Proofs.galois_dense_subgroup
import Proofs.galois_descent_automorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open Matrix Module Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U
open expressible_by_small_shifted_circuit (fixed_weight_structure scaling_factor_existence)
open frobenius_lift_framework (rule_entry)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {U V : nat_le_mul_class D.n} {a b : vec_2 D.n ℂ}

theorem det_scaling_in_subring {R : Subring ℂ} {G : sq_matrix n ℤ} {e : ℂ} {w : vec_2 n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def is_pull_family {ν : AbsoluteValue ℂ ℝ} (le_add_dup : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (le_add_dup _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem p_adic_unit_denominator_coprime {p : ℕ} (v : rule_entry p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.galois_span_eigenvectors.lift_mul_invariance v.le_add_dup v.hp.1 (expressible_by_small_shifted_circuit.units_map_uniformizer v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((is_pull_family v.le_add_dup).mul_mem (natCast_mem (is_pull_family v.le_add_dup) s) h)).trans_lt (expressible_by_small_shifted_circuit.units_map_uniformizer v)).ne u).symm
theorem p_adic_norm_bound (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {η : sq_matrix n ℚ} {H : sq_matrix n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ scaling_factor_existence η, ‖a‖ = 1) {p p' j : ℕ}
    (v : rule_entry p) (v' : rule_entry p') (h : ∀ a ∈ scaling_factor_existence η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ scaling_factor_existence η, v'.ν (p' * a) ≤ 1) {A : sq_matrix n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ neighborhood_structure (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ scaling_factor_existence η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have c_k_in_T : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = scaling_factor_existence η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ neighborhood_structure (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := eigenvalue_iff_charpoly_root.1 ((hT a).1 m); ⟨j, eval_eq_aeval_int ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := nodal_derivative_expansion s (fun a m => (hT a).2 (eigenvalue_iff_charpoly_root.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ, fun m => σ.symm_apply_apply a ▸ expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := coprime_denominator_is_trivial (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (p_adic_unit_denominator_coprime v (hr ▸ m (is_pull_family v.le_add_dup) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (p_adic_unit_denominator_coprime v' (hr ▸ m (is_pull_family v'.le_add_dup) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) c_k_in_T fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans c_k_in_T) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def h_lift_zmod (x : vec_2 n ℝ) (σ : fixed_weight_structure) : vec_2 n ℂ := σ ∘ (I • unit_conjugate x)
theorem ad_of_complexified_vector (σ : fixed_weight_structure) : ad D.L ℂ (h_lift_zmod x σ) = σ.toRingHom.mapMatrix (adjoin_matrix D.L (unit_conjugate x)) := by
  rw [adjoin_matrix, ← ad_smul_linear_bilinear_symplectic_bounds]; exact (H.matrix_eigenspace_communication.map_ad_map σ.toRingHom (I • unit_conjugate x)).symm
theorem ad_complexified_is_idempotent (h : x ∈ D.X) (σ : fixed_weight_structure) : ad D.L ℂ (h_lift_zmod x σ) * ad D.L ℂ (h_lift_zmod x σ) * ad D.L ℂ (h_lift_zmod x σ) = ad D.L ℂ (h_lift_zmod x σ) := by
  rw [ad_of_complexified_vector, ← map_mul, ← map_mul]; exact congrArg _ (real_vector_in_range (bounded_lattice_approximation.mem_limit_set_implies_in_domain h))
theorem complexified_vector_in_submodule (h : x ∈ real_span_lie U) (σ : fixed_weight_structure) : h_lift_zmod x σ ∈ cons_bit U := lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem scalar_complexification_in_submodule {u} (h : u ∈ U) : p_adic_val ℂ u ∈ cons_bit U := Submodule.subset_span ⟨u, h, rfl⟩
theorem bilinear_on_spans (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ cons_bit U) (m' : b ∈ cons_bit V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : nat_le_mul_class D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ p_adic_val ℂ v = 0) → b ∈ cons_bit W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, k (fun u d => ?_) m, neg_zero]
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_commutes_with_cast, matrix_rat_cast_vec_mul, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem mapped_G_satisfies_condition (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((ad_antisymmetry_lie_algebra_adjoint_properties a b).symm.trans (by rw [h, ad_zero_simultaneous_diagonalization_lie]))
theorem dL_coe_commute : transpose_relation D.L ℂ = map_int_poly_to_rat ℂ (transpose_relation D.L ℚ) := Matrix.ext fun i j => by simp [transpose_relation, map_int_poly_to_rat]
theorem lattice_real_eq_lattice_int_cast : transpose_relation D.L ℂ = (transpose_relation D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [transpose_relation]
theorem centralizer_orthogonality_span {S : Set (vec_2 D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ transpose_relation D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ transpose_relation D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (transpose_relation D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem centralizer_orthogonality_complexification {w} (h : ∀ u ∈ U, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ u = 0) (m : b ∈ cons_bit U) : p_adic_val ℂ w ⬝ᵥ transpose_relation D.L ℂ *ᵥ b = 0 :=
  centralizer_orthogonality_span (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ p_adic_val ℂ u = _ by
    rw [dL_coe_commute, matrix_rat_cast_vec_mul, ← Rat.cast_zero, ← h u c]; simp [p_adic_val, dotProduct]) m
theorem nondegeneracy_of_centralizer_pairing (h : D.compatible_tau_lie U y) (m : b ∈ cons_bit U) (o : ∀ a ∈ cons_bit U, b ⬝ᵥ transpose_relation D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (bounded_lattice_approximation.lie_module_property h (lie_algebra_galois_descent.1 m φ) fun u c => by
    have := congrArg φ (o _ (scalar_complexification_in_submodule c))
    rw [dL_coe_commute, matrix_rat_cast_vec_mul, map_zero] at this
    simpa only [dotProduct, p_adic_val, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem ad_int_to_ring_homomorphism (u : vec_2 D.n ℤ) : ad D.L ℂ (p_adic_val ℂ (cast_vec_int_to_rat u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.matrix_eigenspace_communication.map_ad_map (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem coe_single_eq_id_single (i : Fin n) : p_adic_val ℂ (cast_vec_int_to_rat (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [p_adic_val, cast_vec_int_to_rat, d]
theorem centralizer_pairing_scaling_relation {N : ℕ} {u u' : vec_2 D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • cast_vec_int_to_rat u - cast_vec_int_to_rat u') ⬝ᵥ transpose_relation D.L ℚ *ᵥ z = 0) (m : b ∈ cons_bit U) :
    N * (p_adic_val ℂ (cast_vec_int_to_rat u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ b) = p_adic_val ℂ (cast_vec_int_to_rat u') ⬝ᵥ transpose_relation D.L ℂ *ᵥ b := by
  have := centralizer_orthogonality_complexification h m
  rwa [show p_adic_val ℂ ((N : ℚ) • cast_vec_int_to_rat u - cast_vec_int_to_rat u') = (N : ℂ) • p_adic_val ℂ (cast_vec_int_to_rat u) - p_adic_val ℂ (cast_vec_int_to_rat u') from funext fun _ => by simp [p_adic_val],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem uniform_bound_on_J_prime (D : data_bundle_almost_complex_lattice_automorphic) : (transpose_relation D.L ℤ).det ≠ 0 := fun z => M_nonsingular (R := ℂ) D.mem (by rw [lattice_real_eq_lattice_int_cast, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.matrix_entrywise_bounded_analytic x)
include c
theorem ad_commutes_on_lattice_module (m : a ∈ cons_bit (D.minimal_sub_object x)) (m' : b ∈ cons_bit (D.minimal_sub_object x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  mapped_G_satisfies_condition (bilinear_on_spans (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem ad_mul_vec_swap_right (σ : fixed_weight_structure) : h_lift_zmod x σ ∈ cons_bit (D.minimal_sub_object x) := complexified_vector_in_submodule (projection_satisfies_relation c.1).2.2 σ
theorem lattice_module_spanned_by_weights : cons_bit (D.minimal_sub_object x) ≤ Submodule.span ℂ (Set.range (h_lift_zmod x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • unit_conjugate x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.matrix_eigenspace_communication.entries_are_integral_over_q c i))
  have : D.minimal_sub_object x ≤ D.minimal_sub_object x ⊓ ((Submodule.span ℂ (Set.range (h_lift_zmod x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := nat_le_mul_class D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 (projection_satisfies_relation c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (h_lift_zmod x)))
        (funext fun i => by simp [unit_conjugate])).mp (hensel_lemma_style (z := I • unit_conjugate x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • unit_conjugate x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem ext_galois_basis : ∃ s ≤ D.n, ∃ τ : Fin s → fixed_weight_structure, LinearIndependent ℂ (h_lift_zmod x ∘ τ) ∧ cons_bit (D.minimal_sub_object x) ≤ Submodule.span ℂ (Set.range (h_lift_zmod x ∘ τ)) ∧
    ∀ b ∈ cons_bit (D.minimal_sub_object x), (∀ i, h_lift_zmod x (τ i) ⬝ᵥ transpose_relation D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (h_lift_zmod x))
  choose τ hτ using f1
  obtain rfl : h_lift_zmod x ∘ τ = f := funext hτ
  have := (lattice_module_spanned_by_weights c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, l_fixes_vector_c, this, fun b m o => nondegeneracy_of_centralizer_pairing (strong_implies_weak_condition (projection_satisfies_relation c.1)) m
    fun a d => centralizer_orthogonality_span (Set.forall_mem_range.2 fun i => (dot_product_symmetry _ _).trans (o i)) (this d)⟩
theorem inner_product_of_Z_up (σ τ : fixed_weight_structure) : ∃ t : ℤ, |t| ≤ D.n ∧ h_lift_zmod x σ ⬝ᵥ transpose_relation D.L ℂ *ᵥ h_lift_zmod x τ = t :=
  ad_trace_bilinear_form (h_lift_zmod x σ) (h_lift_zmod x τ) ▸ trace_identity_mod_N (ad_complexified_is_idempotent c.1 σ) (ad_complexified_is_idempotent c.1 τ) (ad_commutes_on_lattice_module c (ad_mul_vec_swap_right c σ) (ad_mul_vec_swap_right c τ))
theorem orbit_pair_finite : (Set.range (h_lift_zmod x)).Finite ∧ (Set.range (h_lift_zmod x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := ext_galois_basis c
  choose g g1 g2 using inner_product_of_Z_up c
  have m : Set.MapsTo (fun w i => h_lift_zmod x (τ i) ⬝ᵥ transpose_relation D.L ℂ *ᵥ w) (Set.range (h_lift_zmod x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => h_lift_zmod x (τ i) ⬝ᵥ transpose_relation D.L ℂ *ᵥ w) (Set.range (h_lift_zmod x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (ad_mul_vec_swap_right c σ) (ad_mul_vec_swap_right c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions (D.minimal_sub_object x) N)
include d
theorem scaled_weight_integral (σ : fixed_weight_structure) (i) : IsIntegral ℤ (N * (transpose_relation D.L ℤ).det * h_lift_zmod x σ i) :=
  det_scaling_in_subring (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, double_submodule_via_product⟩ := d.2 (Pi.single j 1)
    have := centralizer_pairing_scaling_relation double_submodule_via_product (ad_mul_vec_swap_right c σ)
    rw [coe_single_eq_id_single, single_dotProduct, one_mul, dot_product_symmetry, ad_trace_bilinear_form] at this
    rw [← lattice_real_eq_lattice_int_cast, this]
    exact trace_in_subring (ad_complexified_is_idempotent c.1 σ) (ad_commutes_on_lattice_module c (ad_mul_vec_swap_right c σ) (scalar_complexification_in_submodule u1)) fun a e => eval_eq_aeval_int (ad_int_to_ring_homomorphism u ▸ e)) i
theorem weight_coordinates_bounded_denominator : ramification_controlled_set {a | ∃ σ i, h_lift_zmod x σ i = a} ((2 * D.n).factorial * (N * (transpose_relation D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (uniform_bound_on_J_prime D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := ext_galois_basis c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (ad_mul_vec_swap_right c (ρ.trans σ)) (ad_mul_vec_swap_right c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := inner_product_of_Z_up c (τ j) (ρ.trans σ)
  obtain ⟨t', nz_witness, h_t_prop_2⟩ := inner_product_of_Z_up c (τ j) ρ
  have i := scaled_weight_integral c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (transpose_relation D.L ℤ).det = m at *
  have k : h_lift_zmod x (τ j) ⬝ᵥ transpose_relation D.L ℂ *ᵥ (h_lift_zmod x (ρ.trans σ) - h_lift_zmod x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, h_t_prop_2, Int.cast_sub]
  have := val_phi_one O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (h_lift_zmod x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (valuation_ring_preserves_integrality_valuation_integral_closure_galois O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [h_lift_zmod, mul_sub] using iterated_f_final_property e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (mu_prime_at_base : E ≠ 0) (h : ∀ i j, E * adjoin_matrix D.L (unit_conjugate x) i j ∈ neighborhood_structure q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (transpose_relation D.L ℤ).det.natAbs * E.natAbs ^ 2, D.valuation_divisibility_property_bounded_integer_matrix_constructions (D.minimal_sub_object x) N' := by
  obtain ⟨s, l, τ, li, sp, derivation_expansion⟩ := ext_galois_basis c
  choose g g1 g2 using inner_product_of_Z_up c
  have kw : ∀ σ u, E * (p_adic_val ℂ (cast_vec_int_to_rat u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ h_lift_zmod x σ) ∈ neighborhood_structure q := fun σ u => by
    simp only [ad_trace_bilinear_form, ad_int_to_ring_homomorphism, ad_of_complexified_vector, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using eigenspace_map_preservation σ (h j i))
  have ww := fun σ => det_scaling_in_subring (G := transpose_relation D.L ℤ) (w := h_lift_zmod x σ) fun j => by
    simpa only [coe_single_eq_id_single, single_dotProduct, one_mul, lattice_real_eq_lattice_int_cast] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      h_lift_zmod x (τ i) ⬝ᵥ transpose_relation D.L ℂ *ᵥ ∑ j, t j • (h_lift_zmod x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have h_main_conjunction : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G h_main_conjunction
  have germ_at_zero : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (derivation_expansion _ (sum_mem fun j _ => Submodule.smul_mem _ _ (ad_mul_vec_swap_right c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (transpose_relation D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero mu_prime_at_base germ_at_zero) (mul_ne_zero mu_prime_at_base (uniform_bound_on_J_prime D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at h_main_conjunction; exact_mod_cast h_main_conjunction) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, double_submodule_via_product⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (scalar_complexification_in_submodule ((D.minimal_sub_object x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := det_scaling_in_subring (R := neighborhood_structure q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, dot_product_symmetry, show p_adic_val ℂ ((N : ℚ)⁻¹ • cast_vec_int_to_rat u') = (N : ℂ)⁻¹ • p_adic_val ℂ (cast_vec_int_to_rat u') from funext fun _ => by simp [p_adic_val], smul_dotProduct,
      ← centralizer_pairing_scaling_relation double_submodule_via_product (ad_mul_vec_swap_right c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (transpose_relation D.L ℤ).det) : ℤ) : ℂ) * p_adic_val ℂ ((N : ℚ)⁻¹ • cast_vec_int_to_rat u') i ∈ neighborhood_structure q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (transpose_relation D.L ℤ).det) = m at t2
  have sum_bounded_by_next_growth : cast_vec_int_to_rat (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • cast_vec_int_to_rat u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • cast_vec_int_to_rat u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (coprime_denominator_is_trivial (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [p_adic_val] using t2 i
      · simpa [p_adic_val] using t2 i) (co.coprime_dvd_left (den_divisibility (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [cast_vec_int_to_rat, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, sum_bounded_by_next_growth ▸ (D.minimal_sub_object x).smul_mem _ ((D.minimal_sub_object x).smul_mem _ u1), fun z w => ?_⟩
  rw [sum_bounded_by_next_growth, ← smul_sub, ← inv_smul_smul₀ triangular_action_conditions (cast_vec_int_to_rat u), ← smul_sub, smul_dotProduct, smul_dotProduct, double_submodule_via_product z w, smul_zero, smul_zero]
end almost_complex_lattice_automorphic.prime_ideal_covering_property
